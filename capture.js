#!/usr/bin/env node
// UIcatcher: log into a website / admin panel, crawl same-origin pages with a
// BFS, and save every rendered page as a self-contained HTML file.
// Plain ESM, no build step. All logic lives in this one file on purpose.

import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import readline from 'node:readline/promises';
import { chromium } from 'playwright';
import { pageToSingleFile } from 'playwright-single-file';
import inquirer from 'inquirer';

// ---------------------------------------------------------------------------
// Constants
// ---------------------------------------------------------------------------

const DEFAULTS = {
  maxPages: 200,
  maxDepth: 3,
  delay: 800,
  baseDir: path.join(process.cwd(), 'output'),
};

// Flags that take a value. Booleans are listed separately.
const VALUE_FLAGS = new Set([
  'name', 'url', 'username', 'password', 'base-dir', 'out',
  'max-pages', 'max-depth', 'delay', 'login-origin',
]);
const BOOL_FLAGS = new Set([
  'headed', 'manual-login', 'screenshots', 'no-single-file', 'save-session', 'help', 'h',
]);

// Static assets and downloads we never want to visit as pages.
const SKIP_EXT_RE = /\.(png|jpe?g|gif|webp|bmp|ico|svg|css|js|mjs|map|json|pdf|zip|gz|tgz|rar|7z|tar|mp4|webm|mov|avi|mkv|mp3|wav|ogg|m4a|csv|xlsx|xls|docx|doc|pptx|ppt|txt|woff2?|ttf|eot|otf)$/i;

// Logout/sign-out URLs: crawling them would end the session we are using.
const SKIP_LOGOUT_RE = /(log-?out|sign-?out)/i;

// Words in a URL that suggest that merely visiting it changes data. Matched
// against whole words, so "/users/5/delete" and "/deleteUser" are skipped but
// "/deleted-items" is not. A heuristic: it cannot catch every such link.
const UNSAFE_WORDS = new Set([
  'delete', 'del', 'destroy', 'remove', 'purge', 'trash', 'truncate', 'reset',
  'revoke', 'disable', 'enable', 'activate', 'deactivate', 'suspend', 'ban',
  'approve', 'reject', 'cancel', 'unsubscribe', 'impersonate',
]);

// Block script execution when a saved page is opened.
const SAVED_PAGE_CSP =
  '<meta http-equiv="Content-Security-Policy" content="script-src \'none\'; object-src \'none\'">';

// Selectors for the username/email field, in priority order (from the spec).
const USERNAME_SELECTORS = [
  'input[autocomplete="username"]',
  'input[type="email"]',
  'input[type="text"]',
  'input[name*="user"]',
  'input[name*="email"]',
  'input[name*="login"]',
  'input[id*="user"]',
  'input[id*="email"]',
];

// Submit-button candidates, in priority order (from the spec). The last one is
// a text match, so the regex escapes are doubled for the CSS string literal.
const SUBMIT_SELECTORS = [
  'button[type="submit"]',
  'input[type="submit"]',
  'button:text-matches("^\\\\s*(log ?in|sign ?in|continue)\\\\s*$", "i")',
];

// ---------------------------------------------------------------------------
// Small helpers
// ---------------------------------------------------------------------------

const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

function pad3(n) {
  return String(n).padStart(3, '0');
}

function htmlEscape(s) {
  return String(s ?? '')
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;')
    .replace(/'/g, '&#39;');
}

// Turn the website name into a folder name that is safe on Windows.
// "My Admin: Panel?" -> "My_Admin_Panel"
function safeName(name) {
  const cleaned = String(name)
    .replace(/[<>:"/\\|?*\x00-\x1f]/g, '_') // Windows-forbidden characters
    .replace(/[^A-Za-z0-9._-]+/g, '_')       // anything else non-word
    .replace(/_+/g, '_')
    .replace(/^[_.]+|[_.]+$/g, '')           // no leading/trailing _ or .
    .slice(0, 100);
  return cleaned || 'website';
}

// Build "001_users.html"-style base names from the URL path, query and hash.
// Spec: non-alphanumeric -> "_", prefix with a 3-digit index, truncate to 80
// chars (before ".html"), and strip characters Windows does not allow.
function pageBaseName(index, url) {
  const u = new URL(url);
  const raw = `${u.pathname}${u.search}${u.hash}`;
  let slug = raw
    .replace(/[^A-Za-z0-9]/g, '_')
    .replace(/_+/g, '_')
    .replace(/^_+|_+$/g, '');
  if (!slug) slug = 'home';
  let base = `${pad3(index)}_${slug}`;
  base = base.replace(/[<>:"/\\|?*\x00-\x1f]/g, '_'); // belt and braces
  return base.slice(0, 80);
}

// URL normalization (spec section 4):
//  - only http/https (drops mailto:, tel:, javascript:, data:)
//  - host is lowercased by the URL parser; default ports are removed
//  - trailing slash removed on non-root paths
//  - plain "#anchor" fragments dropped; "#/route" and "#!/route" kept
// Returns the normalized href, or null if the URL is unusable.
function normalizeUrl(raw, base) {
  let u;
  try {
    u = new URL(raw, base);
  } catch {
    return null;
  }
  if (u.protocol !== 'http:' && u.protocol !== 'https:') return null;

  // Explicit default ports (the URL parser usually does this already).
  if ((u.protocol === 'http:' && u.port === '80') ||
      (u.protocol === 'https:' && u.port === '443')) {
    u.port = '';
  }

  if (u.pathname.length > 1) {
    u.pathname = u.pathname.replace(/\/+$/, '') || '/';
  }

  // SPA routes live in the hash ("#/users", "#!/users"). Everything else is an
  // in-page anchor we do not want to treat as a separate page.
  if (u.hash && !(u.hash.startsWith('#/') || u.hash.startsWith('#!/'))) {
    u.hash = '';
  } else if (u.hash.length > 2) {
    u.hash = u.hash.replace(/\/+$/, '') || '#/';
  }

  return u.href;
}

// True if a normalized URL should never be crawled.
function isSkippable(href) {
  const u = new URL(href);
  if (SKIP_EXT_RE.test(u.pathname)) return true;
  if (SKIP_LOGOUT_RE.test(u.pathname) || SKIP_LOGOUT_RE.test(u.hash)) return true;
  return false;
}

// True if the path, query or hash contains a word from UNSAFE_WORDS.
function looksUnsafe(href) {
  const u = new URL(href);
  let text = `${u.pathname} ${u.search} ${u.hash}`;
  // Servers decode %xx before routing, so decode (also double encoding) first.
  // Anything that cannot be decoded counts as unsafe.
  for (let i = 0; i < 3 && /%[0-9a-f]{2}/i.test(text); i++) {
    try {
      text = decodeURIComponent(text);
    } catch {
      return true;
    }
  }
  return text
    .replace(/([a-z0-9])([A-Z])/g, '$1 $2') // deleteUser -> delete User
    .split(/[^A-Za-z]+/)
    .some((word) => UNSAFE_WORDS.has(word.toLowerCase()));
}

// Put the CSP right after the doctype: the parser moves it into <head>, and no
// markup from the captured site can come before it.
function blockSavedScripts(html) {
  const doctype = html.match(/^\uFEFF?\s*<!doctype[^>]*>/i)?.[0] ?? '';
  return doctype + SAVED_PAGE_CSP + html.slice(doctype.length);
}

// Prompt on the terminal and wait for the user to press ENTER.
async function waitForEnter(message) {
  const rl = readline.createInterface({ input: process.stdin, output: process.stdout });
  try {
    await rl.question(message);
  } finally {
    rl.close();
  }
}

// ---------------------------------------------------------------------------
// CLI parsing (hand-rolled, no library)
// ---------------------------------------------------------------------------

function parseArgs(argv) {
  const flags = {};
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (!arg.startsWith('-')) {
      throw new Error(`Unexpected argument "${arg}". Run with --help for usage.`);
    }

    // Support --flag=value as well as --flag value.
    let key = arg.replace(/^-+/, '');
    let inlineValue;
    const eq = key.indexOf('=');
    if (eq !== -1) {
      inlineValue = key.slice(eq + 1);
      key = key.slice(0, eq);
    }

    if (key === 'h') key = 'help';
    if (key === 'out') key = 'base-dir';

    if (BOOL_FLAGS.has(key)) {
      flags[key] = true;
      continue;
    }
    if (VALUE_FLAGS.has(key)) {
      let value = inlineValue;
      if (value === undefined) {
        const next = argv[i + 1];
        if (next === undefined || next.startsWith('--')) {
          throw new Error(`Option --${key} needs a value.`);
        }
        value = next;
        i++;
      }
      flags[key] = value;
      continue;
    }
    throw new Error(`Unknown option "${arg}". Run with --help for usage.`);
  }
  return flags;
}

function printHelp() {
  const text = `
UIcatcher - capture every reachable page of a logged-in website as HTML.

USAGE
  node capture.js [options]
  npm start -- [options]
  npm run help

OPTIONS
  --name <name>          Website/project name (used as the output folder)
  --url <url>            Login page or start URL (http/https)
  --username <user>      Username or email
  --password <pass>      Password (prompted with masked input if omitted)
  --base-dir <dir>       Base output directory (alias: --out, default ./output)
  --max-pages <n>        Max pages to capture (default 200)
  --max-depth <n>        Max link depth (default 3)
  --delay <ms>           Extra wait after each page load (default 800)
  --headed               Show the browser window
  --manual-login         Open the browser and log in yourself (implies --headed)
  --screenshots          Also save a full-page PNG per page
  --no-single-file       Save raw page.content() instead of an inlined HTML file
  --login-origin <urls>  Other origins allowed to receive the password, comma
                         separated (for single sign-on)
  --save-session         Keep cookies/localStorage after the run, in
                         ~/.uicatcher/sessions/<name>.json
  --help, -h             Show this help and exit

INTERACTIVE MODE
  Any required value you did not pass (name, url, username, password, base dir)
  is asked for. If you pass no flags at all, every option is asked for.

EXAMPLES
  Interactive:
    node capture.js

  Flags, headless, automatic login:
    node capture.js --name MyAdmin --url https://admin.example.com/login \\
      --username you@example.com --password "secret" --base-dir "D:\\captures"

  Headed + manual login (for 2FA, captcha or SSO). Log in in the browser window,
  then press ENTER in this terminal to start the crawl:
    node capture.js --name MyAdmin --url https://admin.example.com/login \\
      --manual-login --base-dir "D:\\captures"

SAFETY
  The crawler skips links that look like they change data (delete, remove,
  reset...). This cannot catch all of them: use a read-only account or a test
  site. A file written by --save-session is sensitive: do not share it.
`;
  process.stdout.write(text);
}

// ---------------------------------------------------------------------------
// Configuration (flags + interactive prompts)
// ---------------------------------------------------------------------------

function validateHttpUrl(value) {
  try {
    const u = new URL(String(value).trim());
    if (u.protocol === 'http:' || u.protocol === 'https:') return true;
  } catch {
    /* fall through */
  }
  return 'Enter a full http:// or https:// URL';
}

function parseNonNegativeInt(value, label) {
  const n = Number(value);
  if (!Number.isInteger(n) || n < 0) {
    throw new Error(`--${label} must be a whole number >= 0 (got "${value}").`);
  }
  return n;
}

async function resolveConfig(flags) {
  const anyFlag = Object.keys(flags).length > 0;
  const cfg = {};

  // Start from flags.
  cfg.name = flags.name;
  cfg.url = flags.url;
  cfg.username = flags.username;
  cfg.password = flags.password;
  cfg.baseDir = flags['base-dir'];
  cfg.manualLogin = !!flags['manual-login'];
  cfg.headed = !!flags.headed || cfg.manualLogin; // manual login needs a window
  cfg.screenshots = !!flags.screenshots;
  cfg.singleFile = !flags['no-single-file'];
  cfg.saveSession = !!flags['save-session'];
  cfg.loginOrigins = String(flags['login-origin'] || '')
    .split(',')
    .map((v) => v.trim())
    .filter(Boolean)
    .map((v) => new URL(v).origin);

  cfg.maxPages = flags['max-pages'] !== undefined
    ? parseNonNegativeInt(flags['max-pages'], 'max-pages') : DEFAULTS.maxPages;
  cfg.maxDepth = flags['max-depth'] !== undefined
    ? parseNonNegativeInt(flags['max-depth'], 'max-depth') : DEFAULTS.maxDepth;
  cfg.delay = flags.delay !== undefined
    ? parseNonNegativeInt(flags.delay, 'delay') : DEFAULTS.delay;

  // Required values that are missing. These are always asked for.
  const questions = [];
  if (!cfg.name) {
    questions.push({
      type: 'input', name: 'name', message: 'Website / project name:',
      validate: (v) => (v.trim() ? true : 'Name is required'),
    });
  }
  if (!cfg.url) {
    questions.push({
      type: 'input', name: 'url', message: 'Login page or start URL:',
      validate: validateHttpUrl,
    });
  }
  if (!cfg.manualLogin && !cfg.username) {
    questions.push({
      type: 'input', name: 'username', message: 'Username or email:',
      validate: (v) => (v.trim() ? true : 'Username is required'),
    });
  }
  if (!cfg.manualLogin && !cfg.password) {
    questions.push({
      type: 'password', name: 'password', message: 'Password:', mask: '*',
      validate: (v) => (v.length ? true : 'Password is required'),
    });
  }
  if (!cfg.baseDir) {
    questions.push({
      type: 'input', name: 'baseDir', message: 'Base output directory:',
      default: DEFAULTS.baseDir,
    });
  }

  // Optional toggles are only asked in fully interactive mode (no flags at all).
  // Otherwise they take their defaults, so a flag run never stops to ask.
  if (!anyFlag) {
    questions.push(
      { type: 'confirm', name: 'manualLogin', message: 'Log in manually in the browser (2FA/captcha/SSO)?', default: false },
      { type: 'confirm', name: 'headed', message: 'Show the browser window?', default: false, when: (a) => !a.manualLogin },
      { type: 'confirm', name: 'screenshots', message: 'Also save full-page PNG screenshots?', default: false },
      { type: 'confirm', name: 'singleFile', message: 'Inline CSS/images into one HTML file per page?', default: true },
      {
        type: 'input', name: 'maxPages', message: 'Max pages to capture:', default: String(DEFAULTS.maxPages),
        validate: (v) => (/^\d+$/.test(v.trim()) ? true : 'Enter a whole number'),
        filter: (v) => Number(v),
      },
      {
        type: 'input', name: 'maxDepth', message: 'Max link depth:', default: String(DEFAULTS.maxDepth),
        validate: (v) => (/^\d+$/.test(v.trim()) ? true : 'Enter a whole number'),
        filter: (v) => Number(v),
      },
      {
        type: 'input', name: 'delay', message: 'Extra wait after each page (ms):', default: String(DEFAULTS.delay),
        validate: (v) => (/^\d+$/.test(v.trim()) ? true : 'Enter a whole number'),
        filter: (v) => Number(v),
      },
    );
  }

  if (questions.length) {
    // Never try to prompt without a terminal: fail with the missing flags listed.
    if (!process.stdin.isTTY) {
      const missing = [];
      if (!cfg.name) missing.push('--name');
      if (!cfg.url) missing.push('--url');
      if (!cfg.manualLogin && !cfg.username) missing.push('--username');
      if (!cfg.manualLogin && !cfg.password) missing.push('--password');
      if (!cfg.baseDir) missing.push('--base-dir');
      if (missing.length) {
        throw new Error(`Missing required option(s) and no terminal to ask: ${missing.join(', ')}`);
      }
    }
    const answers = await inquirer.prompt(questions);
    Object.assign(cfg, answers);
    if (answers.manualLogin) cfg.headed = true;
  }

  // Validate final values.
  if (!cfg.name || !String(cfg.name).trim()) throw new Error('A website name is required.');
  const urlCheck = validateHttpUrl(cfg.url);
  if (urlCheck !== true) throw new Error(`--url: ${urlCheck}`);
  cfg.url = String(cfg.url).trim();
  cfg.baseDir = path.resolve(cfg.baseDir || DEFAULTS.baseDir);
  return cfg;
}

// ---------------------------------------------------------------------------
// Login
// ---------------------------------------------------------------------------

// First visible element matching one of the selectors inside `scope`.
async function firstVisible(scope, selectors) {
  for (const sel of selectors) {
    const loc = scope.locator(sel);
    const count = await loc.count().catch(() => 0);
    for (let i = 0; i < count; i++) {
      const el = loc.nth(i);
      if (await el.isVisible().catch(() => false)) return el;
    }
  }
  return null;
}

// First visible password input on the page, or null.
async function findVisiblePassword(page) {
  const loc = page.locator('input[type="password"]');
  const count = await loc.count().catch(() => 0);
  for (let i = 0; i < count; i++) {
    if (await loc.nth(i).isVisible().catch(() => false)) return loc.nth(i);
  }
  return null;
}

// Refuse to send credentials anywhere but the configured site. An http -> https
// upgrade of the same host counts as the same site.
function isLoginTarget(target, cfg) {
  const want = new URL(cfg.url);
  const got = new URL(target);
  const upgraded = want.protocol === 'http:' && got.protocol === 'https:' &&
    !want.port && !got.port && want.hostname === got.hostname;
  return got.origin === want.origin || upgraded || cfg.loginOrigins.includes(got.origin);
}

function assertLoginTarget(target, cfg) {
  if (isLoginTarget(target, cfg)) return;
  const got = new URL(target);
  throw new Error(
    `Not sending credentials to ${got.origin}: it is not the origin of --url. ` +
    `If you trust it (single sign-on), add --login-origin ${got.origin} or use --manual-login.`,
  );
}

// The checks before filling cannot see what page scripts or an unusual submit
// button do afterwards, so also stop form posts and navigations that leave the
// allowed origins while the credentials are on the page.
async function guardLoginRequests(context, cfg) {
  const blocked = [];
  const handler = (route) => {
    const req = route.request();
    const sends = req.method() !== 'GET' || req.isNavigationRequest();
    if (sends && /^https?:/i.test(req.url()) && !isLoginTarget(req.url(), cfg)) {
      // Origin only: a GET form puts the password in the query string.
      blocked.push(new URL(req.url()).origin);
      return route.abort();
    }
    return route.continue();
  };
  await context.route('**/*', handler);
  return { blocked, release: () => context.unroute('**/*', handler) };
}

// Automatic login (spec section 5). Returns true when a login form was found
// and submitted; false when the start page had no visible password field.
async function automaticLogin(page, cfg) {
  const pwd = await findVisiblePassword(page);
  if (!pwd) {
    console.log('No visible password field on the start URL. Assuming already logged in.');
    return false;
  }

  // Login detection: the username must come from the SAME <form> as the
  // password field, which avoids picking a search box elsewhere on the page.
  // We fall back to page-wide selectors when the form has no match.
  const form = pwd.locator('xpath=ancestor::form[1]');
  const hasForm = (await form.count().catch(() => 0)) > 0;

  // A handle stays tied to this document: if the page is replaced, fill() fails
  // instead of typing into whatever loaded in its place.
  const pwdEl = await pwd.elementHandle();
  const targets = await pwdEl.evaluate((el) => {
    const out = [el.ownerDocument.location.href];
    const owner = el.form;
    if (!owner) return out;
    // form.elements includes controls linked with form="id"; image buttons are
    // not listed there.
    const controls = [...owner.elements, ...owner.querySelectorAll('input[type="image"]')];
    const attrs = [owner.getAttribute('action'), ...controls.map((c) => c.getAttribute('formaction'))];
    for (const v of attrs) if (v) out.push(new URL(v, document.baseURI).href);
    return out;
  });
  for (const target of targets) {
    if (/^https?:/i.test(target)) assertLoginTarget(target, cfg);
  }

  let userField = null;
  if (hasForm) userField = await firstVisible(form, USERNAME_SELECTORS);
  if (!userField) userField = await firstVisible(page, USERNAME_SELECTORS);

  const guard = await guardLoginRequests(page.context(), cfg);
  try {
    if (userField) {
      await userField.fill(cfg.username);
    } else {
      console.log('  ! No username field found; filling only the password.');
    }
    await pwdEl.fill(cfg.password);

    // Submit: first visible submit-like control, scoped to the form first.
    let submit = hasForm ? await firstVisible(form, SUBMIT_SELECTORS) : null;
    if (!submit) submit = await firstVisible(page, SUBMIT_SELECTORS);

    if (submit) {
      await submit.click().catch((e) => console.log(`  ! Click on submit failed: ${e.message}`));
    } else {
      // No visible button: pressing Enter in the password field submits most forms.
      await pwdEl.press('Enter').catch(() => {});
    }

    // Give the post-login navigation time to start and finish.
    await page.waitForLoadState('domcontentloaded', { timeout: 60000 }).catch(() => {});
    await sleep(2500);
  } finally {
    await guard.release();
  }
  if (guard.blocked.length) {
    console.log(`  ! Blocked while logging in: ${guard.blocked.join(', ')}`);
    assertLoginTarget(guard.blocked[0], cfg);
  }

  // Still on a login screen? Then login did not work (or 2FA is required).
  if (await findVisiblePassword(page)) {
    if (cfg.headed) {
      await waitForEnter(
        '\nThe login page is still showing. Finish logging in in the browser window, then press ENTER here... ',
      );
    } else {
      throw new Error(
        'Login did not complete (a password field is still visible). ' +
        'The site may need 2FA or a captcha. Re-run with --headed --manual-login.',
      );
    }
  }
  return true;
}

// ---------------------------------------------------------------------------
// Link extraction (runs inside the browser via page.evaluate)
// ---------------------------------------------------------------------------

// No HTML-parsing library: we read the live DOM in the page context instead.
// Covers plain links plus common SPA router attributes (routerlink, to).
// data-url/data-href usually feed scripts (AJAX actions), so they are ignored,
// as are links marked with data-method or data-confirm.
function collectCandidateLinks() {
  const attrs = ['href', 'routerlink', 'to'];
  const out = new Set();
  const selector = attrs.map((a) => `[${a}]`).join(',');
  for (const el of document.querySelectorAll(selector)) {
    if (el.matches('[data-method], [data-confirm]')) continue;
    for (const a of attrs) {
      const v = el.getAttribute(a);
      if (v && v.trim()) out.add(v.trim());
    }
  }
  return [...out];
}

// ---------------------------------------------------------------------------
// Crawl
// ---------------------------------------------------------------------------

// Each URL is loaded in its own tab in the logged-in browser context. The
// context keeps the cookies/localStorage, so the session carries over. A fresh
// tab per page is needed because playwright-single-file only works once per
// Page object (a second call on the same page fails with "No context id found").
async function crawl(context, startUrl, ctx) {
  const { cfg, pagesDir, shotsDir, origin } = ctx;

  // Queue starts with the logged-in page's current URL (spec section 6).
  const startHref = normalizeUrl(startUrl, cfg.url) || startUrl;
  const queue = [{ url: startHref, depth: 0 }];
  // "seen" covers both queued and captured URLs so nothing is handled twice.
  const seen = new Set([startHref]);
  const pages = [];
  let captured = 0;

  while (queue.length && captured < cfg.maxPages) {
    const { url, depth } = queue.shift();

    if (isSkippable(url)) continue;
    if (new URL(url).origin !== origin) {
      console.log(`  -> skipped (different origin): ${url}`);
      continue;
    }

    const page = await context.newPage();
    try {
      let response;
      try {
        response = await page.goto(url, { waitUntil: 'domcontentloaded', timeout: 60000 });
      } catch (e) {
        console.log(`  ! failed to load ${url}: ${e.message.split('\n')[0]}`);
        continue;
      }

      const status = response ? response.status() : 0;
      if (status >= 400) {
        console.log(`  ! HTTP ${status}, skipped: ${url}`);
        continue;
      }

      // SPAs keep rendering after domcontentloaded: give them a moment to settle.
      await sleep(800);
      await page.waitForLoadState('networkidle', { timeout: 10000 }).catch(() => {});
      await sleep(cfg.delay);

      // Redirects can land on another page; use where we really are.
      const finalHref = normalizeUrl(page.url(), cfg.url) || page.url();
      if (new URL(finalHref).origin !== origin) {
        console.log(`  -> skipped (redirected off-origin): ${finalHref}`);
        continue;
      }

      // Session check: a password field on a deeper page means we were logged out.
      if (depth > 0 && (await findVisiblePassword(page))) {
        console.log(`  ! Login page reappeared at ${finalHref}. Session probably expired. Stopping crawl.`);
        break;
      }

      // Save the page.
      const index = captured + 1;
      const base = pageBaseName(index, finalHref);
      const htmlName = `${base}.html`;
      const title = (await page.title().catch(() => '')) || finalHref;

      let html;
      if (cfg.singleFile) {
        try {
          // Inlines CSS/images into one self-contained file.
          const result = await pageToSingleFile(page, {
            removeScripts: true,
            blockScripts: true,
          });
          html = result.content;
        } catch (e) {
          // A single-file failure must not lose the page: keep the rendered DOM.
          console.log(`  ! single-file failed (${e.message.split('\n')[0]}), using page.content()`);
          html = await page.content();
        }
      } else {
        html = await page.content();
      }
      fs.writeFileSync(path.join(pagesDir, htmlName), blockSavedScripts(html), 'utf8');

      if (cfg.screenshots) {
        try {
          await page.screenshot({ path: path.join(shotsDir, `${base}.png`), fullPage: true });
        } catch (e) {
          console.log(`  ! screenshot failed: ${e.message.split('\n')[0]}`);
        }
      }

      captured++;
      pages.push({ url: finalHref, file: `pages/${htmlName}`, depth, title });
      console.log(`[${captured}/${cfg.maxPages}] ${finalHref} -> ${htmlName}`);

      // Enqueue new links found on this page, if depth allows.
      if (depth < cfg.maxDepth) {
        let raw = [];
        try {
          raw = await page.evaluate(collectCandidateLinks);
        } catch (e) {
          console.log(`  ! could not read links: ${e.message.split('\n')[0]}`);
        }
        for (const link of raw) {
          const href = normalizeUrl(link, finalHref);
          if (!href) continue;
          if (new URL(href).origin !== origin) continue;
          if (isSkippable(href)) continue;
          if (seen.has(href)) continue;
          seen.add(href);
          if (looksUnsafe(href)) {
            console.log(`  -> skipped (may change data): ${href}`);
            continue;
          }
          queue.push({ url: href, depth: depth + 1 });
        }
      }
    } finally {
      await page.close().catch(() => {});
    }
  }

  return pages;
}

// ---------------------------------------------------------------------------
// Output files
// ---------------------------------------------------------------------------

function writeIndexHtml(outDir, cfg, pages) {
  const items = pages
    .map((p) => `    <li><a href="${htmlEscape(p.file)}">${htmlEscape(p.title)}</a>
      <div class="url">${htmlEscape(p.url)}</div></li>`)
    .join('\n');
  const html = `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>${htmlEscape(cfg.name)} - UIcatcher</title>
<style>
  body { font-family: system-ui, Segoe UI, Arial, sans-serif; margin: 2rem auto; max-width: 960px; padding: 0 1rem; color: #222; }
  h1 { font-size: 1.5rem; }
  ol { padding-left: 1.5rem; }
  li { margin-bottom: 0.9rem; }
  a { color: #0645ad; font-weight: 600; }
  .url { font-size: 0.85rem; color: #666; word-break: break-all; }
  .meta { color: #666; font-size: 0.9rem; }
</style>
</head>
<body>
<h1>${htmlEscape(cfg.name)}</h1>
<p class="meta">${pages.length} page(s) captured from ${htmlEscape(cfg.url)}</p>
<ol>
${items}
</ol>
</body>
</html>
`;
  fs.writeFileSync(path.join(outDir, 'index.html'), html, 'utf8');
}

// Launch Playwright's bundled Chromium. If it was never downloaded (for example
// because `npx playwright install chromium` could not reach the CDN), fall back
// to the Google Chrome installed on this machine (channel "chrome").
async function launchBrowser(headed) {
  const options = { headless: !headed };
  try {
    return await chromium.launch(options);
  } catch (e) {
    if (!/Executable doesn't exist|executable doesn't exist/i.test(e.message)) throw e;
    console.log('Playwright Chromium is not installed. Using installed Google Chrome instead.');
    try {
      return await chromium.launch({ ...options, channel: 'chrome' });
    } catch (e2) {
      throw new Error(
        `No browser available. Run "npx playwright install chromium" or install Google Chrome. (${e2.message.split('\n')[0]})`,
      );
    }
  }
}

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------

async function main() {
  const flags = parseArgs(process.argv.slice(2));
  if (flags.help) {
    printHelp();
    return;
  }

  const cfg = await resolveConfig(flags);

  // Fail fast when manual login is requested without a terminal to wait on.
  if (cfg.manualLogin && !process.stdin.isTTY) {
    throw new Error('--manual-login needs an interactive terminal (TTY) to wait for ENTER.');
  }

  const outDir = path.join(cfg.baseDir, safeName(cfg.name));
  const pagesDir = path.join(outDir, 'pages');
  const shotsDir = path.join(outDir, 'screenshots');
  fs.mkdirSync(pagesDir, { recursive: true });
  if (cfg.screenshots) fs.mkdirSync(shotsDir, { recursive: true });

  const origin = new URL(cfg.url).origin;
  const ctx = { cfg, outDir, pagesDir, shotsDir, origin };

  console.log(`Output folder: ${outDir}`);
  let browser;
  try {
    browser = await launchBrowser(cfg.headed);
    const context = await browser.newContext({ viewport: { width: 1440, height: 900 } });
    const page = await context.newPage();

    await page.goto(cfg.url, { waitUntil: 'domcontentloaded', timeout: 60000 });

    if (cfg.manualLogin) {
      console.log('\nA browser window is open at the login page.');
      console.log('Log in there (including any 2FA or captcha). Then come back here.');
      await waitForEnter('Press ENTER here once you are logged in... ');
      await page.waitForLoadState('domcontentloaded', { timeout: 60000 }).catch(() => {});
    } else {
      await automaticLogin(page, cfg);
    }

    // Session cookies are as good as a password: only written when asked for,
    // and kept out of the capture folder, which is meant to be shared.
    if (cfg.saveSession) {
      const sessionDir = path.join(os.homedir(), '.uicatcher', 'sessions');
      const sessionFile = path.join(sessionDir, `${safeName(cfg.name)}.json`);
      fs.mkdirSync(sessionDir, { recursive: true, mode: 0o700 });
      fs.writeFileSync(sessionFile, JSON.stringify(await context.storageState()), { mode: 0o600 });
      console.log(`Session saved to ${sessionFile}`);
    }

    // Close the login tab; the crawl opens a fresh tab per page.
    const startUrl = page.url();
    await page.close().catch(() => {});

    console.log(`\nCrawling ${origin} (max ${cfg.maxPages} pages, depth ${cfg.maxDepth})...`);
    const pages = await crawl(context, startUrl, ctx);

    const manifest = {
      websiteName: cfg.name,
      startUrl: cfg.url,
      capturedAt: new Date().toISOString(),
      pageCount: pages.length,
      pages,
    };
    fs.writeFileSync(path.join(outDir, 'manifest.json'), JSON.stringify(manifest, null, 2), 'utf8');
    writeIndexHtml(outDir, cfg, pages);

    const indexPath = path.resolve(outDir, 'index.html');
    console.log(`\nDone. Captured ${pages.length} page(s).`);
    console.log(`Open this file: ${indexPath}`);
  } finally {
    if (browser) await browser.close().catch(() => {});
  }
}

main().catch((err) => {
  console.error(`\nError: ${err && err.message ? err.message : err}`);
  process.exit(1);
});
