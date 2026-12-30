# Authenticator Bot (multi-user)

A Telegram bot that works like Google Authenticator / Microsoft
Authenticator. It stores TOTP secret keys **encrypted** and shows
6-digit codes. **Anyone can use it** — share the bot username with
friends; each user's accounts are private to that user and nobody can
see, delete or restore over someone else's accounts.

**Adding an account is one step:** just send the bot the secret key
(Base32, spaces are OK), the `otpauth://` URL, or a **photo of the
QR code** (image files sent as documents work too). A Google
Authenticator **migration QR** (`otpauth-migration://...`, photo or
text link) imports all accounts inside it at once, skipping duplicates. There is no `/add`
command and no lock/unlock — the key is added automatically, its code
shows immediately, and your key message is deleted from the chat.

It also has **Temporary Email** (disposable Kuku.lu addresses with mail/OTP forwarding, `/tempemail`).

Built with Python 3, `python-telegram-bot`, `aiohttp` (website + Kuku.lu client), `pyotp`, `cryptography`,
`zxing-cpp` + `Pillow` (QR decoding), `segno` (QR export), SQLite — no system libraries needed.

## Commands

| Command | What it does |
|---|---|
| *(just send a secret key or QR photo)* | Add an account automatically and see its code |
| `/start`, `/help` | Show help (with My Accounts / Help / About buttons) |
| `/accounts` | **All accounts' current codes in one message** (auto-refreshing), tap a button for one account's big view |
| `/otp` | Same as `/accounts`; `/otp [name]` shows one account's big view |
| `/rename` | Rename an account (tap it, then send the new name) |
| `/search` | Search your accounts by name (`/search [text]`, or send the text next) |
| `/export` | **Export ALL accounts in one QR** (Google Authenticator migration format; splits into numbered parts only if too large for one QR), or export a single account's QR — keep it private, anyone with it can generate your codes |
| `/delete` | Delete an account (asks for confirmation) |
| `/deleteall` | Delete ALL your accounts (asks for confirmation) |
| `/tempemail` | **Temporary Email** (Kuku.lu): create disposable addresses, receive mail + OTP codes here. Also via /start → 📧 Temporary Email |
| `/gmail` | Connect up to **10 of your own Gmails**; verification codes from any service (LBank, banks, apps) in those inboxes are forwarded here, only to you. Each Gmail has its own 🔄 Reconnect / 🗑 Remove buttons in `/gmail`; `/gmail remove <email>` also works |
| `/backup` | Download an encrypted backup file |
| `/restore` | Restore accounts from a backup file |
| `/about` | About this bot |
| `/stats` | *(owner only)* total users, accounts, accounts added today |
| `/users` | *(owner only)* who uses the bot: name, @username, Telegram ID, saved-account count, last seen (latest 50; never their account names, secrets or codes) |
| `/broadcast` | *(owner only)* send a message to all known users |
| `/cancel` | Cancel the current step |

While the bot is waiting for a new name (`/rename`), a search text or a
broadcast message, your next text message is used for that step (it
expires after 5 minutes) — send `/cancel` first if you want to add a
secret key instead. The command menu (☰ in Telegram) is set
automatically on startup. The owner-only `/stats`, `/users` and
`/broadcast` commands are deliberately not shown in the public
command menu.

Accounts added from a plain key are named `Account 1`, `Account 2`, ...
(per user — two users can both have an `Account 1`). Accounts added
from an `otpauth://` URL take their name from the URL's label/issuer.
Sending the same secret twice does not duplicate it — the bot tells you
which of your accounts already has it. Limit: **100 accounts per user**.
`/backup` contains only your own accounts, and `/restore` only ever
adds to your own accounts.


## Gmail verification-code forwarding (`/gmail`)

Each user connects **their own Gmails separately** — up to **10 Gmail
accounts per user**. The owner's Gmails are separate from every other
user's, and codes from a Gmail go only to the user who connected it
(the forwarded message shows which Gmail it came to). For speed the
bot races two paths per inbox: an IMAP IDLE connection (Gmail pushes
new mail immediately) plus a lightweight UID check every 2 seconds —
whichever sees the mail first forwards it, deduplicated by UID so
nothing is sent twice. Only headers + the first 16KB of the body are
fetched (48KB fallback if no code is found there). A code usually
arrives within a second or two of the email landing in Gmail; any
remaining delay is the sender-to-Gmail delivery time, which the bot
cannot control. It forwards a message only when it looks like a
verification email **and** a 4–8 digit code was found in it. The
forwarded message shows the subject, the code (tap to copy), and the
recipient address when it differs — useful when dotted-variant addresses
(`e.lec.troverse...@gmail.com`) all land in one inbox. Code messages
auto-delete after 5 minutes, and only the latest 2 Gmail code
messages stay visible — when a 3rd arrives, the oldest is deleted
immediately. Old emails are never forwarded: only
mail arriving after you connect.

### Setup (each user, one time)

1. Google Account → **Security** → turn on **2-Step Verification**
   (App Passwords are only available with it on).
2. Google Account → **Security → App passwords** → create one
   (name it e.g. "Authenticator Bot"). You get a 16-character
   password.
3. In the bot send `/gmail`, tap **Add Gmail**, send your Gmail
   address, then the App Password. Your address/password messages
   are deleted from the chat right away. Repeat to add more Gmails
   (up to 10); adding the same Gmail again just updates its
   App Password.
4. Each connected Gmail is listed in `/gmail` with its own
   **🔄 Reconnect** (new App Password for that Gmail) and
   **🗑 Remove** buttons — remove/reconnect any one anytime without
   touching the others. `/gmail remove <email>` also works.
   Also delete the App Password in your Google Account if you stop
   using it.

⚠️ **Use an App Password, never your real Gmail password.** It is
stored Fernet-encrypted (same `ENCRYPTION_KEY` as TOTP secrets),
never shown back, and never written to logs; forwarded codes are
never logged either. Honest limit, same as secrets: whoever runs the
server controls `ENCRYPTION_KEY`, so they technically could decrypt
it — only connect your Gmail if you trust the operator. If Gmail
login keeps failing (e.g. you revoked the App Password), forwarding
pauses for that Gmail only and the bot tells you to reconnect it
from `/gmail` (its 🔄 button); your other Gmails keep working.

## Temporary Email (`/tempemail`, Kuku.lu)

Tap **📧 Temporary Email** in `/start` (or send `/tempemail`):
**➕ New Email** creates a random disposable address, and
**✏️ Custom Email** lets you pick your own name (letters, numbers,
dot, underscore, hyphen, max 40 characters) and choose from
Kuku.lu's domains (52 at last check) — if the name is taken on
that domain, the bot shows Kuku.lu's suggested alternative.
Either way, tap the address to copy it (or the 📋 Copy Email
button). **📋 My Emails** lists your addresses
(tap one for copy / inbox / delete), **📥 Inbox** shows received
mail, **🔢 OTP History** keeps past codes, and **🔄 Refresh Inbox**
checks right away. **🔑 Login ID/Password** shows your Kuku.lu
account ID and password (tap-to-copy, auto-deletes after
2 minutes) so you can log into the Kuku.lu app or website
(Account → Log in to another account) and see the same
addresses there — keep them secret, anyone with them can read
all your temporary email. New mail is also checked automatically every
45 seconds and pushed to you — with the OTP code tap-to-copy when
the mail contains one (OTP notifications auto-delete after
5 minutes; OTP History keeps them).

How it works: each Telegram user gets **one Kuku.lu guest session**
(reused for all their addresses — up to **20 per user**), stored
with its cookies Fernet-encrypted in the database, same
`ENCRYPTION_KEY` as TOTP secrets. Your addresses and mail are
private to you, like everything else in this bot. Deleting an
address asks for confirmation, removes it here, and tries to
delete it on Kuku.lu too.

Honest limits:

- **Receive-only.** Sending mail from Kuku.lu needs a reCAPTCHA,
  so the bot cannot send.
- **Cloudflare may occasionally block** the server's requests to
  Kuku.lu. The bot then backs off and tells you to retry in a few
  minutes; your addresses are safe meanwhile. (Captchas are never
  solved or bypassed.)
- **If the Kuku.lu session dies**, the bot marks it and offers
  ♻️ Recreate Session — but the old addresses tied to that session
  **may be lost**, and mail sent to them will no longer reach you.
- Kuku.lu deletes mail after about **1 month**, and **some
  websites reject disposable domains**. Do not use these addresses
  for important accounts you need to recover later.

## Website (same accounts as the bot)

The same process also serves a website on `PORT` (Railway sets it).
Login is with the **Telegram Login Widget**, so your web accounts and
bot accounts are the same: add in Telegram and it shows on the web,
add on the web and it shows in Telegram. On the website you can see
live codes (tap to copy), add by secret key / otpauth / migration
link, add by QR photo upload, search, rename, delete, delete all, and
export ALL accounts as migration QR image(s). Secrets are never sent
to the browser — only current codes (the export QR of your own
accounts is the deliberate exception; keep it private).

### Website setup on Railway (one-time)

1. Railway service → **Settings → Networking → Generate Domain**.
   You get a domain like `your-app.up.railway.app`.
2. Railway service → **Variables**: add `BOT_USERNAME` = your bot
   username **without** `@` (e.g. `my_private_auth_bot`).
   (`PORT` is set by Railway automatically — do not set it.)
3. In Telegram, open **@BotFather** → send `/setdomain` → choose your
   bot → send the Railway domain from step 1 (just the domain, no
   `https://`, no path).
4. Redeploy (or wait for the variable change deploy), open
   `https://your-app.up.railway.app`, tap **Log in with Telegram**.

If the login button does not appear, `BOT_USERNAME` is missing/wrong
or the `/setdomain` domain does not match the site domain exactly.

## Security — read this first

- **Open to everyone.** Any Telegram user can use the bot; every
  account is tied to its owner's Telegram user ID and all queries are
  scoped to the requesting user, so users are isolated from each other.
- **Trust the operator:** whoever runs the server controls
  `ENCRYPTION_KEY` and the database, so they technically could decrypt
  stored secrets. Only use a bot whose operator you trust — and if you
  are the operator, tell your users this honestly.
- **There is no lock/unlock.** The bot is always ready, which means
  **anyone who gets access to your Telegram account can get all your
  codes.** Telegram account security is critical for every user: strong
  password + Telegram **two-step verification**.
- Secrets are encrypted in SQLite with Fernet; the key is derived from
  the `ENCRYPTION_KEY` environment variable via PBKDF2-HMAC-SHA256
  (600,000 iterations). Use any long random string (16+ characters).
- **Never change `ENCRYPTION_KEY` after adding accounts** — old secrets
  (and old backups) become unreadable. There is no recovery. Keep a
  copy of it somewhere safe.
- The `/backup` file is encrypted with `ENCRYPTION_KEY`, but still
  treat it like a key: store it somewhere private, never share it,
  never upload it to a public place.
- **Temporary Email session cookies** (for `/tempemail`) are stored Fernet-encrypted and never logged, but the operator-trust note above applies to them too.
- **Gmail App Passwords** (for `/gmail`) are stored encrypted and
  never logged, but the operator-trust note above applies to them
  too. Use an App Password, never your real Gmail password, and
  revoke it in Google Account → Security → App passwords when you
  disconnect.
- **Keep the GitHub repo PRIVATE.** Never commit `.env`, the `.db`
  database, or backup files. (`.gitignore` already excludes them.)
- Messages where you send a secret key are deleted by the bot right
  after reading — but they still passed through Telegram, so only use
  this bot in a private chat with it.

## Step 1 — Create the bot with BotFather

1. In Telegram, open **@BotFather** and send `/newbot`.
2. Give it a name (e.g. `My Private Authenticator`) and a username
   ending in `bot` (e.g. `my_private_auth_bot`).
3. BotFather replies with a **token** like `123456789:AA...`. Copy it.
   This is your `BOT_TOKEN`. Never share it.
4. Optional: send BotFather `/setprivacy` → choose your bot → **Enable**
   (so it can't read group messages), and don't add the bot to groups.

## Step 2 — Your Telegram user ID

Set `OWNER_ID` to your numeric Telegram user ID: it enables the
owner-only `/stats`, `/users` and `/broadcast` commands, and is used once to
migrate accounts saved by the old single-user version to you. To get
it: open **@userinfobot** in Telegram, press Start, and copy your
numeric **Id**. (If `OWNER_ID` is unset, `/stats`, `/users` and `/broadcast`
are simply unavailable.)

## Step 3 — Put the code on GitHub (PRIVATE repo)

1. Create a new repository on GitHub and set it to **Private**.
2. Push this folder to it:

   ```bash
   cd telegram-authenticator-bot
   git init
   git add .
   git commit -m "Private authenticator bot"
   git branch -M main
   git remote add origin https://github.com/YOUR_USERNAME/YOUR_REPO.git
   git push -u origin main
   ```

3. Double-check on GitHub that `.env`, `*.db` and backup files are
   **not** in the repo. (They shouldn't be — see `.gitignore`.)

## Step 4 — Deploy on Railway

1. Go to [railway.com](https://railway.com) → **New Project** →
   **Deploy from GitHub repo** → pick your private repo.
2. Open the created service → **Variables** and add:

   | Variable | Value |
   |---|---|
   | `BOT_TOKEN` | token from BotFather |
   | `OWNER_ID` | your Telegram user ID — enables owner-only `/stats` + `/users` + `/broadcast`, migrates old single-user accounts |
   | `ENCRYPTION_KEY` | any long random string (16+ chars); never change it later |
   | `DB_PATH` | `/data/authenticator.db` |
   | `BOT_USERNAME` | bot username without `@` (website Telegram login; see Website setup) |

3. **Add a volume** so the database survives redeploys:
   service → **Settings** (or right-click the service) → **Add Volume**,
   mount path: `/data`.
   ⚠️ Without a volume, Railway wipes the database on every deploy and
   you lose all saved accounts.
4. Deploy. Railway builds with Nixpacks and starts `python bot.py`
   (see `railway.json` / `Procfile`). Check **Deployments → Logs**:
   you should see `Bot starting (multi-user, open to everyone, always ready).`
5. Open your bot in Telegram, send `/start`, then just send your first
   secret key — it is added automatically. Friends can do the same;
   their accounts stay separate from yours.

> **Upgrading from the single-user version:** keep `OWNER_ID` set to
> your ID for the first deploy — existing accounts are migrated to you
> automatically, with no data loss. After that, `OWNER_ID` may stay or
> be removed.

### Running continuously

Railway keeps the service running 24/7 and restarts it on failure
(`restartPolicyType: ON_FAILURE`). The bot uses Telegram long polling
and the website listens on Railway's `PORT` in the same process.
Your accounts stay in the volume database and both bot and website
are ready immediately after each redeploy.

> Changing `ENCRYPTION_KEY` later: existing secrets and backups were
> encrypted with the old key and will no longer decrypt, and there is
> no way to recover them. Pick a long random string once and keep it.

## Run locally (optional, for testing)

```bash
python3 -m venv venv
source venv/bin/activate        # Windows: venv\Scripts\activate
pip install -r requirements.txt

export BOT_TOKEN="123456789:AA..."
export OWNER_ID="123456789"  # owner-only /stats + /users + /broadcast
export ENCRYPTION_KEY="a-long-random-string-keep-it-secret"
export DB_PATH="./authenticator.db"
export BOT_USERNAME="my_private_auth_bot"  # website login
# website then runs at http://localhost:8080 (PORT env to change)
python bot.py
```

## Backup file format

`/backup` sends a JSON file:

```json
{
  "format": "telegram-authenticator-backup",
  "version": 1,
  "created_at": "2026-12-30T05:00:00+00:00",
  "salt": "<base64 PBKDF2 salt>",
  "accounts": [
    {"name": "GitHub", "secret_enc": "<base64 Fernet token>"}
  ]
}
```

Each `secret_enc` is the TOTP secret encrypted with Fernet using a key
derived from `ENCRYPTION_KEY` + the `salt` in the file
(PBKDF2-HMAC-SHA256, 600,000 iterations). `/restore` reverses this with
the current `ENCRYPTION_KEY` (no password prompt), so a backup only
restores while `ENCRYPTION_KEY` is unchanged. Accounts that already
exist (same name or same secret) are skipped, never overwritten.

## How codes are generated

Standard TOTP (RFC 6238): SHA1, 6 digits, 30-second interval, UTC time —
the same as Google/Microsoft Authenticator. The code message edits
itself every 5 seconds with the countdown and the next code. The
`/accounts` all-codes message refreshes the same way.

**Auto-delete:** code messages (single OTP, `/accounts`, search
results) and export-QR photos delete themselves after **5 minutes**
(refreshing stops then, and immediately when accounts are deleted or a
new code view opens — requesting a new code view deletes the previous
code message right away). Every other message the bot sends deletes
after **2 minutes**, except the `/start` message, which is permanent
and never auto-deletes — including the backup file, so download it promptly. Make sure the server clock is correct (Railway's is); TOTP
codes fail if clocks drift.

Gmail latency: Railway logs show `Gmail IDLE notification received`, fetch ms, and `notify->sent` ms per code batch (no codes/passwords logged), so slow delivery can be traced.
