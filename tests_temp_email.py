#!/usr/bin/env python3
"""Tests for the Kuku.lu Temporary Email feature (mocked HTTP).

Run:  python tests_temp_email.py
No network, no Telegram token needed (a dummy token is set so the
Application can be built). Exits non-zero on the first failure.
"""
import asyncio
import os
import sys
import tempfile
import types

os.environ.setdefault("BOT_TOKEN", "123456789:AAEtesttokenfortests1234567890ab")
os.environ.setdefault("ENCRYPTION_KEY", "test-encryption-key-1234567890")
_TMP = tempfile.mkdtemp(prefix="temp-email-tests-")
os.environ["DB_PATH"] = os.path.join(_TMP, "test.db")

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bot  # noqa: E402

PASS = []


def check(name, condition):
    assert condition, f"FAILED: {name}"
    PASS.append(name)
    print(f"ok - {name}")


SESSION_PAGE = (
    "<html><script>var u='recv._ajax.php?nopost=1"
    "&csrf_token_check=abc123csrf';</script></html>")
ADDR_LIST = (
    "<!-- [OK] -->"
    '<span id="area_mailaddr_aaa111">first@instmail.uk</span>'
    '<span id="area_mailaddr_bbb222">second@usako.net</span>')
INBOX_FIXTURE = """<!-- [OK] -->
<div class="mail">
  <div>LBank &lt;noreply@lbank.com&gt;</div>
  <div>Your verification code</div>
  <div>2026-12-30 21:15</div>
  <div>first@instmail.uk</div>
  <script>openMailData('1001','keyAAA','x');</script>
</div>
<div class="mail" onclick="openMailData(&quot;1002&quot;,&quot;keyBBB&quot;)">
  <div>Shop &lt;order@shop.example&gt;</div>
  <div>Order shipped</div>
  <div>2026-12-30 22:01</div>
  <div>second@usako.net</div>
</div>
"""
# openMailData with double quotes inside an attribute is not the real
# shape; use the JS-call shape for the second entry too.
INBOX_FIXTURE = INBOX_FIXTURE.replace(
    """<div class="mail" onclick="openMailData(&quot;1002&quot;,&quot;keyBBB&quot;)">""",
    '<div class="mail">').replace(
    "<div>second@usako.net</div>\n</div>",
    "<div>second@usako.net</div>\n"
    "  <script>openMailData(\"1002\", \"keyBBB\");</script>\n</div>")
EMPTY_INBOX = ('<!-- [OK] -->\r\n<div style="padding-top:5px;">'
               '<script>$(function(){ $.ajax({url:'
               '"smphone.app.recv._ajax.php", data:'
               '"action=updateUnreadCnt&nopost=1"}); });</script></div>')
MAIL_CONTENT = ("<!-- [OK] --><div><p>Hello,</p>"
                "<p>Your verification code is <b>482913</b>.</p>"
                "<p>Do not share it.</p></div>")


class MockTransport:
    """Routes like Kuku.lu; records calls for assertions."""

    def __init__(self, mode="ok"):
        self.mode = mode
        self.calls = []
        self.deleted = False

    async def __call__(self, method, url, params, data, headers, cookies):
        self.calls.append((method, url, params, data, headers, cookies))
        if self.mode == "challenge":
            return 403, "<title>Just a moment...</title> cloudflare", {}
        if url.endswith("/index.php") and not params:
            return 200, SESSION_PAGE, {
                "cookie_sessionhash": "SHASH:test",
                "cookie_csrf_token": "abc123csrf",
                "cookie_setlang": "ja"}
        if url.endswith("/ja.php"):
            return 200, (
                '<input type="radio" name="input_manualmaildomain" '
                'value="instmail.uk">'
                '<input type="radio" name="input_manualmaildomain" '
                'value="usako.net">'
                '<input type="radio" name="input_manualmaildomain" '
                'value="eay.jp">'
                '<div id="area_numberview">223445011079</div>'
                '<span id="area_passwordview_copy">TestPass123!</span>'), {}
        if params and params.get("action") == "checkNewMailUser":
            if params.get("newuser") == "takenname":
                return 200, ("OFFER:takenname@instmail.uk,"
                             "takenname123,instmail.uk,"), {}
            if params.get("newuser") == "admin":
                return 200, "NG:reserved word blocked", {}
            return 200, "OK", {}
        if params and params.get("action") == "addMailAddrByManual":
            return 200, (f"OK:{params['newuser']}"
                         f"@{params['newdomain']}"), {}
        if params and params.get("action") == "addMailAddrByAuto":
            if self.mode == "ng":
                return 200, "NG:recaptcha required", {}
            return 200, "OK:newaddr42@instmail.uk", {}
        if "addrlist" in url:
            if params and params.get("action") == "delAddrList":
                self.deleted = True
                return 200, ("<!-- [OK] -->"
                             '<span id="area_mailaddr_bbb222">'
                             "second@usako.net</span>"), {}
            return 200, ADDR_LIST, {}
        if url.endswith("/recv._ajax.php"):
            return 200, (EMPTY_INBOX if self.mode == "empty"
                         else INBOX_FIXTURE), {}
        if url.endswith("/smphone.app.recv.view.php"):
            assert data["num"] in ("1001", "1002")
            return 200, MAIL_CONTENT, {}
        return 404, "not found", {}


def make_state():
    db = bot.Database(os.path.join(_TMP, f"db{len(PASS)}.db"))
    return bot.BotState(db, bot.derive_fernet("test-key-1234567890",
                                              b"0" * 16))


class FakeMessage:
    def __init__(self, chat_id=111, message_id=5):
        self.chat_id = chat_id
        self.message_id = message_id

    async def reply_text(self, text, **kwargs):
        return FakeMessage(self.chat_id, self.message_id + 1)


class FakeQuery:
    def __init__(self, data):
        self.data = data
        self.message = FakeMessage()
        self.edited = None
        self.answered = False

    async def answer(self, *a, **k):
        self.answered = True

    async def edit_message_text(self, text, **kwargs):
        self.edited = (text, kwargs)
        return self.message


def fake_update(uid, callback_data):
    query = FakeQuery(callback_data)
    return types.SimpleNamespace(
        effective_user=types.SimpleNamespace(id=uid),
        effective_message=query.message,
        callback_query=query)


def fake_context(st):
    app = types.SimpleNamespace(bot_data={"state": st}, bot=FakeBot())
    return types.SimpleNamespace(application=app, bot=app.bot, args=[])


class FakeBot:
    def __init__(self):
        self.sent = []

    async def send_message(self, chat_id, text, **kwargs):
        self.sent.append((chat_id, text, kwargs))
        return FakeMessage(chat_id, 900 + len(self.sent))

    async def delete_message(self, chat_id, message_id):
        return True

    async def send_chat_action(self, chat_id, action):
        return True


async def main():
    # --- session creation: ja headers, csrf + cookies parsed -------
    transport = MockTransport()
    client = bot.KukuClient(transport=transport)
    sess = await client.create_session()
    check("session csrf parsed", sess["csrf"] == "abc123csrf")
    check("session cookie stored",
          sess["cookies"].get("cookie_sessionhash") == "SHASH:test")
    headers = transport.calls[0][4]
    check("ja Accept-Language", headers["Accept-Language"].startswith("ja"))
    check("mobile UA", "Mobile" in headers["User-Agent"])

    # --- address create OK / NG -------------------------------------
    address = await client.create_address(sess)
    check("create address OK", address == "newaddr42@instmail.uk")
    ng_client = bot.KukuClient(transport=MockTransport(mode="ng"))
    try:
        await ng_client.create_address(sess)
        check("create address NG raises", False)
    except bot.KukuError:
        check("create address NG raises", True)

    # --- addrlist parse + Kuku-side delete --------------------------
    addresses = await client.list_addresses(sess)
    check("addrlist parse", addresses == [
        ("first@instmail.uk", "aaa111"),
        ("second@usako.net", "bbb222")])
    check("delete_address via delAddrList",
          await client.delete_address(sess, "first@instmail.uk") is True)
    del_call = [c for c in transport.calls
                if c[2] and c[2].get("action") == "delAddrList"][0]
    check("delAddrList num_list", del_call[2]["num_list"] == "aaa111,")

    # --- inbox parse (fixture + empty live shape) -------------------
    entries = bot.parse_kuku_inbox(
        INBOX_FIXTURE, {"first@instmail.uk", "second@usako.net"})
    check("inbox entries", [e["num"] for e in entries] == ["1001", "1002"])
    check("inbox key", entries[0]["key"] == "keyAAA")
    check("inbox recipient", entries[0]["recipient"] == "first@instmail.uk")
    check("inbox subject", "verification" in entries[0]["subject"])
    check("inbox sender", "lbank" in entries[0]["sender"].lower())
    check("inbox date", entries[0]["date"].startswith("2026-12-30"))
    check("empty inbox parses empty", bot.parse_kuku_inbox(EMPTY_INBOX) == [])

    # --- mail content + OTP extraction ------------------------------
    body = await client.fetch_mail_content(sess, "1001", "keyAAA")
    check("content stripped", "482913" in body and "<" not in body)
    check("otp extracted",
          bot.extract_temp_otp("Your verification code", body) == "482913")
    check("no otp in plain mail",
          bot.extract_temp_otp("Order shipped", "Your parcel left.") is None)

    # --- challenge handling -----------------------------------------
    challenge_client = bot.KukuClient(
        transport=MockTransport(mode="challenge"))
    try:
        await challenge_client.create_session()
        check("403 challenge raises KukuChallenge", False)
    except bot.KukuChallenge:
        check("403 challenge raises KukuChallenge", True)

    # --- DB isolation, dedupe, history ------------------------------
    st = make_state()
    for uid in (111, 222):
        st.db.add_temp_email(uid, "first@instmail.uk")
        mid = st.db.add_temp_message(
            uid, "first@instmail.uk", "1001", "k", "LBank",
            "Your verification code", body, "482913", "2026-12-30")
        check(f"message saved user {uid}", mid is not None)
        check(f"dedupe user {uid}",
              st.db.add_temp_message(
                  uid, "first@instmail.uk", "1001", "k", "x", "y",
                  "", None, "") is None)
    check("isolation: emails", st.db.count_temp_emails(111) == 1
          and st.db.count_temp_emails(222) == 1)
    check("isolation: history",
          len(st.db.list_temp_otp_history(111)) == 1)
    other_id = st.db.list_temp_emails(222)[0]["id"]
    check("isolation: cannot delete other's email",
          st.db.delete_temp_email(111, other_id) is False)

    # --- session cookies encrypted at rest --------------------------
    bot._save_temp_session(st, 111, sess)
    row = st.db.get_temp_session(111)
    check("cookies encrypted", b"SHASH" not in bytes(row["enc_cookies"]))
    check("session roundtrip",
          bot._load_temp_session(st, 111)["cookies"]["cookie_sessionhash"]
          == "SHASH:test")

    # --- sync inbox: save + notify once, dedupe on second run -------
    st2 = make_state()
    st2.db.add_temp_email(111, "first@instmail.uk")
    st2.db.add_temp_email(111, "second@usako.net")
    fake_bot = FakeBot()
    app = types.SimpleNamespace(bot_data={"state": st2}, bot=fake_bot)
    new = await bot._temp_sync_inbox(st2, 111, sess, notify_app=app,
                                     client=client)
    check("sync saves 2 new", new == 2)
    check("sync notified owner only",
          len(fake_bot.sent) == 2
          and all(chat == 111 for chat, _t, _k in fake_bot.sent))
    otp_msgs = [t for _c, t, _k in fake_bot.sent if "482913" in t]
    check("otp in notification", len(otp_msgs) >= 1)
    kb = fake_bot.sent[0][2]["reply_markup"]
    labels = [b.text for row_ in kb.inline_keyboard for b in row_]
    check("notify buttons Copy OTP/Read/Inbox",
          "📋 Copy OTP" in labels and "📖 Read" in labels
          and "📥 Inbox" in labels)
    new2 = await bot._temp_sync_inbox(st2, 111, sess, notify_app=app,
                                      client=client)
    check("second sync dedupes", new2 == 0 and len(fake_bot.sent) == 2)
    for task in list(st2.delete_tasks.values()):
        task.cancel()

    # --- poller challenge: backoff, session stays active ------------
    st3 = make_state()
    st3.db.add_temp_email(111, "first@instmail.uk")
    bot._save_temp_session(st3, 111, sess)
    real_client = bot.KUKU_CLIENT
    bot.KUKU_CLIENT = challenge_client
    try:
        app3 = types.SimpleNamespace(bot_data={"state": st3},
                                     bot=FakeBot())
        await bot._temp_poll_user(app3, 111)
    finally:
        bot.KUKU_CLIENT = real_client
    check("challenge backoff set", 111 in st3.temp_retry_after)
    check("challenge keeps session active",
          st3.db.get_temp_session(111)["status"] == "active")

    # --- delete confirm flow (ask -> confirm, Kuku delete tried) ----
    st4 = make_state()
    st4.db.add_temp_email(111, "first@instmail.uk")
    email_id = st4.db.list_temp_emails(111)[0]["id"]
    bot._save_temp_session(st4, 111, sess)
    ctx = fake_context(st4)
    update = fake_update(111, f"temp:del:{email_id}")
    await bot.on_temp_button(update, ctx)
    text, kwargs = update.callback_query.edited
    cbs = [b.callback_data for row_ in kwargs["reply_markup"].inline_keyboard
           for b in row_]
    check("delete asks confirmation",
          f"temp:delconfirm:{email_id}" in cbs
          and st4.db.count_temp_emails(111) == 1)
    mock_client = bot.KukuClient(transport=MockTransport())
    bot.KUKU_CLIENT = mock_client
    try:
        update2 = fake_update(111, f"temp:delconfirm:{email_id}")
        await bot.on_temp_button(update2, ctx)
    finally:
        bot.KUKU_CLIENT = real_client
    check("delete confirm removes local",
          st4.db.count_temp_emails(111) == 0)
    check("delete confirm text",
          "Deleted here and on Kuku.lu" in update2.callback_query.edited[0])
    for task in list(st4.delete_tasks.values()):
        task.cancel()

    # --- limit message ----------------------------------------------
    st5 = make_state()
    for i in range(bot.MAX_TEMP_EMAILS_PER_USER):
        st5.db.add_temp_email(111, f"addr{i}@instmail.uk")
    update3 = fake_update(111, "temp:new")
    await bot.on_temp_button(update3, fake_context(st5))
    check("20-email limit message",
          "Limit reached" in update3.callback_query.edited[0])
    for task in list(st5.delete_tasks.values()):
        task.cancel()

    # --- custom name validation -------------------------------------
    check("custom name ok",
          bot.validate_custom_name("Salauddin79")[0] == "salauddin79")
    check("custom name dot/underscore/hyphen",
          bot.validate_custom_name("a.b_c-d")[0] == "a.b_c-d")
    check("custom name full address stripped",
          bot.validate_custom_name("abc@instmail.uk")[0] == "abc")
    for bad in ("", "a b", "a!b", ".abc", "abc.", "a..b", "a" * 41):
        check(f"custom name rejected {bad[:8]!r}",
              bot.validate_custom_name(bad)[0] is None)
    check("custom name 40 ok",
          bot.validate_custom_name("a" * 40)[0] == "a" * 40)

    # --- custom create / taken / reserved / domains -----------------
    domains = await client.list_domains(sess)
    check("domains parsed live shape",
          domains == ["instmail.uk", "usako.net", "eay.jp"])
    custom = await client.create_custom_address(
        sess, "myname79", "usako.net")
    check("custom create OK", custom == "myname79@usako.net")
    manual_call = [c for c in transport.calls if c[2] and
                   c[2].get("action") == "addMailAddrByManual"][0]
    check("manual params", manual_call[2]["newuser"] == "myname79"
          and manual_call[2]["newdomain"] == "usako.net")
    try:
        await client.create_custom_address(sess, "takenname",
                                           "instmail.uk")
        check("taken raises KukuNameTaken", False)
    except bot.KukuNameTaken as exc:
        check("taken raises KukuNameTaken",
              exc.suggested == "takenname123")
    try:
        await client.create_custom_address(sess, "admin", "instmail.uk")
        check("reserved NG raises", False)
    except bot.KukuNameTaken:
        check("reserved NG raises", False)
    except bot.KukuError:
        check("reserved NG raises", True)

    # --- custom flow: ask -> name -> domain pick -> saved -----------
    st6 = make_state()
    bot._save_temp_session(st6, 111, sess)
    ctx6 = fake_context(st6)
    bot.KUKU_CLIENT = bot.KukuClient(transport=MockTransport())
    try:
        upd = fake_update(111, "temp:custom")
        await bot.on_temp_button(upd, ctx6)
        check("custom ask sets pending",
              st6.get_pending(111)[0] == "temp_custom_name")
        check("custom ask text",
              "Custom Email" in upd.callback_query.edited[0])
        # name via plain-text handler
        msg = FakeMessage()
        msg.text = "MyName79"
        text_update = types.SimpleNamespace(
            effective_user=types.SimpleNamespace(id=111),
            effective_message=msg, callback_query=None)
        sent_texts = []
        async def fake_reply(text, **kwargs):
            sent_texts.append((text, kwargs))
            return FakeMessage()
        msg.reply_text = fake_reply
        await bot.on_plain_text(text_update, ctx6)
        check("domain picker pending",
              st6.get_pending(111)[0] == "temp_custom_domain")
        check("domain picker shows name",
              "myname79@" in sent_texts[-1][0])
        kb = sent_texts[-1][1]["reply_markup"]
        cbs = [b.callback_data for r in kb.inline_keyboard for b in r]
        check("domain buttons", "temp:cdom:0" in cbs
              and "temp:cdom:2" in cbs)
        upd2 = fake_update(111, "temp:cdom:1")  # usako.net
        await bot.on_temp_button(upd2, ctx6)
        check("custom saved for user",
              [r["email"] for r in st6.db.list_temp_emails(111)]
              == ["myname79@usako.net"])
        check("custom isolation",
              st6.db.count_temp_emails(222) == 0)
        check("custom success text",
              "myname79@usako.net" in upd2.callback_query.edited[0])
        # taken flow offers suggestion, creates nothing
        st6.set_pending(111, "temp_custom_domain",
                        {"name": "takenname",
                         "domains": ["instmail.uk"]})
        upd3 = fake_update(111, "temp:cdom:0")
        await bot.on_temp_button(upd3, ctx6)
        check("taken message + suggestion",
              "already taken" in upd3.callback_query.edited[0]
              and "takenname123@instmail.uk"
              in upd3.callback_query.edited[0])
        check("taken saved nothing extra",
              st6.db.count_temp_emails(111) == 1)
        upd4 = fake_update(111, "temp:csuggest")
        await bot.on_temp_button(upd4, ctx6)
        check("suggestion accepted + saved",
              "takenname123@instmail.uk"
              in [r["email"] for r in st6.db.list_temp_emails(111)])
        # invalid name stays pending
        st6.set_pending(111, "temp_custom_name")
        msg.text = "bad name!"
        await bot.on_plain_text(text_update, ctx6)
        check("invalid name retry pending",
              st6.get_pending(111)[0] == "temp_custom_name")
        # limit blocks custom too
        st7 = make_state()
        for i in range(bot.MAX_TEMP_EMAILS_PER_USER):
            st7.db.add_temp_email(111, f"addr{i}@instmail.uk")
        upd5 = fake_update(111, "temp:custom")
        await bot.on_temp_button(upd5, fake_context(st7))
        check("custom limit message",
              "Limit reached" in upd5.callback_query.edited[0])
        for task in list(st7.delete_tasks.values()):
            task.cancel()
    finally:
        bot.KUKU_CLIENT = real_client
    for task in list(st6.delete_tasks.values()):
        task.cancel()

    # --- login ID/password ------------------------------------------
    check("parse login credentials",
          bot.parse_kuku_login_credentials(
              '<div id="area_numberview">123456789012</div>'
              '<span id="area_passwordview_copy">Abc[123xyz</span>')
          == ("123456789012", "Abc[123xyz"))
    check("parse login credentials missing -> None",
          bot.parse_kuku_login_credentials("<html></html>") is None)
    creds = await client.login_credentials(sess)
    check("login_credentials via ja.php",
          creds == ("223445011079", "TestPass123!"))
    # handler: shows own ID/password, copy buttons, 2-min ttl
    st8 = make_state()
    ctx8 = fake_context(st8)
    real_client2 = bot.KUKU_CLIENT
    bot.KUKU_CLIENT = bot.KukuClient(transport=MockTransport())
    try:
        upd8 = fake_update(111, "temp:logininfo")
        await bot.on_temp_button(upd8, ctx8)
        shown = upd8.callback_query.edited[0]
        check("login info shows ID", "223445011079" in shown)
        check("login info shows password", "TestPass123!" in shown)
        check("login info secret warning", "Keep them secret" in shown)
        kb8 = upd8.callback_query.edited[1]["reply_markup"]
        copy_vals = [b.copy_text.text for row_ in kb8.inline_keyboard
                     for b in row_ if getattr(b, "copy_text", None)]
        check("login copy buttons", copy_vals ==
              ["223445011079", "TestPass123!"])
        check("login info auto-delete scheduled",
              len(st8.delete_tasks) == 1)
        # isolation: another user gets their own session/creds fetch
        upd9 = fake_update(222, "temp:logininfo")
        await bot.on_temp_button(upd9, ctx8)
        check("login info per-user session",
              st8.db.get_temp_session(111) is not None
              and st8.db.get_temp_session(222) is not None)
    finally:
        bot.KUKU_CLIENT = real_client2
    for task in list(st8.delete_tasks.values()):
        task.cancel()

    # --- menus + app builds -----------------------------------------
    main_labels = [b.text for row_ in bot.start_keyboard().inline_keyboard
                   for b in row_]
    check("main menu buttons",
          "🔐 Authenticator" in main_labels
          and "📧 Temporary Email" in main_labels)
    temp_labels = [b.text for row_ in
                   bot.temp_menu_keyboard(st5, 111).inline_keyboard
                   for b in row_]
    for label in ("➕ New Email", "✏️ Custom Email", "📋 My Emails",
                  "📥 Inbox",
                  "🔢 OTP History", "🔄 Refresh Inbox",
                  "🔑 Login ID/Password",
                  "⬅️ Back to Main Menu"):
        check(f"temp menu: {label}", label in temp_labels)
    for var in list(os.environ):  # VM proxy env breaks httpx parsing
        if "proxy" in var.lower():
            del os.environ[var]
    app_built = bot.build_application()
    patterns = [getattr(h, "pattern", None)
                for group in app_built.handlers.values() for h in group]
    check("temp handler registered",
          any(p is not None and "temp:" in p.pattern for p in patterns))
    check("existing handlers intact",
          any(p is not None and "gmail:" in p.pattern for p in patterns)
          and any(p is not None and "menu:" in p.pattern for p in patterns))

    print(f"\nALL {len(PASS)} CHECKS PASSED")


if __name__ == "__main__":
    asyncio.run(main())
