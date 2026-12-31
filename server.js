const path = require('path');
const fs = require('fs');
const http = require('http');
const crypto = require('crypto');
const express = require('express');
const { Server } = require('socket.io');

const PORT = process.env.PORT || 3000;
const DATA_FILE = path.join(__dirname, 'server-data.json');

const ROUND_DURATION = 60;
const LOCK_AT_SECONDS = 5;
const RESULT_COOLDOWN = 5;

const ADMIN_USERNAME = 'manh2010';
const ADMIN_PASSWORD = '2010';
const ADMIN_START_BALANCE = 100000000;
const NEW_USER_BONUS = 2000;
const TICKET_MAX_AMOUNT = 2000;
const WITHDRAW_MIN_AMOUNT = 20000;
const WITHDRAW_MAX_AMOUNT = 20000;

function nowTimeStr(ts = Date.now()) {
  const d = new Date(ts);
  return `${String(d.getHours()).padStart(2, '0')}:${String(d.getMinutes()).padStart(2, '0')}`;
}

function todayDateStr(offsetDays = 0) {
  const d = new Date(Date.now() + offsetDays * 86400000);
  return `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, '0')}-${String(d.getDate()).padStart(2, '0')}`;
}

function generateDiceForOutcome(outcome) {
  for (let i = 0; i < 200; i++) {
    const d = [
      1 + Math.floor(Math.random() * 6),
      1 + Math.floor(Math.random() * 6),
      1 + Math.floor(Math.random() * 6)
    ];
    const sum = d[0] + d[1] + d[2];
    if ((outcome === 'tai' && sum >= 11) || (outcome === 'xiu' && sum <= 10)) return d;
  }
  return outcome === 'tai' ? [4, 5, 6] : [1, 2, 3];
}

function createSampleHistory(startSessionId) {
  const list = [];
  const baseId = startSessionId - 20;
  for (let i = 0; i < 20; i++) {
    const d = [
      1 + Math.floor(Math.random() * 6),
      1 + Math.floor(Math.random() * 6),
      1 + Math.floor(Math.random() * 6)
    ];
    const sum = d[0] + d[1] + d[2];
    list.push({
      sessionId: baseId + i,
      dice: d,
      sum,
      outcome: sum >= 11 ? 'tai' : 'xiu',
      ts: Date.now() - (20 - i) * 60000
    });
  }
  return list;
}

function loadStore() {
  const fallback = {
    users: {
      [ADMIN_USERNAME]: {
        password: ADMIN_PASSWORD,
        balance: ADMIN_START_BALANCE,
        role: 'admin',
        createdAt: Date.now(),
        betHistory: [],
        checkin: { nextDay: 1, lastDate: '', lastCheckinDate: '', streak: 0, cycleCount: 0, history: [] }
      }
    },
    sessionId: 4252979,
    history: [],
    chat: [],
    tickets: [],
    withdraws: [],
    giftcodes: [],
    linkTasks: [],
    linkSubmissions: [],
    aiServerEnabled: true,
    aiStats: { wins: 0, losses: 0, lastEvaluatedSessionId: null }
  };

  try {
    if (fs.existsSync(DATA_FILE)) {
      const parsed = JSON.parse(fs.readFileSync(DATA_FILE, 'utf8'));
      const store = Object.assign({}, fallback, parsed || {});
      store.users = store.users && typeof store.users === 'object' ? store.users : fallback.users;
      if (!store.users[ADMIN_USERNAME]) {
        store.users[ADMIN_USERNAME] = fallback.users[ADMIN_USERNAME];
      }
      store.sessionId = parseInt(store.sessionId, 10) || 4252979;
      if (!Array.isArray(store.history) || store.history.length === 0) {
        store.history = createSampleHistory(store.sessionId);
      }
      store.chat = Array.isArray(store.chat) ? store.chat : [];
      store.tickets = Array.isArray(store.tickets) ? store.tickets : [];
      store.withdraws = Array.isArray(store.withdraws) ? store.withdraws : [];
      store.giftcodes = Array.isArray(store.giftcodes) ? store.giftcodes : [];
      store.linkTasks = Array.isArray(store.linkTasks) ? store.linkTasks : [];
      store.linkSubmissions = Array.isArray(store.linkSubmissions) ? store.linkSubmissions : [];
      store.aiServerEnabled = typeof store.aiServerEnabled === 'boolean' ? store.aiServerEnabled : true;
      store.aiStats = store.aiStats && typeof store.aiStats === 'object'
        ? store.aiStats
        : { wins: 0, losses: 0, lastEvaluatedSessionId: null };
      return store;
    }
  } catch (e) {
    console.error('Lỗi đọc server-data.json:', e);
  }
  fallback.history = createSampleHistory(fallback.sessionId);
  return fallback;
}

const store = loadStore();
let saveTimer = null;
function saveStore() {
  if (saveTimer) return;
  saveTimer = setTimeout(() => {
    saveTimer = null;
    try {
      fs.writeFileSync(DATA_FILE, JSON.stringify(store, null, 2), 'utf8');
    } catch (e) {
      console.error('Lỗi ghi server-data.json:', e);
    }
  }, 150);
}

const sessions = new Map(); // token -> username
const socketAuth = new Map(); // socket.id -> { username, token }

// Trạng thái ván đấu chung toàn server (CHỈ TÍNH NGƯỜI THẬT, KHÔNG BOT)
const round = {
  state: 'betting', // betting | locked | shaking | squeezing | result
  timeLeft: ROUND_DURATION,
  sessionId: store.sessionId,
  betsByUser: new Map(), // username -> { tai, xiu }
  plannedOutcome: null,
  plannedDice: null,
  currentDice: [1, 2, 3],
  lastResult: null,
  aiPrediction: null
};

function computeAiPredictionForSession(sid) {
  if (round.aiPrediction && round.aiPrediction.sessionId === sid) return round.aiPrediction;
  const outcome = Math.random() < 0.5 ? 'tai' : 'xiu';
  const lowOutcome = outcome === 'tai' ? 'xiu' : 'tai';
  const highPercent = 58 + Math.floor(Math.random() * 27);
  const lowPercent = 100 - highPercent;
  const highName = outcome === 'tai' ? 'TÀI' : 'XỈU';
  round.aiPrediction = {
    sessionId: sid,
    outcome,
    lowOutcome,
    highPercent,
    lowPercent,
    reason: `Phiên #${sid}: ${highName} tỉ lệ cao hơn (${highPercent}% / ${lowPercent}%)`
  };
  return round.aiPrediction;
}

function getPoolSummary() {
  let taiPool = 0;
  let xiuPool = 0;
  let taiPlayers = 0;
  let xiuPlayers = 0;

  for (const [, b] of round.betsByUser.entries()) {
    if (b.tai > 0) {
      taiPool += b.tai;
      taiPlayers += 1;
    }
    if (b.xiu > 0) {
      xiuPool += b.xiu;
      xiuPlayers += 1;
    }
  }

  return {
    tai: { pool: taiPool, players: taiPlayers },
    xiu: { pool: xiuPool, players: xiuPlayers }
  };
}

function isAdminUsername(username) {
  if (!username || !store.users[username]) return false;
  return username === ADMIN_USERNAME || store.users[username].role === 'admin';
}

function getAdminPayload() {
  const usersSummary = Object.keys(store.users).sort((a, b) => {
    const aAdm = isAdminUsername(a);
    const bAdm = isAdminUsername(b);
    if (aAdm && !bAdm) return -1;
    if (!aAdm && bAdm) return 1;
    return a.localeCompare(b);
  }).map((username) => {
    const u = store.users[username];
    return {
      username,
      password: u.password,
      balance: Math.max(0, Math.floor(Number(u.balance) || 0)),
      role: u.role || (username === ADMIN_USERNAME ? 'admin' : 'user')
    };
  });

  const plannedTotal = Array.isArray(round.plannedDice)
    ? round.plannedDice[0] + round.plannedDice[1] + round.plannedDice[2]
    : null;

  return {
    sessionId: round.sessionId,
    state: round.state,
    plannedOutcome: round.plannedOutcome,
    plannedDice: round.plannedDice,
    plannedTotal,
    aiServerEnabled: !!store.aiServerEnabled,
    users: usersSummary,
    tickets: store.tickets,
    withdraws: store.withdraws,
    giftcodes: store.giftcodes,
    linkTasks: store.linkTasks,
    linkSubmissions: store.linkSubmissions
  };
}

function broadcastState() {
  const pools = getPoolSummary();
  const baseState = {
    sessionId: round.sessionId,
    state: round.state,
    timeLeft: round.timeLeft,
    pools,
    dice: round.currentDice,
    lastResult: round.lastResult,
    history: store.history.slice(-50),
    chat: store.chat.slice(-80),
    aiServerEnabled: !!store.aiServerEnabled,
    aiPrediction: computeAiPredictionForSession(round.sessionId),
    aiStats: store.aiStats,
    onlineCount: socketAuth.size
  };

  for (const [sockId, auth] of socketAuth.entries()) {
    const sock = io.sockets.sockets.get(sockId);
    if (!sock) continue;
    const u = auth.username && store.users[auth.username] ? store.users[auth.username] : null;
    const userBets = auth.username && round.betsByUser.get(auth.username)
      ? round.betsByUser.get(auth.username)
      : { tai: 0, xiu: 0 };

    sock.emit('state:sync', {
      ...baseState,
      user: u ? {
        username: auth.username,
        role: u.role || (isAdminUsername(auth.username) ? 'admin' : 'user'),
        balance: Math.max(0, Math.floor(Number(u.balance) || 0)),
        bets: userBets,
        betHistory: Array.isArray(u.betHistory) ? u.betHistory.slice(0, 100) : [],
        checkin: u.checkin || { nextDay: 1, lastDate: '', lastCheckinDate: '', streak: 0, cycleCount: 0, history: [] }
      } : null,
      linkTasks: store.linkTasks,
      myLinkSubmissions: auth.username
        ? store.linkSubmissions.filter((s) => s.username === auth.username)
        : [],
      admin: u && isAdminUsername(auth.username) ? getAdminPayload() : null
    });
  }
}

function pushSystemChat(text) {
  store.chat.push({
    username: 'Hệ thống',
    role: 'system',
    text,
    time: nowTimeStr(),
    ts: Date.now()
  });
  if (store.chat.length > 80) store.chat.splice(0, store.chat.length - 80);
  saveStore();
}

function planRoundResult() {
  round.plannedOutcome = Math.random() < 0.5 ? 'tai' : 'xiu';
  round.plannedDice = generateDiceForOutcome(round.plannedOutcome);
  computeAiPredictionForSession(round.sessionId);
}

function startBettingRound() {
  round.state = 'betting';
  round.timeLeft = ROUND_DURATION;
  round.betsByUser.clear();
  round.lastResult = null;
  planRoundResult();
  broadcastState();
}

function finishRoundAndSettle() {
  round.state = 'result';
  const dice = Array.isArray(round.currentDice) ? round.currentDice : [1, 2, 3];
  const sum = dice[0] + dice[1] + dice[2];
  const outcome = sum >= 11 ? 'tai' : 'xiu';

  const entry = {
    sessionId: round.sessionId,
    dice: [...dice],
    sum,
    outcome,
    ts: Date.now()
  };
  store.history.push(entry);
  if (store.history.length > 50) store.history = store.history.slice(-50);
  round.lastResult = entry;

  if (round.aiPrediction && round.aiPrediction.sessionId === round.sessionId) {
    if (store.aiStats.lastEvaluatedSessionId !== round.sessionId) {
      if (round.aiPrediction.outcome === outcome) store.aiStats.wins += 1;
      else store.aiStats.losses += 1;
      store.aiStats.lastEvaluatedSessionId = round.sessionId;
    }
  }

  const personalSettlements = new Map();
  for (const [username, b] of round.betsByUser.entries()) {
    const u = store.users[username];
    if (!u) continue;
    const side = b.tai > 0 ? 'tai' : (b.xiu > 0 ? 'xiu' : null);
    if (!side) continue;
    const betAmount = b[side];
    const isWin = side === outcome;
    const profit = isWin ? betAmount : -betAmount;
    if (isWin) {
      u.balance = Math.max(0, Math.floor(Number(u.balance) || 0)) + betAmount * 2;
    }
    if (!Array.isArray(u.betHistory)) u.betHistory = [];
    u.betHistory.unshift({
      sessionId: round.sessionId,
      time: nowTimeStr(),
      side,
      betAmount,
      outcome,
      sum,
      profit
    });
    if (u.betHistory.length > 100) u.betHistory.length = 100;
    personalSettlements.set(username, {
      sessionId: round.sessionId,
      side,
      betAmount,
      outcome,
      sum,
      isWin,
      profit
    });
  }

  round.sessionId += 1;
  store.sessionId = round.sessionId;
  saveStore();

  for (const [sockId, auth] of socketAuth.entries()) {
    const sock = io.sockets.sockets.get(sockId);
    if (!sock) continue;
    sock.emit('round:settled', {
      result: entry,
      settlement: auth.username ? (personalSettlements.get(auth.username) || null) : null
    });
  }

  broadcastState();

  setTimeout(() => {
    startBettingRound();
  }, RESULT_COOLDOWN * 1000);
}

let shakeTimeout = null;
function startShakingPhase() {
  round.state = 'shaking';
  round.currentDice = Array.isArray(round.plannedDice)
    ? [...round.plannedDice]
    : generateDiceForOutcome(Math.random() < 0.5 ? 'tai' : 'xiu');
  broadcastState();

  clearTimeout(shakeTimeout);
  shakeTimeout = setTimeout(() => {
    round.state = 'squeezing';
    broadcastState();
  }, 1200);
}

setInterval(() => {
  if (round.state === 'betting' || round.state === 'locked') {
    round.timeLeft = Math.max(0, round.timeLeft - 1);
    if (round.timeLeft <= LOCK_AT_SECONDS && round.timeLeft > 0) {
      round.state = 'locked';
    }
    if (round.timeLeft === 0) {
      startShakingPhase();
    }
    broadcastState();
  }
}, 1000);

const app = express();
const server = http.createServer(app);
const io = new Server(server);

app.use(express.json());
app.get('/', (req, res) => {
  res.sendFile(path.join(__dirname, 'index.html'));
});

io.on('connection', (socket) => {
  socketAuth.set(socket.id, { username: null, token: null });
  broadcastState();

  socket.on('auth:resume', ({ token }) => {
    if (token && sessions.has(token)) {
      const username = sessions.get(token);
      if (store.users[username]) {
        socketAuth.set(socket.id, { username, token });
        broadcastState();
      }
    }
  });

  socket.on('auth:login', ({ username, password }) => {
    const uName = String(username || '').trim();
    const pw = String(password || '').trim();
    const user = store.users[uName];
    if (!user || user.password !== pw) {
      socket.emit('toast', { message: 'Sai tên đăng nhập hoặc mật khẩu!', type: 'lose', sound: 'lose' });
      return;
    }
    const token = crypto.randomBytes(24).toString('hex');
    sessions.set(token, uName);
    socketAuth.set(socket.id, { username: uName, token });
    socket.emit('auth:ok', { token, username: uName, message: `Chào mừng ${uName}!` });
    broadcastState();
  });

  socket.on('auth:register', ({ username, password, confirmPassword }) => {
    const uName = String(username || '').trim();
    const pw = String(password || '').trim();
    const cpw = String(confirmPassword || '').trim();
    if (uName.length < 3 || uName.length > 16) {
      socket.emit('toast', { message: 'Tên đăng nhập phải từ 3 đến 16 ký tự!', type: 'lose' });
      return;
    }
    if (pw.length < 4) {
      socket.emit('toast', { message: 'Mật khẩu tối thiểu 4 ký tự!', type: 'lose' });
      return;
    }
    if (pw !== cpw) {
      socket.emit('toast', { message: 'Mật khẩu xác nhận không khớp!', type: 'lose' });
      return;
    }
    if (store.users[uName]) {
      socket.emit('toast', { message: 'Tên đăng nhập này đã tồn tại!', type: 'lose' });
      return;
    }
    store.users[uName] = {
      password: pw,
      balance: NEW_USER_BONUS,
      role: 'user',
      createdAt: Date.now(),
      betHistory: [],
      checkin: { nextDay: 1, lastDate: '', lastCheckinDate: '', streak: 0, cycleCount: 0, history: [] }
    };
    pushSystemChat(`🎉 Chào mừng thành viên mới ${uName} (+${NEW_USER_BONUS.toLocaleString('en-US')} xu)!`);
    saveStore();

    const token = crypto.randomBytes(24).toString('hex');
    sessions.set(token, uName);
    socketAuth.set(socket.id, { username: uName, token });
    socket.emit('auth:ok', { token, username: uName, message: `Đăng ký thành công! Tặng +${NEW_USER_BONUS.toLocaleString('en-US')} xu!` });
    broadcastState();
  });

  socket.on('auth:logout', () => {
    const auth = socketAuth.get(socket.id);
    if (auth && auth.token) sessions.delete(auth.token);
    socketAuth.set(socket.id, { username: null, token: null });
    socket.emit('auth:logged_out');
    broadcastState();
  });

  socket.on('bet:place', ({ side, amount }) => {
    const auth = socketAuth.get(socket.id);
    if (!auth || !auth.username) {
      socket.emit('toast', { message: 'Vui lòng đăng nhập để đặt cược!', type: 'lose' });
      return;
    }
    if (round.state !== 'betting') {
      socket.emit('toast', { message: 'Đã khóa cược phiên này!', type: 'lose' });
      return;
    }
    if (side !== 'tai' && side !== 'xiu') return;
    const amt = Math.floor(Number(amount) || 0);
    if (amt <= 0) {
      socket.emit('toast', { message: 'Vui lòng nhập số xu muốn cược!', type: 'lose' });
      return;
    }
    const user = store.users[auth.username];
    if (!user || user.balance < amt) {
      socket.emit('toast', { message: 'Số dư không đủ để đặt cược!', type: 'lose' });
      return;
    }
    const curBet = round.betsByUser.get(auth.username) || { tai: 0, xiu: 0 };
    if ((side === 'tai' && curBet.xiu > 0) || (side === 'xiu' && curBet.tai > 0)) {
      socket.emit('toast', { message: 'Mỗi phiên chỉ được cược 1 cửa duy nhất!', type: 'lose' });
      return;
    }
    user.balance -= amt;
    curBet[side] += amt;
    round.betsByUser.set(auth.username, curBet);
    saveStore();

    socket.emit('toast', { message: `Đã cược ${amt.toLocaleString('en-US')} xu vào ${side.toUpperCase()}!`, type: 'win', sound: 'bet' });
    broadcastState();
  });

  socket.on('bowl:open', () => {
    if (round.state === 'squeezing') {
      finishRoundAndSettle();
    }
  });

  socket.on('chat:send', ({ text }) => {
    const auth = socketAuth.get(socket.id);
    if (!auth || !auth.username) {
      socket.emit('toast', { message: 'Vui lòng đăng nhập để chat!', type: 'lose' });
      return;
    }
    const msg = String(text || '').trim().slice(0, 160);
    if (!msg) return;
    store.chat.push({
      username: auth.username,
      role: isAdminUsername(auth.username) ? 'admin' : 'user',
      text: msg,
      time: nowTimeStr(),
      ts: Date.now()
    });
    if (store.chat.length > 80) store.chat.splice(0, store.chat.length - 80);
    saveStore();
    broadcastState();
  });

  socket.on('checkin:claim', () => {
    const auth = socketAuth.get(socket.id);
    if (!auth || !auth.username) return;
    const user = store.users[auth.username];
    if (!user) return;
    const today = todayDateStr(0);
    const yesterday = todayDateStr(-1);
    const st = user.checkin || { nextDay: 1, lastDate: '', lastCheckinDate: '', streak: 0, cycleCount: 0, history: [] };
    if ((st.lastCheckinDate || st.lastDate) === today) {
      socket.emit('toast', { message: 'Hôm nay bạn đã điểm danh rồi!', type: 'lose', sound: 'lose' });
      return;
    }
    const dayClaimed = Math.min(30, Math.max(1, parseInt(st.nextDay, 10) || 1));
    const dayReward = dayClaimed <= 15 ? 500 : dayClaimed <= 23 ? 1000 : dayClaimed <= 28 ? 2000 : dayClaimed === 29 ? 3500 : 5000;
    const newStreak = st.lastCheckinDate === yesterday ? (Number(st.streak) || 0) + 1 : 1;
    const streakBonus = newStreak >= 2 ? newStreak * 50 : 0;
    const totalReward = dayReward + streakBonus;

    user.balance = (Number(user.balance) || 0) + totalReward;
    st.lastDate = today;
    st.lastCheckinDate = today;
    st.streak = newStreak;
    st.history.push({ day: dayClaimed, dayReward, streak: newStreak, streakBonus, reward: totalReward, date: today, ts: Date.now() });
    if (dayClaimed >= 30) {
      st.nextDay = 1;
      st.streak = 0;
      st.cycleCount = (Number(st.cycleCount) || 0) + 1;
    } else {
      st.nextDay = dayClaimed + 1;
    }
    user.checkin = st;
    saveStore();
    socket.emit('toast', { message: `Điểm danh Ngày ${dayClaimed} thành công! +${totalReward.toLocaleString('en-US')} xu!`, type: 'win', sound: 'win' });
    broadcastState();
  });

  socket.on('ticket:create', ({ amount }) => {
    const auth = socketAuth.get(socket.id);
    if (!auth || !auth.username) return;
    const amt = Math.floor(Number(amount) || 0);
    if (amt <= 0 || amt > TICKET_MAX_AMOUNT) {
      socket.emit('toast', { message: `Tối đa nạp ${TICKET_MAX_AMOUNT.toLocaleString('en-US')} xu / ticket!`, type: 'lose' });
      return;
    }
    store.tickets.unshift({
      id: 'TK' + Date.now().toString().slice(-6),
      username: auth.username,
      amount: amt,
      status: 'pending',
      time: nowTimeStr(),
      ts: Date.now()
    });
    pushSystemChat(`🎫 ${auth.username} vừa tạo Ticket nạp ${amt.toLocaleString('en-US')} xu (Chờ Admin duyệt)!`);
    saveStore();
    socket.emit('toast', { message: `Đã gửi Ticket nạp ${amt.toLocaleString('en-US')} xu!`, type: 'win', sound: 'win' });
    broadcastState();
  });

  socket.on('withdraw:create', ({ bankName, accountNumber, amount }) => {
    const auth = socketAuth.get(socket.id);
    if (!auth || !auth.username) return;
    const user = store.users[auth.username];
    const bank = String(bankName || '').trim();
    const acc = String(accountNumber || '').trim();
    const amt = Math.floor(Number(amount) || 0);
    if (!bank || !/^\d{9,}$/.test(acc) || amt < WITHDRAW_MIN_AMOUNT || amt > WITHDRAW_MAX_AMOUNT) {
      socket.emit('toast', { message: 'Thông tin rút tiền chưa hợp lệ (STK >= 9 số, 20K)!', type: 'lose', sound: 'lose' });
      return;
    }
    if (!user || user.balance < amt) {
      socket.emit('toast', { message: 'Số dư không đủ để rút!', type: 'lose', sound: 'lose' });
      return;
    }
    user.balance -= amt;
    store.withdraws.unshift({
      id: 'RT' + Date.now().toString().slice(-6),
      username: auth.username,
      bankName: bank,
      accountNumber: acc,
      amount: amt,
      status: 'pending',
      time: nowTimeStr(),
      ts: Date.now()
    });
    pushSystemChat(`💸 ${auth.username} vừa gửi yêu cầu rút ${amt.toLocaleString('en-US')} xu (Chờ Admin duyệt)!`);
    saveStore();
    socket.emit('toast', { message: `Đã gửi yêu cầu rút ${amt.toLocaleString('en-US')} xu!`, type: 'win', sound: 'win' });
    broadcastState();
  });

  socket.on('giftcode:redeem', ({ code }) => {
    const auth = socketAuth.get(socket.id);
    if (!auth || !auth.username) return;
    const cleanCode = String(code || '').trim().toUpperCase();
    const item = store.giftcodes.find((g) => String(g.code).toUpperCase() === cleanCode);
    if (!item) {
      socket.emit('toast', { message: 'Mã code không tồn tại!', type: 'lose', sound: 'lose' });
      return;
    }
    if (!Array.isArray(item.redeemedBy)) item.redeemedBy = [];
    if (item.redeemedBy.includes(auth.username)) {
      socket.emit('toast', { message: 'Mã này bạn đã nhận 1 lần!', type: 'lose', sound: 'lose' });
      return;
    }
    item.redeemedBy.push(auth.username);
    item.uses = (Number(item.uses) || 0) + 1;
    store.users[auth.username].balance += Number(item.amount) || 0;
    saveStore();
    socket.emit('toast', { message: `Nhận +${Number(item.amount).toLocaleString('en-US')} xu từ mã ${item.code}!`, type: 'win', sound: 'win' });
    broadcastState();
  });

  socket.on('link:start', ({ taskId }) => {
    const auth = socketAuth.get(socket.id);
    if (!auth || !auth.username) return;
    const task = store.linkTasks.find((t) => t.id === taskId);
    if (!task) return;
    const exists = store.linkSubmissions.find((s) => s.taskId === taskId && s.username === auth.username && s.status === 'pending');
    if (!exists) {
      store.linkSubmissions.unshift({
        id: 'SUB' + Date.now().toString().slice(-6),
        taskId: task.id,
        username: auth.username,
        url: task.url,
        reward: task.reward,
        status: 'pending',
        time: nowTimeStr(),
        ts: Date.now()
      });
      saveStore();
    }
    socket.emit('toast', { message: 'Đã nhận nhiệm vụ! Chờ Admin duyệt.', type: 'win', sound: 'win' });
    broadcastState();
  });

  // ADMIN ACTIONS
  socket.on('admin:forceOutcome', ({ outcome }) => {
    const auth = socketAuth.get(socket.id);
    if (!auth || !isAdminUsername(auth.username)) return;
    if (round.state !== 'betting') {
      socket.emit('toast', { message: 'Chỉ ép kết quả được khi đang cược!', type: 'lose' });
      return;
    }
    if (outcome !== 'tai' && outcome !== 'xiu') return;
    round.plannedOutcome = outcome;
    round.plannedDice = generateDiceForOutcome(outcome);
    socket.emit('toast', { message: `Đã ép phiên #${round.sessionId} ra ${outcome.toUpperCase()}!`, type: 'info' });
    broadcastState();
  });

  socket.on('admin:toggleAiServer', () => {
    const auth = socketAuth.get(socket.id);
    if (!auth || !isAdminUsername(auth.username)) return;
    store.aiServerEnabled = !store.aiServerEnabled;
    pushSystemChat(store.aiServerEnabled
      ? `🤖 Admin ${ADMIN_USERNAME} đã BẬT AI Đoán toàn server!`
      : `🚫 Admin ${ADMIN_USERNAME} đã TẮT AI Đoán toàn server!`);
    saveStore();
    broadcastState();
  });

  socket.on('admin:topup', ({ username, amount, announce }) => {
    const auth = socketAuth.get(socket.id);
    if (!auth || !isAdminUsername(auth.username)) return;
    const u = store.users[username];
    const amt = Math.floor(Number(amount) || 0);
    if (!u || amt <= 0) return;
    u.balance += amt;
    if (announce) pushSystemChat(`💎 Admin ${ADMIN_USERNAME} đã nạp +${amt.toLocaleString('en-US')} xu cho ${username}!`);
    saveStore();
    socket.emit('toast', { message: `Đã nạp +${amt.toLocaleString('en-US')} xu cho ${username}!`, type: 'win', sound: 'win' });
    broadcastState();
  });

  socket.on('admin:deduct', ({ username, amount, announce }) => {
    const auth = socketAuth.get(socket.id);
    if (!auth || !isAdminUsername(auth.username)) return;
    const u = store.users[username];
    const amt = Math.floor(Number(amount) || 0);
    if (!u || amt <= 0 || amt > u.balance) return;
    u.balance -= amt;
    if (announce) pushSystemChat(`⚠️ Admin ${ADMIN_USERNAME} đã trừ -${amt.toLocaleString('en-US')} xu của ${username}!`);
    saveStore();
    socket.emit('toast', { message: `Đã trừ -${amt.toLocaleString('en-US')} xu của ${username}!`, type: 'info', sound: 'lose' });
    broadcastState();
  });

  socket.on('admin:ticketAction', ({ id, action }) => {
    const auth = socketAuth.get(socket.id);
    if (!auth || !isAdminUsername(auth.username)) return;
    const t = store.tickets.find((x) => x.id === id);
    if (!t || t.status !== 'pending') return;
    if (action === 'approve') {
      t.status = 'approved';
      if (store.users[t.username]) store.users[t.username].balance += t.amount;
      pushSystemChat(`✅ Admin đã duyệt Ticket nạp +${t.amount.toLocaleString('en-US')} xu cho ${t.username}!`);
    } else {
      t.status = 'rejected';
    }
    saveStore();
    broadcastState();
  });

  socket.on('admin:withdrawAction', ({ id, action }) => {
    const auth = socketAuth.get(socket.id);
    if (!auth || !isAdminUsername(auth.username)) return;
    const w = store.withdraws.find((x) => x.id === id);
    if (!w || w.status !== 'pending') return;
    if (action === 'approve') {
      w.status = 'approved';
      pushSystemChat(`✅ Admin đã duyệt rút ${w.amount.toLocaleString('en-US')} xu cho ${w.username}!`);
    } else {
      w.status = 'rejected';
      if (store.users[w.username]) store.users[w.username].balance += w.amount;
    }
    saveStore();
    broadcastState();
  });

  socket.on('admin:createGiftcode', ({ code, amount }) => {
    const auth = socketAuth.get(socket.id);
    if (!auth || !isAdminUsername(auth.username)) return;
    const cleanCode = String(code || '').trim().toUpperCase();
    const amt = Math.floor(Number(amount) || 0);
    if (!cleanCode || amt <= 0) return;
    if (store.giftcodes.some((g) => String(g.code).toUpperCase() === cleanCode)) {
      socket.emit('toast', { message: `Mã "${cleanCode}" đã tồn tại!`, type: 'lose' });
      return;
    }
    store.giftcodes.unshift({
      id: 'GC' + Date.now().toString().slice(-6),
      code: cleanCode,
      amount: amt,
      uses: 0,
      redeemedBy: [],
      time: nowTimeStr(),
      ts: Date.now()
    });
    saveStore();
    socket.emit('toast', { message: `Đã tạo mã ${cleanCode} (+${amt.toLocaleString('en-US')} xu)!`, type: 'win', sound: 'win' });
    broadcastState();
  });

  socket.on('admin:deleteGiftcode', ({ id }) => {
    const auth = socketAuth.get(socket.id);
    if (!auth || !isAdminUsername(auth.username)) return;
    store.giftcodes = store.giftcodes.filter((g) => g.id !== id);
    saveStore();
    broadcastState();
  });

  socket.on('admin:createLinkTask', ({ url, reward }) => {
    const auth = socketAuth.get(socket.id);
    if (!auth || !isAdminUsername(auth.username)) return;
    const cleanUrl = String(url || '').trim();
    const amt = Math.floor(Number(reward) || 0);
    if (!cleanUrl || amt <= 0) return;
    store.linkTasks.unshift({
      id: 'LK' + Date.now().toString().slice(-6),
      url: cleanUrl,
      reward: amt,
      time: nowTimeStr(),
      ts: Date.now()
    });
    saveStore();
    socket.emit('toast', { message: `Đã tạo link nhiệm vụ (+${amt.toLocaleString('en-US')} xu)!`, type: 'win', sound: 'win' });
    broadcastState();
  });

  socket.on('admin:deleteLinkTask', ({ taskId }) => {
    const auth = socketAuth.get(socket.id);
    if (!auth || !isAdminUsername(auth.username)) return;
    store.linkTasks = store.linkTasks.filter((t) => t.id !== taskId);
    saveStore();
    broadcastState();
  });

  socket.on('admin:linkAction', ({ subId, action }) => {
    const auth = socketAuth.get(socket.id);
    if (!auth || !isAdminUsername(auth.username)) return;
    const sub = store.linkSubmissions.find((s) => s.id === subId);
    if (!sub || sub.status !== 'pending') return;
    if (action === 'approve') {
      sub.status = 'approved';
      if (store.users[sub.username]) store.users[sub.username].balance += Number(sub.reward) || 0;
      pushSystemChat(`🔗 Admin đã duyệt nhiệm vụ Vượt link +${Number(sub.reward).toLocaleString('en-US')} xu cho ${sub.username}!`);
    } else {
      sub.status = 'rejected';
    }
    saveStore();
    broadcastState();
  });

  socket.on('disconnect', () => {
    socketAuth.delete(socket.id);
    broadcastState();
  });
});

planRoundResult();
server.listen(PORT, () => {
  console.log(`Tai Xiu Online Server running on http://localhost:${PORT}`);
});
