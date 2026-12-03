
"use strict";

/* =========================================
   THAI CHECKERS ARENA - ADVANCED AI
========================================= */

const boardElement = document.getElementById("board");
const messageElement = document.getElementById("gameMessage");
const turnElement = document.getElementById("turnIndicator");
const playerCountElement = document.getElementById("playerPieces");
const aiCountElement = document.getElementById("aiPieces");
const captureElement = document.getElementById("captureCount");
const newGameButton = document.getElementById("newGameBtn");
const difficultySelect = document.getElementById("difficulty");

const SIZE = 8;
const HUMAN = 1;
const AI = -1;

const INF = 1e9;
const MATE = 1e7;
const AI_STEP_DELAY = 650;

const DIRS = [
    [-1, -1], [-1, 1],
    [1, -1], [1, 1]
];

let board = [];
let turn = HUMAN;
let selected = null;
let legalMoves = [];

let gameOver = false;
let thinking = false;
let captures = 0;

let aiAnimationId = 0;
let gameId = 0;

let searchNodes = 0;
let searchDeadline = 0;
let searchTimedOut = false;

let transpositionTable = new Map();
let killerMoves = new Map();
let historyTable = new Map();

let audioContext = null;

/* =========================================
   SOUND
========================================= */

function initAudio() {
    if (!audioContext) {
        const AudioClass =
            window.AudioContext || window.webkitAudioContext;

        if (AudioClass) {
            audioContext = new AudioClass();
        }
    }

    if (audioContext && audioContext.state === "suspended") {
        audioContext.resume();
    }
}

function playTone(frequency, endFrequency, duration, type, volume) {
    initAudio();

    if (!audioContext) return;

    const oscillator = audioContext.createOscillator();
    const gain = audioContext.createGain();
    const now = audioContext.currentTime;

    oscillator.type = type;
    oscillator.frequency.setValueAtTime(frequency, now);
    oscillator.frequency.exponentialRampToValueAtTime(
        Math.max(1, endFrequency),
        now + duration
    );

    gain.gain.setValueAtTime(volume, now);
    gain.gain.exponentialRampToValueAtTime(
        0.001,
        now + duration
    );

    oscillator.connect(gain);
    gain.connect(audioContext.destination);

    oscillator.start(now);
    oscillator.stop(now + duration);
}

function playSound(type) {
    if (type === "move") {
        playTone(420, 260, 0.09, "sine", 0.15);
    } else if (type === "capture") {
        playTone(300, 90, 0.17, "triangle", 0.22);
    }
}

/* =========================================
   BASIC FUNCTIONS
========================================= */

function inside(r, c) {
    return r >= 0 && r < SIZE && c >= 0 && c < SIZE;
}

function side(piece) {
    return Math.sign(piece);
}

function king(piece) {
    return Math.abs(piece) === 2;
}

function directions(piece) {
    if (king(piece)) return DIRS;

    return piece === HUMAN
        ? [[-1, -1], [-1, 1]]
        : [[1, -1], [1, 1]];
}

function copyBoard(state) {
    return state.map(row => [...row]);
}

function countPieces(state) {
    let human = 0;
    let computer = 0;

    for (const row of state) {
        for (const piece of row) {
            if (side(piece) === HUMAN) human++;
            if (side(piece) === AI) computer++;
        }
    }

    return { human, computer };
}

function moveHasCapture(move) {
    return Boolean(
        move.captured ||
        (move.moves && move.moves.length)
    );
}

function moveCaptureCount(move) {
    if (move.moves) return move.moves.length;
    return move.captured ? 1 : 0;
}

function moveKey(move) {
    const from = move.from.join(",");
    const to = move.to.join(",");

    return from + ">" + to;
}

/* =========================================
   BOARD
========================================= */

function createBoard() {
    // ยกเลิกการเดินของ AI รอบเก่า
    aiAnimationId++;
    gameId++;

    board = Array.from(
        { length: SIZE },
        () => Array(SIZE).fill(0)
    );

    for (let r = 0; r < 2; r++) {
        for (let c = 0; c < SIZE; c++) {
            if ((r + c) % 2 === 1) {
                board[r][c] = AI;
            }
        }
    }

    for (let r = 6; r < 8; r++) {
        for (let c = 0; c < SIZE; c++) {
            if ((r + c) % 2 === 1) {
                board[r][c] = HUMAN;
            }
        }
    }

    turn = HUMAN;
    selected = null;
    legalMoves = [];

    gameOver = false;
    thinking = false;
    captures = 0;

    transpositionTable.clear();
    killerMoves.clear();
    historyTable.clear();

    updateMessage("เลือกหมากของคุณเพื่อเริ่มเล่น");
    render();
}

/* =========================================
   MOVE GENERATION
========================================= */

function getManCaptures(state, r, c) {
    const piece = state[r][c];
    const moves = [];

    for (const [dr, dc] of directions(piece)) {
        const mr = r + dr;
        const mc = c + dc;

        const tr = r + dr * 2;
        const tc = c + dc * 2;

        if (!inside(tr, tc) || !inside(mr, mc)) {
            continue;
        }

        if (
            side(state[mr][mc]) === -side(piece) &&
            state[tr][tc] === 0
        ) {
            moves.push({
                from: [r, c],
                to: [tr, tc],
                captured: [mr, mc]
            });
        }
    }

    return moves;
}

function getKingCaptures(state, r, c) {
    const piece = state[r][c];
    const moves = [];

    for (const [dr, dc] of DIRS) {
        let nr = r + dr;
        let nc = c + dc;
        let enemy = null;

        while (inside(nr, nc)) {
            const target = state[nr][nc];

            if (target !== 0) {
                if (side(target) === side(piece)) {
                    break;
                }

                if (enemy) {
                    break;
                }

                enemy = [nr, nc];
            } else if (enemy) {
                moves.push({
                    from: [r, c],
                    to: [nr, nc],
                    captured: enemy
                });
            }

            nr += dr;
            nc += dc;
        }
    }

    return moves;
}

function getCaptures(state, r, c) {
    const piece = state[r][c];

    if (!piece) return [];

    return king(piece)
        ? getKingCaptures(state, r, c)
        : getManCaptures(state, r, c);
}

function getSimpleMoves(state, r, c) {
    const piece = state[r][c];

    if (!piece) return [];

    const moves = [];

    if (king(piece)) {
        for (const [dr, dc] of DIRS) {
            let nr = r + dr;
            let nc = c + dc;

            while (
                inside(nr, nc) &&
                state[nr][nc] === 0
            ) {
                moves.push({
                    from: [r, c],
                    to: [nr, nc],
                    captured: null
                });

                nr += dr;
                nc += dc;
            }
        }
    } else {
        for (const [dr, dc] of directions(piece)) {
            const nr = r + dr;
            const nc = c + dc;

            if (
                inside(nr, nc) &&
                state[nr][nc] === 0
            ) {
                moves.push({
                    from: [r, c],
                    to: [nr, nc],
                    captured: null
                });
            }
        }
    }

    return moves;
}

/* =========================================
   APPLY MOVE
========================================= */

function applySingleMove(state, move) {
    const next = copyBoard(state);

    const [fr, fc] = move.from;
    const [tr, tc] = move.to;

    let piece = next[fr][fc];

    next[fr][fc] = 0;

    if (move.captured) {
        const [cr, cc] = move.captured;
        next[cr][cc] = 0;
    }

    // เลื่อนเป็นฮอสเมื่อถึงแถวสุดท้าย
    if (piece === HUMAN && tr === 0) {
        piece = 2;
    }

    if (piece === AI && tr === 7) {
        piece = -2;
    }

    next[tr][tc] = piece;

    return next;
}

function generateCaptureSequences(
    state,
    r,
    c,
    path = [],
    used = []
) {
    const available = getCaptures(state, r, c).filter(move => {
        return !used.some(p =>
            p[0] === move.captured[0] &&
            p[1] === move.captured[1]
        );
    });

    if (!available.length) {
        return path.length
            ? [{
                moves: path,
                from: path[0].from,
                to: path[path.length - 1].to,
                captured: path.map(m => m.captured)
            }]
            : [];
    }

    const sequences = [];

    for (const move of available) {
        const next = applySingleMove(state, move);
        const [nr, nc] = move.to;

        sequences.push(
            ...generateCaptureSequences(
                next,
                nr,
                nc,
                [...path, move],
                [...used, move.captured]
            )
        );
    }

    return sequences;
}

function getAllMoves(state, player) {
    const capturesFound = [];
    const normalMoves = [];

    for (let r = 0; r < SIZE; r++) {
        for (let c = 0; c < SIZE; c++) {
            if (side(state[r][c]) !== player) {
                continue;
            }

            capturesFound.push(
                ...generateCaptureSequences(state, r, c)
            );

            normalMoves.push(
                ...getSimpleMoves(state, r, c)
            );
        }
    }

    // ถ้ามีจังหวะกิน ต้องกินก่อน
    return capturesFound.length
        ? capturesFound
        : normalMoves;
}

function applyTurn(state, move) {
    let next = copyBoard(state);

    if (move.moves) {
        for (const single of move.moves) {
            next = applySingleMove(next, single);
        }

        return next;
    }

    return applySingleMove(next, move);
}

/* =========================================
   POSITION EVALUATION
========================================= */

function evaluate(state) {
    let score = 0;

    let aiMen = 0;
    let humanMen = 0;
    let aiKings = 0;
    let humanKings = 0;

    for (let r = 0; r < SIZE; r++) {
        for (let c = 0; c < SIZE; c++) {
            const piece = state[r][c];

            if (!piece) continue;

            const isAI = side(piece) === AI;
            const isKing = king(piece);

            let value = 0;

            if (isKing) {
                value = 390;

                if (isAI) aiKings++;
                else humanKings++;

                // ฮอสที่อยู่กลางกระดานมีพื้นที่เดินมากกว่า
                const centerDistance =
                    Math.abs(3.5 - r) +
                    Math.abs(3.5 - c);

                value += Math.round(
                    (7 - centerDistance) * 5
                );

            } else {
                value = 175;

                if (isAI) {
                    aiMen++;
                    value += r * 11;

                    // หมากที่ใกล้เลื่อนเป็นฮอส
                    if (r >= 5) value += 15;
                    if (r === 6) value += 15;

                } else {
                    humanMen++;
                    value += (7 - r) * 11;

                    if (r <= 2) value += 15;
                    if (r === 1) value += 15;
                }

                // หมากที่ควบคุมพื้นที่กลางกระดาน
                if (
                    r >= 2 && r <= 5 &&
                    c >= 2 && c <= 5
                ) {
                    value += 12;
                }
            }

            // แนวริมกระดานมีโอกาสถูกโจมตีจากบางทิศน้อยลง
            if (c === 0 || c === 7) {
                value += 5;
            }

            score += isAI ? value : -value;
        }
    }

    // โบนัสเมื่อมีจำนวนฮอสมากกว่า
    score += (aiKings - humanKings) * 25;

    // ช่วงท้ายเกมให้ความสำคัญกับฮอสมากขึ้น
    const totalPieces =
        aiMen + humanMen + aiKings + humanKings;

    if (totalPieces <= 8) {
        score += (aiKings - humanKings) * 45;
    }

    return score;
}

/* =========================================
   MOVE ORDERING
========================================= */

function moveScore(state, move, ply, ttMoveKey) {
    let score = 0;

    const key = moveKey(move);

    if (key === ttMoveKey) {
        score += 10000000;
    }

    const captured = moveCaptureCount(move);

    if (captured) {
        score += 1000000 + captured * 10000;

        // กินฮอสมีค่ามากกว่ากินหมากธรรมดา
        const capturedPieces = move.moves
            ? move.moves.map(m => {
                const [r, c] = m.captured;
                return state[r][c];
            })
            : [state[move.captured[0]][move.captured[1]]];

        for (const piece of capturedPieces) {
            if (king(piece)) score += 5000;
        }
    }

    const [tr, tc] = move.to;
    const [fr, fc] = move.from;

    const piece = state[fr][fc];

    if (!king(piece)) {
        if (piece === AI && tr === 7) {
            score += 80000;
        }

        if (piece === HUMAN && tr === 0) {
            score += 80000;
        }
    }

    const killerList = killerMoves.get(ply) || [];

    if (killerList.includes(key)) {
        score += 50000;
    }

    score += historyTable.get(key) || 0;

    // ชอบการเดินที่เข้าควบคุมพื้นที่กลาง
    const center =
        7 - Math.abs(3.5 - tr) -
        Math.abs(3.5 - tc);

    score += center * 10;

    return score;
}

function orderMoves(state, moves, ply, ttMoveKey) {
    return moves
        .map(move => ({
            move,
            score: moveScore(
                state,
                move,
                ply,
                ttMoveKey
            )
        }))
        .sort((a, b) => b.score - a.score)
        .map(item => item.move);
}

/* =========================================
   SEARCH HELPERS
========================================= */

function boardKey(state, player) {
    return player + "|" + state.flat().join(",");
}

function checkSearchTime() {
    searchNodes++;

    if (
        (searchNodes & 127) === 0 &&
        performance.now() >= searchDeadline
    ) {
        searchTimedOut = true;
    }

    return searchTimedOut;
}

function rememberKiller(move, ply) {
    const key = moveKey(move);
    const list = killerMoves.get(ply) || [];

    if (!list.includes(key)) {
        list.unshift(key);
    }

    killerMoves.set(ply, list.slice(0, 2));
}

function rememberHistory(move, depth) {
    const key = moveKey(move);

    const oldValue = historyTable.get(key) || 0;

    historyTable.set(
        key,
        Math.min(100000, oldValue + depth * depth)
    );
}

function storeTT(key, depth, score, flag, bestMove) {
    if (transpositionTable.size > 180000) {
        transpositionTable.clear();
    }

    transpositionTable.set(key, {
        depth,
        score,
        flag,
        bestMove: bestMove ? moveKey(bestMove) : null
    });
}

/* =========================================
   QUIESCENCE SEARCH
========================================= */

// เมื่อค้นหาถึงความลึกที่กำหนด
// ยังตรวจการกินต่อเนื่องก่อนประเมินกระดาน
function quiescence(state, alpha, beta, player, ply, qDepth) {
    if (checkSearchTime()) return 0;

    const standPat =
        player === AI
            ? evaluate(state)
            : -evaluate(state);

    if (standPat >= beta) {
        return beta;
    }

    if (standPat > alpha) {
        alpha = standPat;
    }

    if (qDepth <= 0) {
        return standPat;
    }

    const moves = getAllMoves(state, player);

    // ไม่มีจังหวะกินแล้ว
    if (!moves.length || !moveHasCapture(moves[0])) {
        return standPat;
    }

    const ordered = orderMoves(
        state,
        moves,
        ply,
        null
    );

    for (const move of ordered) {
        const next = applyTurn(state, move);

        const score = -quiescence(
            next,
            -beta,
            -alpha,
            -player,
            ply + 1,
            qDepth - 1
        );

        if (searchTimedOut) return 0;

        if (score >= beta) {
            return beta;
        }

        if (score > alpha) {
            alpha = score;
        }
    }

    return alpha;
}

/* =========================================
   NEGAMAX + ALPHA BETA
========================================= */

function negamax(
    state,
    depth,
    alpha,
    beta,
    player,
    ply
) {
    if (checkSearchTime()) return 0;

    const key = boardKey(state, player);

    const originalAlpha = alpha;
    const originalBeta = beta;

    const cached = transpositionTable.get(key);

    let ttMoveKey = null;

    if (cached) {
        ttMoveKey = cached.bestMove;

        if (cached.depth >= depth) {
            if (cached.flag === "EXACT") {
                return cached.score;
            }

            if (cached.flag === "LOWER") {
                alpha = Math.max(alpha, cached.score);
            }

            if (cached.flag === "UPPER") {
                beta = Math.min(beta, cached.score);
            }

            if (alpha >= beta) {
                return cached.score;
            }
        }
    }

    const moves = getAllMoves(state, player);

    if (!moves.length) {
        return -MATE + ply;
    }

    if (depth <= 0) {
        return quiescence(
            state,
            alpha,
            beta,
            player,
            ply,
            8
        );
    }

    const ordered = orderMoves(
        state,
        moves,
        ply,
        ttMoveKey
    );

    let bestScore = -INF;
    let bestMove = null;

    for (const move of ordered) {
        const next = applyTurn(state, move);

        const score = -negamax(
            next,
            depth - 1,
            -beta,
            -alpha,
            -player,
            ply + 1
        );

        if (searchTimedOut) return 0;

        if (score > bestScore) {
            bestScore = score;
            bestMove = move;
        }

        if (score > alpha) {
            alpha = score;
        }

        if (alpha >= beta) {
            if (!moveHasCapture(move)) {
                rememberKiller(move, ply);
                rememberHistory(move, depth);
            }

            break;
        }
    }

    let flag = "EXACT";

    if (bestScore <= originalAlpha) {
        flag = "UPPER";
    } else if (bestScore >= originalBeta) {
        flag = "LOWER";
    }

    storeTT(
        key,
        depth,
        bestScore,
        flag,
        bestMove
    );

    return bestScore;
}

/* =========================================
   ROOT SEARCH
========================================= */

function findBestMove(state, maxDepth, timeLimit) {
    const rootMoves = getAllMoves(state, AI);

    if (!rootMoves.length) {
        return null;
    }

    let bestMove = rootMoves[0];
    let bestScore = -INF;
    let completedDepth = 0;

    searchNodes = 0;
    searchDeadline = performance.now() + timeLimit;
    searchTimedOut = false;

    killerMoves.clear();
    historyTable.clear();

    for (let depth = 1; depth <= maxDepth; depth++) {
        let currentBest = bestMove;
        let currentScore = -INF;
        let completed = true;

        const ordered = orderMoves(
            state,
            rootMoves,
            0,
            null
        );

        for (const move of ordered) {
            const next = applyTurn(state, move);

            const score = -negamax(
                next,
                depth - 1,
                -INF,
                INF,
                HUMAN,
                1
            );

            if (searchTimedOut) {
                completed = false;
                break;
            }

            if (score > currentScore) {
                currentScore = score;
                currentBest = move;
            }
        }

        // ใช้ผลเฉพาะระดับความลึกที่ค้นหาเสร็จสมบูรณ์
        if (!completed) {
            break;
        }

        bestMove = currentBest;
        bestScore = currentScore;
        completedDepth = depth;

        // เจอทางชนะที่ชัดเจนแล้ว
        if (bestScore >= MATE - 100) {
            break;
        }
    }

    console.log("AI Search:", {
        nodes: searchNodes,
        depth: completedDepth,
        score: bestScore
    });

    return {
        move: bestMove,
        score: bestScore,
        depth: completedDepth
    };
}

/* =========================================
   DISPLAY
========================================= */

function updateMessage(message) {
    messageElement.textContent = message;

    if (gameOver) {
        turnElement.textContent = "จบเกม";
    } else if (thinking) {
        turnElement.textContent = "AI กำลังคิด";
    } else {
        turnElement.textContent =
            turn === HUMAN ? "ตาคุณ" : "ตา AI";
    }
}

function render() {
    boardElement.innerHTML = "";

    for (let r = 0; r < SIZE; r++) {
        for (let c = 0; c < SIZE; c++) {
            const cell = document.createElement("div");

            cell.className =
                "board-cell " +
                ((r + c) % 2 === 0 ? "light" : "dark");

            if (
                selected &&
                selected[0] === r &&
                selected[1] === c
            ) {
                cell.classList.add("selected");
            }

            if (legalMoves.some(move => {
                const destination =
                    move.moves ? move.moves[0].to : move.to;

                return (
                    destination[0] === r &&
                    destination[1] === c
                );
            })) {
                cell.classList.add("possible");
            }

            const piece = board[r][c];

            if (piece !== 0) {
                const element =
                    document.createElement("div");

                element.className =
                    "piece " +
                    (side(piece) === HUMAN ? "player" : "ai");

                if (king(piece)) {
                    element.classList.add("king");
                }

                cell.appendChild(element);
            }

            cell.addEventListener("click", () => {
                clickCell(r, c);
            });

            boardElement.appendChild(cell);
        }
    }

    const counts = countPieces(board);

    playerCountElement.textContent = counts.human;
    aiCountElement.textContent = counts.computer;
    captureElement.textContent = captures;
}

/* =========================================
   HUMAN TURN
========================================= */

function clickCell(r, c) {
    if (gameOver || thinking || turn !== HUMAN) {
        return;
    }

    initAudio();

    const move = legalMoves.find(m => {
        const destination =
            m.moves ? m.moves[0].to : m.to;

        return (
            selected &&
            destination[0] === r &&
            destination[1] === c
        );
    });

    if (selected && move) {
        playHumanMove(move);
        return;
    }

    if (side(board[r][c]) === HUMAN) {
        selected = [r, c];

        const allMoves = getAllMoves(board, HUMAN);

        legalMoves = allMoves.filter(m =>
            m.from[0] === r &&
            m.from[1] === c
        );

        updateMessage(
            legalMoves.length
                ? "เลือกช่องที่ต้องการเดิน"
                : "หมากตัวนี้เดินไม่ได้"
        );

        render();
        return;
    }

    selected = null;
    legalMoves = [];

    updateMessage("เลือกหมากของคุณ");
    render();
}

function playHumanMove(move) {
    board = applyTurn(board, move);

    if (move.moves) {
        for (let i = 0; i < move.moves.length; i++) {
            playSound("capture");
        }

        captures += move.moves.length;

    } else if (move.captured) {
        playSound("capture");
        captures++;

    } else {
        playSound("move");
    }

    selected = null;
    legalMoves = [];

    endTurn(HUMAN);
}

/* =========================================
   TURN CONTROL
========================================= */

function endTurn(player) {
    if (gameOver) return;

    const nextPlayer = -player;
    const nextMoves = getAllMoves(board, nextPlayer);

    if (!nextMoves.length) {
        gameOver = true;
        thinking = false;

        updateMessage(
            player === HUMAN
                ? "คุณชนะแล้ว! 🎉"
                : "AI ชนะในเกมนี้"
        );

        render();
        return;
    }

    turn = nextPlayer;
    selected = null;
    legalMoves = [];

    if (turn === AI) {
        thinking = true;

        updateMessage("AI กำลังวิเคราะห์...");
        render();

        const currentGame = gameId;

        setTimeout(() => {
            if (currentGame !== gameId || gameOver) {
                return;
            }

            makeAIMove();
        }, 100);

    } else {
        thinking = false;

        updateMessage("ตาของคุณแล้ว");
        render();
    }
}

/* =========================================
   AI ANIMATION
========================================= */

function wait(ms) {
    return new Promise(resolve => setTimeout(resolve, ms));
}

async function animateAIMove(move, animationId, currentGame) {
    const steps = move.moves || [move];

    for (let i = 0; i < steps.length; i++) {
        if (
            animationId !== aiAnimationId ||
            currentGame !== gameId ||
            gameOver
        ) {
            return;
        }

        const singleMove = steps[i];

        board = applySingleMove(board, singleMove);

        if (singleMove.captured) {
            captures++;
            playSound("capture");
        } else {
            playSound("move");
        }

        selected = null;
        legalMoves = [];

        updateMessage(
            singleMove.captured
                ? `AI กำลังกินหมาก (${i + 1}/${steps.length})`
                : "AI กำลังเดินหมาก..."
        );

        render();

        if (i < steps.length - 1) {
            await wait(AI_STEP_DELAY);
        }
    }

    if (
        animationId !== aiAnimationId ||
        currentGame !== gameId ||
        gameOver
    ) {
        return;
    }

    thinking = false;
    endTurn(AI);
}

/* =========================================
   AI TURN
========================================= */

async function makeAIMove() {
    if (gameOver || turn !== AI || !thinking) {
        return;
    }

    const animationId = aiAnimationId;
    const currentGame = gameId;

    try {
        const settings = {
            easy: {
                depth: 3,
                time: 500
            },

            medium: {
                depth: 6,
                time: 1400
            },

            hard: {
                depth: 10,
                time: 3000
            },

            expert: {
                depth: 16,
                time: 5000
            }
        };

        const config =
            settings[difficultySelect.value] ||
            settings.expert;

        const result = findBestMove(
            board,
            config.depth,
            config.time
        );

        if (
            animationId !== aiAnimationId ||
            currentGame !== gameId ||
            gameOver
        ) {
            return;
        }

        if (!result || !result.move) {
            // จบเกมตามกติกาเท่านั้น ไม่เริ่มเกมใหม่
            gameOver = true;
            thinking = false;

            updateMessage("คุณชนะแล้ว! 🎉");
            render();
            return;
        }

        console.log("AI selected:", {
            depth: result.depth,
            score: result.score,
            nodes: searchNodes
        });

        await animateAIMove(
            result.move,
            animationId,
            currentGame
        );

    } catch (error) {
        console.error("AI error:", error);

        if (
            animationId !== aiAnimationId ||
            currentGame !== gameId
        ) {
            return;
        }

        thinking = false;
        updateMessage("AI เกิดข้อผิดพลาด กรุณาลองอีกครั้ง");
        render();
    }
}

/* =========================================
   NEW GAME
========================================= */

newGameButton.addEventListener("click", () => {
    initAudio();
    createBoard();
});

// เริ่มเกมเพียงครั้งเดียวเมื่อเปิดหน้าเว็บ
createBoard();
