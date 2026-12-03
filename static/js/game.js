
"use strict";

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

let searchNodes = 0;
let searchDeadline = 0;
let searchTimedOut = false;
let transpositionTable = new Map();

let audioContext = null;

/* =================================
   SOUND SYSTEM
================================= */

function initAudio() {
    if (!audioContext) {
        const AudioContextClass =
            window.AudioContext || window.webkitAudioContext;

        if (AudioContextClass) {
            audioContext = new AudioContextClass();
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

/* =================================
   BASIC FUNCTIONS
================================= */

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

/* =================================
   BOARD
================================= */

function createBoard() {
    aiAnimationId++;

    board = Array.from(
        { length: SIZE },
        () => Array(SIZE).fill(0)
    );

    for (let r = 0; r < 2; r++) {
        for (let c = 0; c < SIZE; c++) {
            if ((r + c) % 2 === 1) board[r][c] = AI;
        }
    }

    for (let r = 6; r < 8; r++) {
        for (let c = 0; c < SIZE; c++) {
            if ((r + c) % 2 === 1) board[r][c] = HUMAN;
        }
    }

    turn = HUMAN;
    selected = null;
    legalMoves = [];
    gameOver = false;
    thinking = false;
    captures = 0;

    transpositionTable.clear();

    updateMessage("เลือกหมากของคุณเพื่อเริ่มเล่น");
    render();
}

/* =================================
   MOVE GENERATION
================================= */

function getManCaptures(state, r, c) {
    const piece = state[r][c];
    const moves = [];

    for (const [dr, dc] of directions(piece)) {
        const mr = r + dr;
        const mc = c + dc;
        const tr = r + dr * 2;
        const tc = c + dc * 2;

        if (!inside(tr, tc)) continue;

        if (
            inside(mr, mc) &&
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
                if (side(target) === side(piece)) break;
                if (enemy) break;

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

            while (inside(nr, nc) && state[nr][nc] === 0) {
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

            if (inside(nr, nc) && state[nr][nc] === 0) {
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

/* =================================
   APPLY MOVE
================================= */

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

    if (piece === HUMAN && tr === 0) piece = 2;
    if (piece === AI && tr === 7) piece = -2;

    next[tr][tc] = piece;

    return next;
}

function generateCaptureSequences(state, r, c, path = [], used = []) {
    const available = getCaptures(state, r, c).filter(move => {
        return !used.some(
            p => p[0] === move.captured[0] &&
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
            if (side(state[r][c]) !== player) continue;

            capturesFound.push(
                ...generateCaptureSequences(state, r, c)
            );

            normalMoves.push(...getSimpleMoves(state, r, c));
        }
    }

    return capturesFound.length ? capturesFound : normalMoves;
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

/* =================================
   AI EVALUATION
================================= */

function evaluate(state) {
    let score = 0;
    const counts = countPieces(state);

    score += (counts.computer - counts.human) * 125;

    for (let r = 0; r < SIZE; r++) {
        for (let c = 0; c < SIZE; c++) {
            const piece = state[r][c];
            if (!piece) continue;

            const isAI = side(piece) === AI;
            const isKing = king(piece);

            let value = isKing ? 390 : 170;

            if (!isKing) {
                value += (isAI ? r : 7 - r) * 12;
            }

            if (r >= 2 && r <= 5 && c >= 2 && c <= 5) {
                value += 14;
            }

            if (c === 0 || c === 7) value += 8;

            score += isAI ? value : -value;
        }
    }

    return score;
}

function moveScore(state, move) {
    let score = 0;

    if (move.moves) score += move.moves.length * 1000;
    else if (move.captured) score += 1000;

    const [r] = move.to;
    const piece = state[move.from[0]][move.from[1]];

    if (!king(piece) && piece === AI && r === 7) score += 700;
    if (!king(piece) && piece === HUMAN && r === 0) score += 700;

    return score;
}

function orderMoves(state, moves) {
    return moves
        .map(move => ({
            move,
            score: moveScore(state, move)
        }))
        .sort((a, b) => b.score - a.score)
        .map(item => item.move);
}

function boardKey(state, player) {
    return player + "|" + state.flat().join(",");
}

/* =================================
   SEARCH ENGINE
================================= */

function negamax(state, depth, alpha, beta, player, ply) {
    searchNodes++;

    if ((searchNodes & 255) === 0 && Date.now() >= searchDeadline) {
        searchTimedOut = true;
        return 0;
    }

    const key = boardKey(state, player);
    const originalAlpha = alpha;
    const cached = transpositionTable.get(key);

    if (cached && cached.depth >= depth) {
        if (cached.flag === "EXACT") return cached.score;
        if (cached.flag === "LOWER") alpha = Math.max(alpha, cached.score);
        if (cached.flag === "UPPER") beta = Math.min(beta, cached.score);

        if (alpha >= beta) return cached.score;
    }

    const moves = getAllMoves(state, player);

    if (!moves.length) return -MATE + ply;

    if (depth <= 0) {
        return player === AI
            ? evaluate(state)
            : -evaluate(state);
    }

    let best = -INF;

    for (const move of orderMoves(state, moves)) {
        const score = -negamax(
            applyTurn(state, move),
            depth - 1,
            -beta,
            -alpha,
            -player,
            ply + 1
        );

        if (searchTimedOut) return 0;

        best = Math.max(best, score);
        alpha = Math.max(alpha, score);

        if (alpha >= beta) break;
    }

    let flag = "EXACT";

    if (best <= originalAlpha) flag = "UPPER";
    else if (best >= beta) flag = "LOWER";

    if (transpositionTable.size > 150000) {
        transpositionTable.clear();
    }

    transpositionTable.set(key, {
        depth,
        score: best,
        flag
    });

    return best;
}

function findBestMove(state, maxDepth, timeLimit) {
    const moves = orderMoves(state, getAllMoves(state, AI));

    if (!moves.length) return null;

    let bestMove = moves[0];
    let bestScore = -INF;

    searchNodes = 0;
    searchDeadline = Date.now() + timeLimit;
    searchTimedOut = false;

    for (let depth = 1; depth <= maxDepth; depth++) {
        let currentBest = bestMove;
        let currentScore = -INF;
        let completed = true;

        for (const move of moves) {
            const score = -negamax(
                applyTurn(state, move),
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

        if (!completed) break;

        bestMove = currentBest;
        bestScore = currentScore;
    }

    console.log("AI nodes:", searchNodes, "score:", bestScore);

    return { move: bestMove, score: bestScore };
}

/* =================================
   GAME DISPLAY
================================= */

function updateMessage(message) {
    messageElement.textContent = message;

    if (gameOver) {
        turnElement.textContent = "จบเกม";
    } else if (thinking) {
        turnElement.textContent = "AI กำลังคิด";
    } else {
        turnElement.textContent = turn === HUMAN ? "ตาคุณ" : "ตา AI";
    }
}

function render() {
    boardElement.innerHTML = "";

    for (let r = 0; r < SIZE; r++) {
        for (let c = 0; c < SIZE; c++) {
            const cell = document.createElement("div");

            cell.className = "board-cell " +
                ((r + c) % 2 === 0 ? "light" : "dark");

            if (
                selected &&
                selected[0] === r &&
                selected[1] === c
            ) {
                cell.classList.add("selected");
            }

            if (legalMoves.some(m => {
                const destination = m.moves ? m.moves[0].to : m.to;

                return destination[0] === r &&
                       destination[1] === c;
            })) {
                cell.classList.add("possible");
            }

            const piece = board[r][c];

            if (piece !== 0) {
                const el = document.createElement("div");

                el.className = "piece " +
                    (side(piece) === HUMAN ? "player" : "ai");

                if (king(piece)) el.classList.add("king");

                cell.appendChild(el);
            }

            cell.addEventListener("click", () => clickCell(r, c));
            boardElement.appendChild(cell);
        }
    }

    const counts = countPieces(board);

    playerCountElement.textContent = counts.human;
    aiCountElement.textContent = counts.computer;
    captureElement.textContent = captures;
}

/* =================================
   HUMAN TURN
================================= */

function clickCell(r, c) {
    if (gameOver || thinking || turn !== HUMAN) return;

    initAudio();

    const move = legalMoves.find(m => {
        const destination = m.moves ? m.moves[0].to : m.to;

        return selected &&
            destination[0] === r &&
            destination[1] === c;
    });

    if (selected && move) {
        playHumanMove(move);
        return;
    }

    if (side(board[r][c]) === HUMAN) {
        selected = [r, c];

        const allMoves = getAllMoves(board, HUMAN);

        legalMoves = allMoves.filter(
            m => m.from[0] === r && m.from[1] === c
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
    const isCapture = Boolean(move.moves || move.captured);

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

/* =================================
   TURN CONTROL
================================= */

function endTurn(player) {
    const nextPlayer = -player;

    if (!getAllMoves(board, nextPlayer).length) {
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

        setTimeout(makeAIMove, 100);
    } else {
        thinking = false;
        updateMessage("ตาของคุณแล้ว");
        render();
    }
}

/* =================================
   AI ANIMATION
================================= */

function wait(ms) {
    return new Promise(resolve => setTimeout(resolve, ms));
}

async function animateAIMove(move, animationId) {
    const steps = move.moves || [move];

    for (let i = 0; i < steps.length; i++) {
        if (animationId !== aiAnimationId || gameOver) return;

        const singleMove = steps[i];
        const isCapture = Boolean(singleMove.captured);

        // เดินเพียงหนึ่งจังหวะ
        board = applySingleMove(board, singleMove);

        // นับและเล่นเสียงตามจังหวะจริง
        if (isCapture) {
            captures++;
            playSound("capture");
        } else {
            playSound("move");
        }

        selected = null;
        legalMoves = [];

        updateMessage(
            isCapture
                ? `AI กำลังกินหมาก (${i + 1}/${steps.length})`
                : "AI กำลังเดินหมาก..."
        );

        render();

        // เว้นจังหวะก่อนเดินขั้นต่อไป
        if (i < steps.length - 1) {
            await wait(AI_STEP_DELAY);
        }
    }

    if (animationId !== aiAnimationId || gameOver) return;

    thinking = false;
    endTurn(AI);
}

/* =================================
   AI TURN
================================= */

async function makeAIMove() {
    const animationId = aiAnimationId;

    try {
        const settings = {
            easy: { depth: 2, time: 250 },
            medium: { depth: 5, time: 1000 },
            hard: { depth: 8, time: 2500 },
            expert: { depth: 12, time: 5000 }
        };

        const config =
            settings[difficultySelect.value] || settings.medium;

        transpositionTable.clear();

        const result = findBestMove(
            board,
            config.depth,
            config.time
        );

        if (animationId !== aiAnimationId || gameOver) return;

        if (!result || !result.move) {
            gameOver = true;
            thinking = false;
            updateMessage("คุณชนะแล้ว!");
            render();
            return;
        }

        console.log(
            "AI result:",
            "nodes =", searchNodes,
            "score =", result.score
        );

        await animateAIMove(result.move, animationId);

    } catch (error) {
        console.error("AI error:", error);

        if (animationId !== aiAnimationId) return;

        thinking = false;
        updateMessage("AI เกิดข้อผิดพลาด กรุณาเริ่มเกมใหม่");
        render();
    }
}

/* =================================
   NEW GAME
================================= */

newGameButton.addEventListener("click", () => {
    initAudio();
    createBoard();
});

createBoard();
