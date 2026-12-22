# Experiment log
One entry per experiment: date, idea, prediction, what was run, numbers, verdict (keep / dead / park), why.

## 2026-12-22: profile at N = 48 and walk-window sweep
- Callgrind, N = 48 task 1000, `rcFull`: walk about 70% of instructions, about 700 instructions per walk state;
  71% of walk states at the first walk depth (R1 = 26), which kills 95% of its calls at about 123 states per dead call.
- Sweep of the window's upper end (`-walk 8 H`, H = 26..31 at N = 48, H - 2 at N = 44), user CPU:
  N = 48 task 1000 (light): 6.0 -> 4.1 s at H = 30 (1.5x); task 200000 (heavy, 173 s): 156 to 164 s for every H
  (1.1x at best, nodes unchanged within 1%). N = 44: 1.3x and 1.4x at H = 28 to 30 on light tasks.
- Verdict: dead as a lever. CPU is dominated by heavy tasks, where the window changes nothing. Plan: `WILD_PLAN.md`.
