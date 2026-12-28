# Exact Sharp-Stick Height Functional $W_{\text{true}}$ and Width-1 Band $I_{p,g}(z)$

**Status: computational discoveries, exhaustive/SA searches, one exact LP ceiling, and one exact net-flux test. No new bound better than $34/9$ is proved here. $\operatorname{Len}(K) \ge 4\alpha(K) + 4$ remains open.**

This file records everything tested in the session after `19_SYNTHESIS_AND_ATTACK_PLAYBOOK.md`, using the repository labels (`PROVED`, `EXACT COMPUTATION`, `NUMERICAL`, `SEARCH`, `IDEA`, `GAP`). Key scripts are saved in `corridors/sharp_band/`.

---

## 1. Net-Flux Closure Resolves the `enneuu` (`5/6`) Crystal Anomaly (`EXACT COMPUTATION` / `NUMERICAL`, Open Problem C12)

A scan of `1,176` dense periodic word crystals on $3^3$ and $4^3$ tori (`3..8`-edge spur-free, $5$-box-free drift words) found **3** crystals whose raw periodic sharp-stick cost exceeded $\frac{3}{4}E$:

| Word | Torus | Strands | $E$ | $W_{\text{per}}$ | $\sum W_{\text{per}} / E$ |
|---|---|---:|---:|---|---|
| `enneuu` | $4^3$ | 4 | 48 | `[8.0, 16.0, 16.0]` | `0.83333` (`5/6`) |
| `ennuwunn` | $4^3$ | 4 | 64 | `[16.0, 21.33, 16.0]` | `0.83333` (`5/6`) |
| `enuuwuun` | $4^3$ | 4 | 64 | `[16.0, 16.0, 21.33]` | `0.83333` (`5/6`) |

However, all three have nonzero net drift per period. When net flux is forced to zero (closing the unbalanced flux with exterior $\ell^1$ returns, or pairing opposite-drift strands):

- **Zero-net-drift UP+DOWN** `enneuu` + `wsswdd` on $4^3$ (`up=2, dn=2, E=48`): $W = [8.0, 12.0, 12.0]$, $\sum W / E = \mathbf{0.66667}$ (`2/3`).
- **Generalized `e n^a u^b w u^b n^a` family** with exact closed $\ell^1$ returns (`test_exact_closed_crystal_ratio.py`): highest open ratio `0.83333`, highest closed ratio **`0.714286`** (`5/7`, at `a=1,b=2` and `a=2,b=1`).
- **All `1,176` dense crystals with net-flux closure** (`scan_all_closed_W.py`): **`0` above `0.75`**, maximum **`0.750000`** (attained at `eneu` on $4^3$, `E_up=64, E_tot=128, W=[32,32,32]`).

**Takeaway (`HEURISTIC` / evidence for C12):** Nonzero-flux periodic crystals can reach $\frac{5}{6}E$, but closing the net flux drops every tested crystal back to $\le \frac{3}{4}E_{\text{tot}}$.

---

## 2. Exact $W_{\text{true}}$ (With Reversal Jogs) on Knots, Pinwheels, and General Spur/5-Box-Free Polygons (`NUMERICAL` / `SEARCH`)

`W_true(w, ax)` (`corridors/sharp_band/check_W_true_498.py` and C++ Dinic implementation `exhaustive_W_true.cpp`, `breed_fixed_L.cpp`) models the sharp-front stick LP of `arc_index_bound.tex` **including zero-length perpendicular reversal jog sticks** at $z_{\text{jog}} = \frac{1}{2}(z_j + z_{j+1})$ (consecutive stick-to-jog pairs excluded).

### 2.1 Stored knots (`498` polygons)
- `arc_index/polygons.txt` (`249` knots): `W_true != W_old` on `8` knots; `max(sum W_true - (3L/4 - 3)) = 0.0000`, `max(min W_true - (L/4 - 1)) = 0.0000` (equality only at `3_1`, `L=24, W=[5,5,5]`).
- `data/min_L_plus_C.txt` (`249` knots): `W_true != W_old` on `6` knots; `max(sum W_true - (3L/4 - 3)) = 0.0000`, `max(min W_true - (L/4 - 1)) = 0.0000` (equality only at `3_1`).

### 2.2 Contest and pinwheel packing files (with net-flux closure)
Script: `corridors/sharp_band/test_W_true_on_pinwheel_violators.py`. **Zero** packings exceeded `sum(W_true)/E_tot = 0.75`:

| File | Packings | $> 0.75$ | max $\sum W_{\text{true}} / E_{\text{tot}}$ | max $\min W_{\text{true}} / E_{\text{tot}}$ |
|---|---:|---:|---:|---:|
| `best_heights/adversary_seeds.txt` | 41 | 0 | `0.62500` | `0.19231` |
| `best_heights/no_reversal_violators.txt` | 155 | 0 | `0.44444` | `0.11111` |
| `best_heights/violators_finite_runs.txt` | 31 | 0 | `0.47368` | `0.14286` |
| `contest/random_stuck_8.txt` | 8 | 0 | `0.58621` | `0.17241` |
| `contest/seeds.txt` | 384 | 0 | `0.66667` | `0.20833` |
| `contest/stuck_45.txt` | 45 | 0 | `0.62500` | `0.18919` |
| `pinwheel/at_limit_25.txt` | 25 | 0 | `0.62500` | `0.17500` |
| `pinwheel/violators_204.txt` | 204 | 0 | `0.60417` | `0.20000` |

### 2.3 Exhaustive 3D spur-free, $5$-box-free polygons (`L = 12..18`)
Script: `corridors/sharp_band/exhaustive_W_true.cpp`.

| $L$ | Polygons | `viol_SUM` ($> 3L/4 - 3$) | `viol_MIN` ($> L/4 - 1$) | `max_SUM_exc` | Worst word | `max_MIN_exc` |
|---:|---:|---:|---:|---:|---|---:|
| 12 | 1,190 | 0 | 0 | `+0.000` | `eeeenuwwwwsd` | `+0.000` |
| 14 | 16,247 | 0 | 0 | `-1.500` | `eeeeenuwwwwwsd` | `-0.500` |
| 16 | 233,740 | 0 | 0 | `-1.000` | `eeennwwsuunwddss` | `-1.000` |
| 18 | 3,399,933 | 0 | 0 | `-0.500` | `eeennwwwsueeddwwsu` | `-0.500` |

### 2.4 Fixed-length and variable-length SA searches against `W_true`
In `breed_from_L18.cpp` and `breed_fixed_L.cpp`, **no** polygon violated `min(W_true) <= L/4 - 1` (Statement M) at any tested length (`L = 20..108`). However, **unknots** can exceed `sum(W_true) <= 3L/4 - 3` (though never `3L/4`):
- `L = 22`: `dsseunednnuusssdennwww`, `W = [5, 6, 4]`, `sum_exc = +1.50` over `3L/4 - 3` (`min_exc = -0.50`).
- `L = 24`: `wnuuessdeeuuwwwdseennddw` (1-flip normal form, `C=14`), `W = [5, 6, 5]`, `sum_exc = +1.00` (`min_exc = +0.00`).
- `L = 30`: `sum_exc = +0.50`, `min_exc = -0.50`. At `L >= 40`, all found values stayed strictly below `3L/4 - 3` and `L/4 - 1`.

---

## 3. 1D Kirchhoff-Dual Bandwidth Relaxation $K_{\text{glob}}$ (`NUMERICAL`)

Relaxing 2D $(x,y)$ crossing incidence to a level-ordered bandwidth bound ($H_j = (\frac{1}{2} + \text{bw}) z_j + x_j$ with $x_j \in [0, \text{bw}]$) gives a fast upper bound $K_{\text{glob}}(P, \text{ax}) \ge W_{\text{true}}(P, \text{ax})$. Notably, for every reversal ($|\Delta z| \ge 2$) the reversal turn $\tau = \pm 1$ cancels identically for every $\text{bw} \ge 0$.

- `arc_index/polygons.txt` (`249` knots): worst `sum(K_glob)/L = 0.78846` (`9_49`, slope `3.8049`, excess over $3L/4$: `+2.0`).
- `data/min_L_plus_C.txt` (`249` knots): worst `sum(K_glob)/L = 0.75926` (`9_4`, slope `3.9512`, excess over $3L/4$: `+0.5`).
- Canonical `3..8`-edge periodic words (`2,899` words): worst closed (with $\ell^1$ return) ratio `0.875` (`eenuwwsd`, slope `3.4286`); worst raw periodic (no return) ratio `1.0` (`eneunu`, slope `3.0`).

So 1D level-ordering alone is too weak to reach slope `4` on arbitrary periodic words, even though it already achieves `3.95` on `min_L_plus_C.txt`.

---

## 4. The Width-1 Band $I_{p,g}(z)$ and Its Exact Global LP Ceiling (`PROVED` feasibility + `NUMERICAL` + `EXACT COMPUTATION` LP)

In the sharp-stick framework of `arc_index_bound.tex` §4, fix $(p, g) \in \{0,1\} \times \{+1, -1\}$ and restrict stick heights to the **Width-1 Band** $I_{p,g}(z)$:
- Unmatched stick at level $z$: fixed at $H_j = \frac{z + p + g}{2}$.
- Matched stick at level $z$: free in the interval between $\frac{z + p}{2}$ and $\frac{z + p}{2} + g$ (i.e. $\frac{z + p}{2} + g x_j$ with $x_j \in [0, 1]$).

**Key feasibility fact (`PROVED`):** Every crossing with $|\Delta z| \ge 2$ is automatically satisfied for **all** $x_j \in [0, 1]$, and every reversal jog ($l \ge 2$) fits inside $I_{p,g}$ with exact margin $\ge \frac{1}{2}$ against all parallel sticks at levels $\le k_1 - 1$ and $\ge k_2 + 1$. Thus **only** $\Delta z = 1$ crossings between matched sticks restrict $x_j \in [0, 1]$, and the resulting primal LP is totally unimodular (solvable by Dinic min-cut).

### 4.1 Empirical performance of $I_{p,g}(z)$
- **Stored knots (`498` polygons, `test_width1_band_theorem.py`):**
  - `polygons.txt`: `MEAN4` worst slope **`4.3784`** (`9_31`, max excess over $3L/4 - 3$: `+1.000`); `BEST4` worst slope **`4.4118`** (`8_11`, max excess over $3L/4 - 3$: **`+0.000`**, max `min_ax - (L/4 - 1)` = **`+0.000`**).
  - `min_L_plus_C.txt`: `MEAN4` worst slope **`4.3784`** (`9_31`, max excess `+1.000`); `BEST4` worst slope **`4.5000`** (`9_1`, max excess **`+0.000`**, max `min_ax - (L/4 - 1)` = **`+0.000`**).
  - Saving relative to baseline $\frac{L+C}{2}$: defining $4\,\mathrm{Save}_{\text{band}} = 4(\frac{L+C}{2} - \mathrm{MEAN4})$, the condition $\mathrm{MEAN4} \le \frac{3L}{4} - 2$ is equivalent to $4\,\mathrm{Save}_{\text{band}} - (2C - L) \ge 8$. On **all 498 stored knot polygons**, $\min(4\,\mathrm{Save}_{\text{band}} - (2C - L)) = \mathbf{+8.00}$ (attained at `3_1`).
- **All `204` pinwheel violators (`test_width1_band_torus.py`):**
  - `MEAN4`: **`0/204`** above `0.75`, max `0.72727` (slope **`4.1250`**).
  - `BEST4`: **`0/204`** above `0.75`, max `0.68182` (slope **`4.4000`**).
  - `J25`: `0.7200` (slope `4.167`). `J34`: `0.6176` (slope `4.857`). `eeuunn`: `0.7500` (slope `4.000`).
- **Dense Hamiltonian box weaves (`test_band1_ham.cpp`, `823` cleaned cycles in `4x4x4` to `6x6x6`, `C/L` up to `0.875`):**
  - `min(4*Save - N1) >= +12.00`, `min(4*Save - (2C - L)) >= +14.00`, `max(BEST4_min - (L/4 - 1)) <= -0.50` across all 4 box sizes.
- **Exhaustive & SA spur-free, $5$-box-free polygons (`test_band1_universal.cpp`):**
  - Short unknots can exceed $3L/4 - 3$ by up to `+2.50` (`MEAN4`, `L=16, 24`) and `+2.00` (`BEST4`, `L=12, 16, 20, 24`), and `min_ax` by up to `+0.50` (e.g. `L=14`), while at `L=44, 64` SA found `sum_exc <= -2.00` (`MEAN4`) / `-4.00` (`BEST4`).

### 4.2 Exact Global All-Words LP Result (`EXACT COMPUTATION` — Barrier!)
`corridors/sharp_band/solve_sharp_band_allwords_lp.py` formulated the exact homogeneous linear program over the **9,246-state, 38,574-arc** 6-edge word graph (all spur-free, $5$-box-free words including all reversals and arbitrary run lengths), optimizing:
- local shift table $\delta \in [0, 1]$ on all length-1 sticks ($l_1, l_2 \in \{0,1\}$) and flat length-2 sticks (`120` canonical variables),
- vertex payments `P_up`, `P_dn` (`980` types each, `502,848` compatible active $\Delta z = 1$ vertex pairs),
- 6-edge word potentials $h$,
- convex mix weight $\beta \in [0, 1]$ between All-Sharp Width-1 Band and All-Cut `TABLE_120`.

Exact HiGHS-IPM results:

| Mode | $\lambda$ | Slope $3/\lambda$ | $\beta_{\text{sharp}}$ | $\mu_{\text{cut}}$ | Active $\delta$ | Solve time |
|---|---:|---:|---:|---:|---:|---:|
| Pure Sharp-Band ($\beta = 1$) | `1.0000000` | **`3.000000`** | `1.00000` | `0.00000` | `8 / 120` | `68,063 s` |
| Mixed (`Cut TABLE_120 + Sharp-Band`) | `0.7941176` | **`3.777778`** (`34/9`) | `0.11765` | `0.88235` | `8 / 120` | `122.6 s` |

**Why it stopped at `3.0` / `34/9`:** With purely local single-vertex pairwise $\Delta z = 1$ payments (`P_up + P_dn >= crossing_cost` for every compatible pair of isolated vertices), worst-case cross-term payments absorb almost the entire gain of shifting $\delta$ (e.g. on `wwwdsseennnuussw`, `true_cross = 0.0000` while `paid_cross = 4.5000`, pushing total charge from `0.7500 L` up to `0.9375 L`).

**Conclusion:** Just as with All-Cut, **isolated local vertex payments cannot exploit the Width-1 Band $I_{p,g}(z)$**. Any proof using $I_{p,g}(z)$ must bound the **global** (or chain/component-level) min-cut savings $4\,\mathrm{Save}_{\text{band}} = \mathrm{RawGain} - \mathrm{FlowLoss}$ rather than charging every potential $\Delta z = 1$ crossing pair independently.
