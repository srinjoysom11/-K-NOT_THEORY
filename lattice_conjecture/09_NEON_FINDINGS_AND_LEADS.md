# Neon Handoff: Empty-Box Shortcut Lemma, Cut-Corners Audit, and Roads Past 3.75

*Contributed by Neon (2026-12-25).*

This document summarizes everything **proved**, **computed**, **tested**, and **ruled out** in Neon's session on the conjecture $\operatorname{Len}(K) \ge 4\,\alpha(K) + 4$, along with the **highest-priority breakthrough leads** and **five out-of-the-box directions** to push rigorously past $18/5 = 3.6$ toward slope $4$.

Labels follow `README.md`: **PROVED** (written proof, not yet reviewed by a second person), **EXACT COMPUTATION**, **NUMERICAL**, **HEURISTIC**, **IDEA**.

---

## 1. Major New Results & Discoveries

### A. The Empty-Box Shortcut Lemma (`PROVED`)

**Theorem (Empty-Box Shortcut Lemma).** Let $P$ be a shortest cubic-lattice polygon of a nontrivial knot $K$. No subpath $w = v_0 v_1 \dots v_k$ ($k \ge 3$) of $P$ with $\|v_k - v_0\|_1 = 1$ can lie inside any axis-aligned $1 \times 1 \times m$ (or $0 \times 1 \times m$) lattice prism $B = [a, a+1] \times [b, b+1] \times [c, c+m]$ ($m \ge 1$).

**Proof.**
1. Every point in $\operatorname{int}(B) = (a,a+1)\times(b,b+1)\times(c,c+m)$ has at least two non-integer coordinates, whereas every point on $\operatorname{1-skel}(\mathbb{Z}^3)$ has at least two integer coordinates. Hence $\operatorname{int}(B) \cap \operatorname{1-skel}(\mathbb{Z}^3) = \emptyset$.
2. Since $v_0, v_k \in B$ and $B$ is convex, the unit chord $e^* = [v_k, v_0]$ lies on $\partial B$, so the simple closed cycle $C = w \cup e^*$ lies in $\partial B$.
3. Let $O \in \operatorname{int}(B)$ be the center of $B$, and form the cone $D = \operatorname{Cone}(O, C)$. By convexity of $B$, radial projection from $O$ maps $C$ injectively to $\partial B$, so $D$ is an embedded PL 2-disk with $\partial D = C$ and $D \setminus C \subset \operatorname{int}(B)$.
4. Because $C$ bounds an embedded disk, $C$ is unknotted; since $K$ is nontrivial and $P$ is simple, $e^* \not\subset P$. Since $P \cap \operatorname{int}(B) = \emptyset$, we have $D \cap P = w$ **identically** (regardless of what $P \setminus w$ does on $\partial B$; immune to Whitehead clasping).
5. Pushing $w$ across $D$ onto $e^*$ is a PL ambient isotopy reducing length by $k - 1 \ge 2$, contradicting minimality of $P$. $\square$

**Concrete forbidden subwords (`EXACT COMPUTATION`):**
- **$k = 5$ (Lemma 7):** Up to $O_h$ symmetry, there is a **unique** chord-1 word of length 5 without `a,b,-a`: the unit-cube Petrie 5-arc **`enuws`** (`a, b, c, -a, -b`).
- **$k = 7$:** Out of 14 canonical chord-1 words without `a,b,-a`, **12** lie in a $1 \times 1 \times 2$ box and are strictly forbidden:
  `eenuwsw`, `eenuwwd`, `eenuwws`, `eneusww`, `ennuwsd`, `ennuwss`, `ennwuss`, `enunwds`, `enuuswd`, `enuuwsd`, `enuwwds`, `enuwwsd`.
  The only 2 pierceable ones are the planar $2 \times 2$ squares `eennwws`, `ennwwss` (confirmed via Biot–Savart spanning-tree linking test: $\operatorname{lk} = 1$, vs $\operatorname{lk} = 0$ for all 12 others).
- **Sanity check (`NUMERICAL`):** **0 violations** up to $k \le 15$ across 20 real minimal polygons (`3_1, 4_1, 5_1, 8_12, 8_19–8_21, 9_1, 9_40, 9_42, 9_46, 10_64, 10_71, 10_77, 10_124, 10_125, 10_132, 10_139, 10_145, 10_161`).
- **Historical blockers killed immediately:**
  - `suuswdnndw` (coil blocker) contains `uswdn`, `ndwsu` (Lemma 7)
  - `enuuswdnnuesddnwussd` contains 4 copies of Lemma 7 (`uswdn`, `nuesd`, `dnwus`, `sdenu`)
  - `dseendwssednwwsdennw` (halving + axis $10/3$ blocker) contains 4 copies of Lemma 7 (`endws`, `sednw`, `wsden`, `nwdse`)
  - `enuwwdswuu` (Rule 2 blocker) contains `enuwwds`, `dswuuen` ($k = 7$ Empty-Prism)
- **Canonical state-graph sizes (`EXACT COMPUTATION`):**
  - $L = 7$, only no `a,b,-a`: **899 states, 3793 arcs**
  - $L = 7$, + Lemma 7 ($k \le 5$): **864 states, 3610 arcs**
  - $L = 7$, + Empty-Prism ($k \le 7$): **856 states, 3564 arcs**
  - $L = 8$, + Empty-Prism ($k \le 8$): **3442 states, 14300 arcs**

---

### B. Impact on Cut-Corners + Convex Mixing with Theorem 1 (`EXACT COMPUTATION`)

Reconstructing the exact one-sided clamped cut-corners turning excess $T_{\text{clmp}}$ (and verifying all vertical runs of length $l \ge 2$ have **identically $0$** excess over $l/2$) reproduces the exact baselines on the 899-state graph:
- Unclamped turning excess: $\max T_{\text{uncl}} = 0.300000$ (`slope = 3.75`).
- One-sided clamped turning excess: $\max T_{\text{clmp}} = 1/3 = 0.333333$ (`slope = 3.60`, attained on `enuwsuen`, which contains `enuws`).

**Two immediate jumps once Lemma 7 (`enuws`) is added:**
1. **Turning alone hits slope $4$ (`EXACT COMPUTATION`):** On the 864-state graph (+ Lemma 7), **both** $\max T_{\text{uncl}}$ and $\max T_{\text{clmp}}$ collapse directly to **$1/4 = 0.250000$ (`slope_T = 4.00000`)**.
2. **Convex mixing with Theorem 1 ($6\alpha \le L + C$) kills `nnee` & `eeee` (`EXACT COMPUTATION`):**
   Every high-$T+F$ cycle remaining after Lemma 7 (`nnee`, `eennuuss`, `eeee`) has $C \le L/2$, where Theorem 1 already gives $\alpha \le L/4$, while high-$C$ cycles (`en`, `enu`) have $T = 0$ in cut-corners. Solving the global LP optimizing $(a, b, w_S, w_{Z1}, w_{Z2}, \{\phi_u\})$ simultaneously for
   $$\alpha(K) \le a\cdot \frac{\frac{1}{2}L + T_{\text{clmp}} + F}{3} + b\cdot\frac{L + C}{6}, \qquad a+b=1$$
   gives:

| Graph | Charging Model | Optimal $(a, b)$ | Optimal $(w_S, w_{Z1}, w_{Z2})$ | Certified Bound ($\alpha/L$) | Slope |
|---|---|---|---|---|---|
| 899 states (no `a,b,-a`) | Half-cost ($w_S+w_{Z1}\ge 1/8$) | $(1, 0)$ | $(1/12, 1/24, 0)$ or $(1/16, 1/16, 1/32)$ | $5/18 = 0.2778$ | $18/5 = 3.6000$ |
| **864 states (+ Lemma 7)** | **Half-cost ($w_S+w_{Z1}\ge 1/8$)** | **$(4/5, 1/5)$** | **$(1/16, 1/16, 0)$** | **$4/15 = 0.2667$** | **$15/4 = 3.7500$** |
| 899 states (no `a,b,-a`) | Bulletproof two-sided ($w_S+w_{Z1}\ge 1/4$) | $(6/7, 1/7)$ | $(1/8, 1/8, 0)$ | $2/7 = 0.2857$ | $7/2 = 3.5000$ |
| **864 states (+ Lemma 7)** | **Bulletproof two-sided ($w_S+w_{Z1}\ge 1/4$)** | **$(2/3, 1/3)$** | **$(1/8, 1/8, 0)$** | **$5/18 = 0.2778$** | **$18/5 = 3.6000$** |

*(Going to 856 states $k \le 7$ or 3442 states $L = 8$ gives the exact same `3.7500` / `3.6000`, bottlenecked by length-2 straight-run cycles like `ennwwuuss`, `eennuunn`.)*

> **Ground Rule 4 note:** These LP numbers are `EXACT COMPUTATION` ceilings for the clamped cut-corners charging model. Neither $18/5$ nor $15/4$ should be announced as a proved theorem until (a) the one-sided clamping proof of zero $\Delta k \ge 2$ conflicts and half-edge order is written out and verified in full, and (b) the factor-of-2 charging audit below is resolved.

---

### C. Critical Audit Finding: Factor-of-2 Subtlety in $\Delta k = 1$ Conflict Charging (`EXACT COMPUTATION`)

Auditing the $\Delta k = 1$ conflict charging from first principles revealed an important two-sided stacking subtlety:
- **Verified (`PROVED` + `NUMERICAL`):** In one-sided clamped cut-corners, across 11 knots $\times$ 3 axes $\times$ 8 shifts, conflicts are `{1: 92, 2: 0, 3: 0}` (zero $\Delta k \ge 2$). By local isotopic $\pm\epsilon$ perturbations (pushing C-shapes off, choosing perturbation sign vs $c$ on half-Z shapes), **only** shared paths $m \ge 1$ between a straight-ended strand (`e, e^m, e`) and a Z-shape (`n, e^m, n`) conflict, with probability $1/4$ in one of $\xi_\pm$ and local bump cost $+1$ in $\alpha$ $\implies$ **mean repair cost $= 1/4$**.
- **Two-sided stacking test (`EXACT COMPUTATION`):** Modeling a vertical stack of $K$ alternating layers (`z` even: `e,e,e`; `z` odd: `e,e,n,e,n,e,e`, endpoints fixed at nominal heights) and solving the exact optimal-height LP averaged over $c \in [0, 1)$:
  - $K = 2$ (1 conflict): excess $= 0.0000$
  - $K = 4$ (3 conflicts): excess $= 0.5000$ ($0.1667$/conflict)
  - $K = 10$ (9 conflicts): excess $= 2.0000$ ($0.2222$/conflict, $0.4000$/pair)
  - $K = 40$ (39 conflicts): excess $= 9.5000$ ($0.2436$/conflict, $0.4750$/pair $\to 0.5000$/pair as $K \to \infty$)
- **Consequence:** A single S-vertex or Z1-corner can participate in **two** conflicts (one with $z+1$ and one with $z-1$). For a naive vertex-charging scheme covering both sides independently, each conflict of cost $1/4$ gets $2(w_S/2) + 2(w_{Z1}/2) = w_S + w_{Z1}$ (at $m=1$) and $4(w_S/2) + 2(w_{Z2}/2) = 2w_S + w_{Z2}$ (at $m=2$), requiring **$w_S + w_{Z1} \ge 1/4$** (e.g., $1/8$ per S-vertex and $1/8$ per Z1-corner) — twice the `1/16 S, 1/16 Z, 1/32 C` half-cost model.
- **Action item (see `C16` in `06_OPEN_PROBLEMS.md`):** On our stack test, `e,e,n,e,n,e,e` had 4 corners + 2 extra S-vertices, giving `7/16 = 0.4375 < 0.4750` at $K = 40$, while `n,n,e,n,n` actually has *negative* repair cost and infinite `e,n,e,n` shifts all at once at $O(1)$ cost. Resolving whether `1/16` has a loophole on two-sided stacks determines whether Lemma 7 + Theorem 1 yields **$18/5 = 3.60$** (bulletproof two-sided) or **$15/4 = 3.75$** (half-cost).

---

## 2. Four Immediate Breakthrough Leads (Past 3.75 Toward Slope 4)

### Lead 1 (Highest Immediate Priority): Pure 4-Angle Distance-1 Corner Cutting + Lemma 7 + Theorem 1
- **Construction:** On each horizontal run at fixed $z$, cut every corner `a, b` by distance $1/2$ as usual, **except** when both arms have length $\ge 2$ (`a, a, b, b`), cut by distance **$1$** (connect the midpoint vertex of `a, a` directly to the midpoint vertex of `b, b`, along the unit-square diagonal).
- **Properties:**
  1. **`PROVED` embedded in $z = k$:** The open diagonal $(0,1)\to(1,2)$ of $[0,1]\times[1,2]$ cannot be intersected by any other strand at $z = k$ (3 of the 4 square vertices are ours, blocking any opposing cut at $(1,1)$). Adjacent distance-1 cuts meet end-to-end cleanly at length-2 midpoints with zero overlap.
  2. **Only 4 angles $\{0, 1/4, 1/2, 3/4\}$** $\implies$ one-sided clamping mathematically preserves **zero $\Delta k \ge 2$ conflicts**.
  3. **Completely flattens `nnee` ($T = 0$)** and slashes `eennuu` / `eennuuss` (the exact bottleneck cycles of the `3.75` LP).
- **`NUMERICAL` test on 11 hardest minimal knots** (`3_1, 4_1, 5_1, 8_12, 8_19, 9_1, 9_40, 10_64, 10_71, 10_77, 10_125`, 3 axes $\times$ 8 shifts):
  - `dk_counts = {0: 0, 1: 154, 2: 0, 3: 0}` (**zero** same-level, **zero** $\Delta k \ge 2$).
  - Even charging every $\Delta k = 1$ conflict at full cost `1.0`: slopes are **`4.13`–`4.60`** on 10/11 knots (`3.79` on `9_1`).
- **Next step (`C17`):** Build the exact local turning + conflict charge on the 864 / 856 / 3442-state graphs and solve the global LP mixed with Theorem 1 (under both bulletproof two-sided and half-cost charging).

### Lead 2 (Best Shot at Slope 4.0): 2D Horizontal $m = 4$ Moving Average (Keeping $z \in \mathbb{Z}$ Exact)
- **Key breakthrough:** Previous 3D moving averages failed (`0.883 L`, slope `3.40`) only because averaging $z$ shrank vertical separation. Keeping **$z \in \mathbb{Z}$ completely untouched** and applying $m = 4$ moving average **only in $(x, y)$** on horizontal runs:
  $$P(i) = \begin{cases} \operatorname{mid}(e_i) & \text{if } e_{i-1} \text{ or } e_{i+1} \text{ is vertical},\\ \frac{1}{4}(v_{i-1}+v_i+v_{i+1}+v_{i+2}) = \frac{1}{4}\operatorname{mid}(e_{i-1}) + \frac{1}{2}\operatorname{mid}(e_i) + \frac{1}{4}\operatorname{mid}(e_{i+1}) & \text{otherwise.} \end{cases}$$
- **Properties (`PROVED`):**
  1. By Lemma 6 (no `a,b,-a`), $P(i)$ stays in $(0,1)\times[-1/4, 1/4]$ around $e_i$ (distance $\le 1/4 < 1/2$), so it is **100% embedded & isotopic** in every $z$-plane, and $\Delta z \in \mathbb{Z}_{\ge 1}$ is untouched.
  2. Analytical formulas: for same-$z$ joints strictly in $[c+z/2, c+z/2+1)$, exact $c$-average turning cost $= |t|$. For **any** $\Delta k = 1$ crossing at acute angle $\psi \in (0, 1/2]$, exact mean conflict probability across $\xi_+ \cup \xi_-$ is **$\frac{1}{2} - \psi$**.
- **`NUMERICAL` test on all 11 hardest minimal knots** (3 axes $\times$ 64 shifts):
  - `dk_counts = {0: 0, 1: 1737, 2: 0, 3: 0}` (**zero** same-level, **zero** $\Delta k \ge 2$ observed).
  - `sum3_T / L` $\in [0.6045, 0.6406]$ (`slope_T` $\in [4.68, 4.96]$).
  - Total `sum3_(T+C) / L` (even charging every crossing conflict at full cost `1.0`) $\in [0.6447, 0.7193]$ $\implies$ **slope `4.171` (`9_1`) to `4.654` (`9_40`)** (`4.380` on `10_64`, `4.474` on `3_1`).
- **Automaton max turning (`EXACT COMPUTATION`, 856 states, + Empty-Prism $k \le 7$):**
  - `m4_taper1_uncl`: **`max_T = 0.227416` (`slope_T = 4.12419 > 4.0`)**, worst cycle `eennuuss` ($C/L = 1/2$).
  - `m4_taper2_clmp` (`0.250000`) and `m4_taper1_clmp` (`0.250049`): **both** worst cycles (`enuesuwsdwnd` and `enuwnddswuse`) are **12-edge self-intersecting closed loops** (`disp = (0,0,0)`). True open words like `enuesu` only get `exc = 0.1667` (`slope_T = 4.50`) clamped and `0.0000` unclamped.
- **Technical obstacles (`C18`):**
  1. Forbidding length-12 self-intersecting closed loops (or using a longer window $L = 9\text{–}11$) should drop `m4_clmp` turning well below `0.25`.
  2. Interior `(3,1)` pieces have angle $\arctan(1/3)/\pi \approx 0.1024$: half-edges overshooting up to $1/4$ can theoretically conflict at $\Delta k = 2$ in $H_-$ with a `(3,1)` piece (`0.8976`), and `(4,0)` vs `(3,1)` at $\Delta k = 1$ has conflict cost $\frac{1}{2} - 0.1024 = 0.3976$ (though `(3,1)` only occurs at transitions, never along an infinite straight run). Needs a clean clamp/conflict charge for `(3,1)` pieces or a hybrid with Lead 1.

### Lead 3: Decoupled $H_+ \ne H_-$ Constructive Heights & Direct Dual-Flow Analysis
- **Jensen's Turning Barrier (`PROVED`):** Whenever $\mathbb{E}[D_+] = \mathbb{E}[D_-]$ (same physical height function for $\xi_+$ and $\xi_-$),
  $$\mathbb{E}\!\left[\tfrac{1}{2}(|D_+ - t| + |D_- + t|)\right] \ge \left|t + \tfrac{\mathbb{E}[D_-] - \mathbb{E}[D_+]}{2}\right| = |t|,$$
  forcing every same-height averaging scheme to pay at least the projected planar total curvature $\sum |t_i|$ (which averages to $\frac{1}{2}C$ over $S^2$ by Fáry's theorem).
- **Decoupled $W_v^{\text{dec}}$ (`EXACT COMPUTATION`):** On a single fixed generic slightly-tilted projection $D$ (so $\operatorname{wr}(D)$ cancels identically between $\operatorname{tb}_{\xi_-}$ and $\operatorname{tb}_{\xi_+}$), optimizing $H_+$ and $H_-$ **independently** per edge (verified exact $\operatorname{tb}_- = -6, \operatorname{tb}_+ = +1$ on `3_1` across 5 directions with writhes $-2, -3, -4$) is **dramatically tighter** than coupled $W_z$ (`data/W_table.csv`):
  - Hits **exact $\alpha(K)$** on all 3 axes for `3_1, 4_1, 5_1, 8_12, 9_1, 9_40, 10_64, 10_71, 10_77, 10_125` (e.g., `10_64` drops from `[14, 13, 13]` to `[12, 12, 12]`).
  - Hits **exact $\alpha(K)$** on `9_42` (`8`) and `10_124` (`8`) along face diagonals (beating all 3 coordinate axes which gave `9`).
  - On random dense $4\times 4\times 4$ polygons ($L = 36\text{–}44$, $C/L$ up to `0.944`), `min(W_dec)/L <= 0.1667` and `avg(W_dec)/L <= 0.2037`.
- **Open direction (`C20`):** Construct an explicit decoupled ($H_+ \ne H_-$) height assignment on the unsmoothed polygon, or analyze the dual signed-circulation flow of $W_v^{\text{dec}}$ (see §3.3). On alternating stacked `e,n` and `e,s` staircases, decoupled $H_+$ only rises by $+1/2$ per layer with **zero** horizontal turning cost.

### Lead 4: Rule 2 (Whole Staircases) + Empty-Box Shortcut Lemma
- The previous worst word for Rule 2 (`enuwwdswuu`, `0.2125 L`) is **now forbidden** by Empty-Prism $k = 7$ (`enuwwds`).
- Immediately re-test Rule 2 turning on the 856-state / periodic word space (see `C7`) and check whether pairwise charging beats $0.25\,L$.

---

## 3. Five Out-of-the-Box Ideas (`IDEA`)

Each idea targets a specific structural barrier that capped previous proofs below slope $4$, with a 15-minute Python stress-test to validate or kill it quickly.

### 3.1 Direct Legendrian Front Projections with Monotone (Non-Periodic) Slopes: $\xi_\pm = \ker(dz \mp y\,dx)$
- **Barrier bypassed:** Periodic contact structures $\ker(\cos(\pi z)\,dx \pm \sin(\pi z)\,dy)$ wrap heights $\pmod 1$, causing all $\Delta k = 1$ wrapping conflicts and the $0.50\,L$ vertical baseline.
- **Idea:** Use front-projection tight contact structures $\xi_\pm = \ker(dz \mp y\,dx)$, where $\frac{dz}{dx} = \pm y$ is monotone on $\mathbb{R}$ (no mod-$1$ wrapping) and $\operatorname{tb}_\pm(L_\pm) = \pm\operatorname{wr}(D_\pm) - \frac{1}{2}\#(\text{cusps})$. Rotate the front plane by $45^\circ$ — e.g. $X = x + z$, $Z = z - x$, depth $Y = y$ — so `e, u` move rightward with slopes $-1, +1$; `w, d` move leftward; `n, s` move in depth $Y$. Cusps occur only at $X$-reversals (`en`, `enu`, `nnee`, `eennuu` have zero cusps along aligned axes). Every crossing automatically has the right slope order in one of $\xi_\pm$; resolve wrong-slope crossings locally by minimal cusp insertions.
- **15-min Python test:** Implement the $45^\circ$ (and body-diagonal $X = x+y+z$) front projection on `polygons.txt`, compute $-\operatorname{tb}_+(L_+) - \operatorname{tb}_-(L_-)$ averaged over the 6 face-diagonal (or 4 body-diagonal) front planes, and compare against $L/4$.

### 3.2 Non-Uniform / Density-Adaptive Height Warping $z \mapsto \Phi(z)$ (Breaking the $0.50\,L$ Vertical Floor)
- **Barrier bypassed:** Uniform $z \mapsto \frac{1}{2}z$ hard-wires a $0.50\,L$ vertical floor across 3 axes, leaving only $0.25\,L$ for all turning + conflicts.
- **Idea:** Replace $\frac{1}{2}z$ with a knot-adaptive monotone step function $\Phi(z)$ with slab gaps $\Delta_z = \Phi(z+1) - \Phi(z) \in [0, 1]$. For slab $(z, z+1)$ with $V(z)$ vertical edges and $X(z)$ crossing pairs (at angle $\psi$):
  - Vertical cost $= \Delta_z \cdot V(z)$ (drops to $0$ on crossing-free slabs like `eennuu` / `eennuuss`!).
  - $\Delta k = 1$ conflict probability $= \max(0, 1 - \psi - \Delta_z)$ (drops to $0$ at $\Delta_z = 3/4$ on stacked alternating crystals with huge $X(z)$ and tiny $V(z)$!).
  - Choose $\Delta_z$ by an explicit formula (e.g., $\Delta_z = \min(\frac{3}{4}, c_0\sqrt{X(z)/V(z)})$) or a small per-knot convex program.
- **15-min Python test (`C19`):** On all 249 polygons + synthetic stacked crystals + dense $4\times 4\times 4$ weaves, optimize $\Delta_z \in [0, 1]$ for cut-corners and 2D $m = 4$ (tracking $\Delta k = 2$ gaps via $\Phi(z+2) - \Phi(z) \ge 1$ or explicit cost) and measure how far below $0.75\,L$ the 3-axis sum drops.

### 3.3 Direct Dual Max-Flow / Cycle-Girth Attack on $W_v^{\text{dec}}$
- **Barrier bypassed:** Primal local height constructions hit Jensen's $|t|$ barrier; meanwhile $W_v^{\text{dec}}$ ($H_+ \ne H_-$) stays $\le 0.167\,L$ even on dense $C/L = 0.94$ polygons.
- **Idea:** Attack the LP dual of $W_v^{\text{dec}}$: a maximum-profit circulation $f_z^+$ with capacity $\in [-1, 1]$ on polygon edges and unbounded $g_c \ge 0$ jumping upward at crossings (`under` $\to$ `over`). Decompose $f_z^+$ into simple directed cycles $\gamma_i$. By Lemma 6 + Lemma 7 + Empty-Box Shortcut, a 1-crossing dual cycle jumping $\Delta z = 1$ cannot close along $P$ in fewer than 7 edges (profit $\le 1$, length $\ge 7$). Combining $(f_x, f_y, f_z)$ couples all 3 axes simultaneously because each unit edge moves along only one coordinate axis.
- **15-min Python test (`C20`):** Extract dual optimal solutions $(f_x^\pm, f_y^\pm, f_z^\pm)$ from `linprog` on `polygons.txt` and dense weaves; decompose into simple cycles $\gamma$; inspect the worst $\operatorname{profit}(\gamma)/\operatorname{len}_P(\gamma)$ to see what tight multi-crossing dual cycles look like in $\mathbb{Z}^3$.

### 3.4 $S^2$-Averaged Ropelength Machinery Charged Against the $\mathbb{Z}^3$ $L^1$-Metric
- **Barrier bypassed:** Smooth ropelength has $R(3_1)/\alpha(3_1) \approx 3.274 < 4$, while discrete 3-axis averaging aligns poorly with staircases/coils.
- **Idea:** Apply the continuous $S^2$-averaged height-squeezing + relaxed-order + barycentre repair machinery (from `handoff/02_ROPELENGTH_THEOREMS.md` on branch `research/handoff`) to a 3D smoothed curve $\gamma(P)$ inside the Voronoi $1/2$-tube of $P$, **charged against $L^1$ length $L$**:
  - Straight edge `e`: $\mathbb{E}_{S^2}[\frac{1}{2}|\cos\theta|] = 0.2500$ (exact slope $4$).
  - 2D staircase `en` / `nnee`: shrinks by $1/\sqrt{2} \implies 0.1768$ (slope $5.66$).
  - 3D staircase `enu`: shrinks by $1/\sqrt{3} \implies 0.1443$ (slope $6.93$).
  - Can also optimize an octahedral-invariant probability measure $\mu$ on $S^2$ via LP.
- **15-min Python test (`C19`):** Evaluate exact $S^2$-averaged height-squeezing + crossing repairs (100 Fibonacci-sphere directions) on the 3D $m = 4$ moving-average curve of `polygons.txt` and periodic blockers (`eeee`, `en`, `enu`, `nnee`, `eennuu`, `eennuuss`).

### 3.5 Direct Polyhedral Open-Book / Grid-Diagram Compression
- **Barrier bypassed:** Bypasses Dynnikov–Prasolov and contact geometry entirely.
- **Idea (5a — Folded Open-Book Pages):** Place a binding line $\ell$ through the 3D centroid/median of $P$ (axis, face/body diagonal, or SVD principal axis) and project to cylindrical angle $\theta(s)$. Monotone $\theta$-arcs without radial self-blocking fit on folded polyhedral half-plane pages (a 10-edge twist of $T(2,n)$ has only 2 $\theta$-reversals).
- **Idea (5b — Direct Grid Destabilization):** The naive $xy$-projection gives a grid diagram of size $N_0 \le L/2$. Test whether deterministic local lattice patterns (using Lemma 6 + Lemma 7 + Empty-Box) trigger a global matching of Cromwell destabilizations + exchange moves compressing $N_0 \to N \le L/4$.
- **15-min Python test:** Count cylindrical $\theta$-extrema + radial crossings around $\ell$ on all 249 polygons in `polygons.txt`; run a deterministic Cromwell exchange+destabilization simplifier from the naive $xy$-grid diagram.

**Priority ranking of the 5 ideas:** (1) **3.2 Adaptive $\Delta_z$** & **3.4 $S^2$-averaged vs $L^1$** (fastest to prototype, directly attack the $0.50\,L$ floor and $L^1/L^2$ shrinkage); (2) **3.3 Dual Max-Flow / Cycle-Girth** (deepest structural 3-axis coupling with Empty-Box); (3) **3.1 Front Projections** & **3.5 Open-Book / Grid Compression** (moonshots if periodic contact height-averaging hits a wall below 4).

---

## 4. Dead Ends & Obstructions Uncovered

1. **Unsmoothed Face Diagonals $(1, 1, 0)$ (`PROVED`):** Every crossing is horizontal ($\phi = 0, k_{\text{mid}} \in \mathbb{Z} + 1/2$) vs vertical ($\phi = 1/2, k_{\text{mid}} \in \mathbb{Z}$) with $|k_{\text{mid}}(A) - k_{\text{mid}}(B)| \ge 3/2$, so $\lambda = 1/3$ has zero conflicts for all $c \in [0, 1)$. However, averaging over all 6 face diagonals gives $9\alpha \le 2L + 2C$ (or $2L + 2.5C$ coupled), strictly weaker than Theorem 1 ($6\alpha \le L + C$) due to Jensen's $|t|$ barrier.
2. **Local Corner-Flip Discharging for $C/L$ (`PROVED` obstruction + `NUMERICAL`):** Parallel packed `enu` staircases fill 100% of $\mathbb{Z}^3$ with **$C = L$ (100% corners)**, zero valid corner flips, zero `a,b,-a`, and zero empty-box shortcuts. Hence **no local corner-flip / packing argument** can prove $C/L \le \rho < 1$; any proof of $C \le \rho L$ must use global knottedness. (50,000-step corner-flip SA on the 4 hard knots stayed above $L/2$: `9_1` $30/54$, `10_125` $29/54$, `10_71` $32/62$, `10_77` $32/62$.)
3. **Pure Smooth Ropelength Bounds (`PROVED` ceiling $< 4$):** For the trefoil, $R(3_1)/\alpha(3_1) \approx 16.37/5 = 3.274 < 4$. Any proof discarding the $\mathbb{Z}^3$ $L^1$-metric cannot reach slope $4$ (though charging $S^2$-averaged smoothed curves against $L^1$ length $L$ remains viable; see §3.4).
4. **Reversal-Sign Coupling Pitfall (`PROVED` bug to avoid):** In $\alpha \le \frac{1}{2}\sum(|D_+ - t| + |D_- + t|)$, the writhe $\operatorname{wr}(D)$ cancels **only** when $L_+$ and $L_-$ share the **same** planar diagram $D$. Allowing independent reversal signs $t_+ = +1, t_- = -1$ at a vertical reversal changes writhe differently in $\xi_+$ and $\xi_-$ and breaks the inequality (falsely giving $3 < 5$ on `3_1`). Always use a single fixed planar diagram (or shared $t$).
5. **Extremal Knot Families $< 5$ (`HEURISTIC`, still open):** 1-core + 1-helix gives slope 5 ($T(2,n)$); naive alternating basketweave gives slope 6; 3-strand shift register on a $1\times 1$ square gives 16 edges per $\Delta\alpha = 1$. Still no known family with $\operatorname{Len}/\alpha < 5$.

---

## 5. Concrete Next Steps (Ordered by Expected ROI)

1. **Audit & finalize `1/16` vs `1/8` conflict charging** on one-sided clamped cut-corners (`C16`): verify half-edge order and two-sided stacks; if `1/16` holds, export a pure-integer potential certificate on the 864-state graph (+ Lemma 7) for $15/4 = 3.75$ (otherwise $18/5 = 3.60$ bulletproof two-sided).
2. **Global LP for Lead 1 (Pure 4-Angle Distance-1 Corner Cutting + Lemma 7 + Theorem 1)** (`C17`): test under both bulletproof two-sided and half-cost charging.
3. **Push Lead 2 (2D Horizontal $m = 4$ Moving Average + Empty-Box + Theorem 1) to Slope 4.0** (`C18`): forbid length-12 self-intersecting closed loops and derive a clean `(3,1)` conflict charge / clamp rule.
4. **Test Lead 4 (Rule 2 without `enuwwds`)**, **Adaptive Height Warping $\Delta_z$ (§3.2)**, and **$S^2$-Averaged Ropelength vs $L^1$ (§3.4)** (`C7`, `C19`).
5. **Extract dual cycles of $W_v^{\text{dec}}$ (§3.3)** and stress-test Statement M/S on knotted dense weaves (`C20`, `C3`).
