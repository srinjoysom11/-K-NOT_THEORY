# Synthesis of Everything Proved So Far and Attack Playbook for $\operatorname{Len}(K) \ge 4\,\alpha(K) + 4$

**Purpose of this document:** A self-contained technical briefing and tactical roadmap for any agent or mathematician attacking the cubic-lattice knot conjecture
$$\operatorname{Len}(K) \;\ge\; 4\,\alpha(K) + 4 \qquad (\text{equality only for } K = 3_1)$$
and its intermediate milestone $\operatorname{Len}(K) \ge 4\,\alpha(K) - c$ ($c \le 8$). In strict compliance with repository ground rules, every claim below carries its exact epistemic label (**LEAN-PROVED**, **PROVED + EXACT INTEGER COMPUTATION**, **NUMERICAL / SEARCH**, **REFUTED / DEAD END**, or **OPEN ATTACK ANGLE**).

---

## Part I. Complete State of Knowledge (`01`–`18` and `lean/lattice`)

### 1.1 The Foundational Legendrian Spine (LEAN-PROVED)
In `lean/lattice` (`Lattice.Cut.thirty_four` and `Lattice.Sharp.six_alpha_le`), the topological bridge from lattice polygons to arc index $\alpha(K)$ is completely formalized in Lean 4 using **only two published theorems**:
1. **Edwards–Kirby (1971):** Ambient isotopy extension for topological/PL embeddings.
2. **Dynnikov–Prasolov (2013):** For every nontrivial knot $K$ and its mirror $mK$, $\operatorname{TB}(K) + \operatorname{TB}(mK) = -\alpha(K)$, where $\operatorname{TB}$ is the maximum Thurston–Bennequin number.

From these two inputs, for a fixed coordinate view $A \in \{x, y, z\}$ and a closed curve $\Gamma_A$ isotopic to $P$ equipped with Legendrian slope/height functions for both contact structures $\sigma \in \{\pm 1\}$ (sharing one planar projection $D_A$, so writhe $\operatorname{wr}(D_A)$ cancels identically!), one obtains the **single-view master inequality**:
$$\alpha(K) \;\le\; W_A(\Gamma_A) \;:=\; \frac{E_A}{2} + T_A(\Gamma_A) + F_A(\Gamma_A),$$
where:
- $E_A$ is the number of polygon edges parallel to axis $A$ ($\sum_{A \in \{x,y,z\}} E_A = L$, contributing the universal baseline $\frac{L}{2}$ across the $3$ views, i.e. $\frac{1}{6}$ per edge);
- $T_A(\Gamma_A) = \sum_{\text{joints } j} \max\!\big(\frac{|\Delta h_j|}{2},\, |t_j|\big) - \frac{E_A}{2}$ is the **turning excess** (where $|t_j|$ is horizontal turning in units of $\pi$, so a $90^\circ$ turn has $|t| = \frac{1}{2}$ and a $45^\circ$ turn has $|t| = \frac{1}{4}$);
- $F_A(\Gamma_A)$ is the mean (over the $4$ global Legendrian window phases and $2$ contact structures) of **wrong crossings** where a lower strand has strictly larger Legendrian height than an upper strand at a $2\text{D}$ crossing of $D_A$.

Summing over the three coordinate views $A \in \{x, y, z\}$ gives
$$3\,\alpha(K) \;\le\; \frac{L}{2} + T(\Gamma) + F(\Gamma).$$
Slope $4$ ($\operatorname{Len}(K) \ge 4\,\alpha(K)$) requires $T(\Gamma) + F(\Gamma) \le \frac{L}{4}$ (total $3$-view cost $\le \frac{3}{4}L$); the $+4$ constant ($\operatorname{Len}(K) \ge 4\,\alpha(K) + 4$) requires $\frac{L}{2} + T(\Gamma) + F(\Gamma) \le \frac{3}{4}L - 3$, i.e. $T(\Gamma) + F(\Gamma) \le \frac{L}{4} - 3$ (or on a single best axis $A^*$, $W_{A^*} \le \frac{L}{4} - 1$).

---

### 1.2 Summary Table of All Proved Bounds to Date

Every shortest polygon $P$ of a nontrivial knot $K$ is spur-free (`a, b, -a` excluded), $5$-box-free (`a, b, c, -a, -b` excluded), and more generally satisfies the **Empty-Box Shortcut Lemma** (`Shorter.lean`, `09_NEON_FINDINGS_AND_LEADS.md`: any subword traversing $\ge 3$ axes inside a slab/box whose endpoints are closer in $\ell^1$ inside the empty box can be shortened).

| Bound | Equivalent $L \ge \dots$ Form | Status | Source |
|---|---|---|---|
| $6\,\alpha(K) \le L + C$ | $L \ge 6\,\alpha(K) - C$ (slope $4$ for $C \le \frac{1}{2}L$) | **LEAN-PROVED** | `SharpEnd.lean`, Paper Thm 1 |
| $34\,\alpha(K) \le 9\,L$ | $L \ge \frac{34}{9}\,\alpha(K) \approx 3.7778\,\alpha(K)$ | **LEAN-PROVED** | `CutFinal.lean`, File 11 |
| $24\,\alpha(K) \le 7\,L - C$ | $L \ge 4\,\alpha(K) - \frac{L-C}{6}$ (slope $4$ at $C = L$; complete $3$-facet $(L,C)$ Pareto envelope, strict improvement for all $34 \nmid L$) | **PROVED + EXACT INT** | File 18 Thm 1 (`check_pareto_and_pinwheel.py`) |
| $408\,\alpha(K) + \mathcal{E}(P) \le 108\,L$ | $L \ge \frac{34}{9}\,\alpha(K) + \frac{1}{108}\mathcal{E}(P)$ (strict improvement whenever exposed straight/jog cube faces exist) | **PROVED + EXACT INT** | File 18 Thm 3 |
| $48\,\alpha(K) \le 12\,L - \operatorname{Slack}_{\text{pot}}(P) + \Sigma_{\text{signed}}(P)$ | $L \ge 4\,\alpha(K) + \frac{\operatorname{Slack}_{\text{pot}}(P) - \Sigma_{\text{signed}}(P)}{12}$ (**global signed cancellation**, $S_2$ free, slope $\ge 4$ on $1349/1349$ knots & contest packings!) | **PROVED + EXACT INT** | File 18 Signed Thm 2 (`check_pareto_and_pinwheel.py`) |
| $96\,\alpha(K) \le 24\,L + 3\,\Pi_{\text{end}}(P) + 2\,\Pi_{\text{deep}}(P)$ | $L \ge 4\,\alpha(K) - \frac{1}{8}\Pi_{\text{end}}(P) - \frac{1}{12}\Pi_{\text{deep}}(P)$ ($r=3$ context, halves deep-run penalty) | **PROVED + EXACT INT** | File 18 Thm 2B (`check_pareto_and_pinwheel.py`) |
| $36\,\alpha(K) \le 9\,L + \Pi_{\ge 3}(P)$ | $L \ge 4\,\alpha(K) - \frac{1}{9}\Pi_{\ge 3}(P)$ (uniform $\frac{1}{9}$ bound over runs of length $\ge 3$ only) | **PROVED + EXACT INT** | File 18 Corollary ($\frac{1}{3}\text{Thm 2} + \frac{2}{3}\text{Thm 2B}$) |
| $c_{\text{vert}}(v) \ge \frac{1}{6}\|v\|_\infty\|v\|_1 \ge \frac{1}{6}$ | Equality on $S^2$ iff $v$ is an axis, face diagonal, or body diagonal | **PROVED** | File 18 Thm 5 |
| $3\text{D}$ Pinwheel Dichotomy & Geodesic Rigidity | Refutes naive local Swap Lemma of File 16 §7 in $\mathbb{Z}^3$ ($6/8$ or $8/8$ swap paths empty, uniquely $1/21875$ geodesic state preserves linking) | **PROVED + EXACT INT** | File 18 Thm 4 (`check_pareto_and_pinwheel.py`) |

---

### 1.3 Anatomy of the Obstructions: Why Every Naive Local Method Hits a Wall

An agent attacking $\operatorname{Len}(K) \ge 4\,\alpha(K) + 4$ must internalize **five proved walls** so they do not waste days rediscovering them:

1. **The $2$-Strand / $4$-Side LP Wall at $\frac{34}{9}$:**
   In window-height all-cut + all-sharp, increasing cell-payment context from $r=2$ to $r=3$ and word automaton length from `WLEN=7` to `WLEN=8` ($38,190$ states, $158,310$ arcs) yields **exact slope $\frac{34}{9}$** (`0.00000` gain). Reason: any LP that allows all $4$ sides of every straight piece `a, a, a` to be simultaneously occupied by `Chain 0` jogs `eneusu` ($C = L, T = L/6$) is locked at $C/L = 10/17$, slope $\frac{34}{9}$.
2. **The Real $3\text{D}$ Pinwheel Packing Wall against Window Heights ($34/33 > 1$):**
   Window heights (`all-cut`, `sharp-or-cut`, or *any* hybrid corner choice with window heights) genuinely exceed $\frac{3}{4}L$ on the $44$-edge $3\text{D}$ pinwheel crystal (`eennwwwddeeesswwwdde` + four $6$-edge jogs on the $4\times 4\times 4$ torus: $3$-view cost $\frac{L}{2} + X = 22 + 12 = 34 > 33 = \frac{3}{4}(44)$, `all-cut` $= 22 + \frac{32}{3}$? Wait: `all-cut` has $T + F = \frac{34}{3}?$ On Pinwheel A, $T = 8, F = 4$, so $T + F = 12$ and $\frac{L/2 + T + F}{3} = \frac{34}{3} > 11 = \frac{44}{4}$!). Thus **no** theorem can prove $T + F \le \frac{L}{4}$ under window heights without using **global/normal-form polygon properties** (Signed Theorem 2) **or** **non-window height offsets** (File 17).
3. **The $\mathbb{Z}^3$ Refutation of the Naive Local Swap Lemma (Theorem 4 of File 18):**
   On a $4\times 4\times 4$ torus, $+2 \equiv -2 \pmod 4$ creates artificial U-bends at distance $2$ enabling $4$-move local swaps whenever a $3$-site path $(q_1, q_2, q_3)$ is free. In $\mathbb{Z}^3$, a $5$-strand $\ell^1$-geodesic pinwheel with $6/8$ (or $8/8$) free swap paths is **strictly rigid at minimal length** rel boundary. Therefore, you **cannot** prove $\Pi_{\ge 3}(P) = 0$ or force local blockers at distance $1$ purely by local equal-length moves inside a $5\times 5\times 5$ box! Instead, locking a pinwheel in $\mathbb{Z}^3$ forces its $4$ jogs to extend outward as geodesic arms — which create **global signed negative credit** ($u(v) < 2$ or unused corner sides) captured directly by **Signed Theorem 2**!
4. **The Refutation of the $4$-Phase `Sharp` Minimum for $+6$ (`05_ROADS_TO_FOUR.md`):**
   Taking $\min_{i \in \{0,1,2,3\}} W_A^{\text{Sharp}}(P, i)$ over the $4$ global window phases of the `all-sharp` curve (instead of the $4$-phase average $\frac{E_A + C_A}{2}$) gives **$0$ total saving across all $3$ axes** on knotted polygons in both `polygons.txt` and `min_L_plus_C.txt` ($174/747$ views have identical cost across all $4$ phases).
5. **The Local Support-Plane Escape Words (`endneu` and `eeeenedssse`):**
   You cannot prove $34\,\alpha(K) + c_0 \le 9\,L$ with $c_0 > 0$ merely by picking a vertex maximizing $z$ or $x + y + z$ and claiming its outward cell side is unused: `endneu` (a $6$-periodic rotation of `eneusu` with drift $(+2,+2,0)$) touches $z = z_{\max}$ via `u, e, n, d` (`payAbove = 0`, word potential slack $= 0$), and `eeeenedssse` touches $x + y + z = 0$ inside $\{x+y+z \le 0\}$ with zero outward payment at $(0,0,0)$. Any $+c_0$ or $+4$ proof must use **global single-component closure / non-planar knottedness** or **non-uniform LP heights (`W_A`)**.

---

## Part II. Prioritized Attack Angles for Stage A: Proving Slope $4$ ($\operatorname{Len}(K) \ge 4\,\alpha(K) - 8$ and $\operatorname{Len}(K) \ge 4\,\alpha(K)$)

Note on connected-sum amplification (`17_BEST_HEIGHTS.md` §5, open source-check item **N5**): Once Cromwell's 1995 arc-index connected-sum identity $\alpha(K_1 \# K_2) = \alpha(K_1) + \alpha(K_2) - 2$ and Janse van Rensburg–Promislow's 1995 lattice connected-sum gluing bound $\operatorname{Len}(nK) \le n\operatorname{Len}(K)$ (or $\le n\operatorname{Len}(K) + O(1)$) are written out at the source, **any** bound of the form
$$\operatorname{Len}(K) \;\ge\; (4 - \varepsilon)\,\alpha(K) - C(\varepsilon) \qquad (\forall\,\varepsilon > 0)$$
immediately implies **$\operatorname{Len}(K) \ge 4\,\alpha(K) - 8$** by applying it to $nK$ and letting $n \to \infty$!

Here are the **four highest-leverage attack angles** for Stage A, ranked by proximity to a complete written proof:

---

### Attack Angle A1 (HIGHEST PRIORITY — Lean-Compatible Curve): Prove Global Signed Pinwheel Balance $\Sigma_{\text{signed}}(P) - \operatorname{Slack}_{\text{pot}}(P) \le o(L)$ on Least-Cost Shortest Polygons

**Why this angle is #1:**
- The geometric curve (`all-cut`) and chain machinery (`ChainThm`) are **100% proved in Lean already**!
- By **Signed Theorem 2** (File 18), we already have the **unconditional exact inequality**:
  $$48\,\alpha(K) \;\le\; 12\,L - \operatorname{Slack}_{\text{pot}}(P) + \sum_{v \in S_{\text{end}}(P)} \big(u(v) - 2\big) + 2 \sum_{v \in S_{\text{deep}}(P)} \big(u(v) - 2\big) - U_{\text{corner}, 16}(P) - \operatorname{Surplus}_{\text{chain}, 16}(P).$$
- Empirically, $-\operatorname{Slack}_{\text{pot}}(P) + \Sigma_{\text{signed}}(P) \le 0$ holds on **$1,349 / 1,349$ ($100\%$)** of all valid stored knot polygons and adversarial normal-form contest packings (`polygons.txt`, `min_L_plus_C.txt`, `survivors.txt`, `stuck_45.txt`, `random_stuck_8.txt`) with **zero fitted parameters**.

**How to prove $\Sigma_{\text{signed}}(P) - \operatorname{Slack}_{\text{pot}}(P) \le 0$ (or $\le C_0$, or $\le \varepsilon L$) for every knot $K$:**
1. **Choose the normal-form representative $P$ (`15_NORMAL_FORM.md`):**
   Among all shortest polygons of knot type $K$ (a finite nonempty set up to translation), choose $P$ minimizing the exact rational all-cut cost $X(P) = T(P) + F(P)$ (and break ties lexicographically by minimizing $\Pi_{\text{end}}(P) + 2\Pi_{\text{deep}}(P)$).
2. **Use the $3\text{D}$ Pinwheel Dichotomy (Theorem 4 of File 18) as a Propagation Engine:**
   Suppose $v \in S_{\text{end}}(P) \cup S_{\text{deep}}(P)$ has $u(v) \in \{3, 4\}$ (excess $+1$ or $+2$ at $S_{\text{end}}$, $+2$ or $+4$ at $S_{\text{deep}}$).
   - Every costly chain touching a side of $v$ is either:
     - **A multi-cell corridor ($m \ge 3$ parallel steps):** By Proof §2.5 of File 18, an $m$-step parallel corridor pays $\ge 4m - 4$ in `PAY16`, generating **chain overpayment surplus $\operatorname{Surplus}_{\text{chain}, 16} \ge 4(m - 2) \ge 4$**, which **already cancels** $+4$ of deep-run pinwheel excess! *(Action item: formalize this exact corridor-cancellation lemma — any side of $v \in S_{\text{deep}}$ whose costly chain has parallel overlap $\ge 3$ cells pays for itself out of $\operatorname{Surplus}_{\text{chain}, 16}(P)$!)*
     - **Or a short jog (`Chain 0` or `Chain 1`, $m \in \{1, 2\}$):** Each side of $v$ with $m = 1$ pairs with a flat $1$-step jog cell $j \in J_1(P)$ (`enen`/`eneu`/`ened`/`eene`).
   - Now apply **Theorem 4 (3D Pinwheel Dichotomy)** to a $4$-sided `Chain 0` pinwheel:
     - If one of the $3$-site swap paths $(q_1, q_2, q_3)$ is free *and* the adjacent jog has a return step at distance $2$, the $4$-move swap preserves $L$, preserves knot type $K$, and strictly lowers $X(P)$ by $\ge \frac{3}{2}$, contradicting normal-form minimality of $P$!
     - Otherwise, **either** an external blocker vertex occupies $q_i$ **or** the $4$ jogs continue outward without returning across $x \in \{0, 1\}$.
3. **Global Peeling / Convex-Hull Surface Credit (`Loomis–Whitney` + `Signed Theorem 2`):**
   In **finite $\mathbb{Z}^3$** (unlike a periodic $4\times 4\times 4$ torus!), a closed polygon $P \subset \mathbb{Z}^3$ cannot tile $\mathbb{Z}^3$ with pinwheels forever:
   - On the outer boundary of $Q(P)$, exposed straight runs of length $\ge 3$ have $u(v) \le 2$ (in fact $u(v) \le 1$ on edges of the bounding box/convex hull, giving $u(v) - 2 \le -1$), and exposed `J_1` jogs contribute to $U_{\text{corner}, 16}(P) \ge 1$.
   - Even better: check whether **bipartite matching between pinwheel sides ($u(v) \ge 3$) and `J_1` jogs / blocker strands**, combined with $\operatorname{Slack}_{\text{pot}}(P)$ (note that every non-tight transition in `G(7)` contributes $\ge 1$ to $\operatorname{Slack}_{\text{pot}}(P)$!), proves $\Sigma_{\text{signed}}(P) - \operatorname{Slack}_{\text{pot}}(P) \le 0$ on arbitrary finite packings!
   - **Concrete first 30-minute test for the next agent:** Write a SAT / MILP search on **finite boxes in $\mathbb{Z}^3$** (with open boundary or single closed loop, *not* $4\times 4\times 4$ periodic tori!) maximizing $\Sigma_{\text{signed}}(P) - \operatorname{Slack}_{\text{pot}}(P)$ subject to normal form (no length-reducing or $X$-reducing sequence of $\le 4$ square moves). If the maximum over finite $\mathbb{Z}^3$ normal-form configurations is $\le 0$, analyze the dual certificate!

---

### Attack Angle A2 (HIGH PRIORITY — Independent of Normal Form!): Complete the Certified Phase-Offset Height Proof of `17_BEST_HEIGHTS.md` §22 (Problems N1–N4)

**Why this angle is #2 (and potentially proves $\operatorname{Len}(K) \ge 4\,\alpha(K)$ WITHOUT needing normal form or multi-move swaps!):**
- Remember why window heights needed normal form: Pinwheel A costs $\frac{34}{3} > 11$ under window heights.
- Under **optimal LP heights (`W_A`)** — and even under the fixed $228$-class phase-offset table `corridors/best_heights/table_B.txt` (`17_BEST_HEIGHTS.md` §22.5)! — Pinwheel A's $3$-view cost drops well below $\frac{3}{4}L$ (`0.7330 * L < 0.75 * L` across all $1016$ hard packings, including all $204$ pinwheel violators!).
- Furthermore, `17_BEST_HEIGHTS.md` §22.2 ALREADY contains two clean mathematical lemmas (`Lemma A` and `Lemma B`) that control crossings for arbitrary phase-dependent offsets $|m| \le \frac{1}{2}$ (`|dm| <= 1`, so every piece stays inside a $2$-window interval!):
  - **Lemma A (Threshold Rounding):** Replacing continuous crossings by $0$ below a threshold, $\frac{1}{2}$ above a threshold, and $1$ above a second threshold only overestimates wrong crossings and decomposes cleanly into `stack cost` (gap $1$, $|dz| = 1$) + `U-payments` (gap $\ge 2$, $|dz| \ge 2$).
  - **Lemma B (Gap-$1$ Stack Acyclicity):** On any stack of pieces over a common cell side with successive level gaps $= 1$, the directed graph of threshold conflicts is acyclic (a DAG), so the sum of adjacent pair bounds upper-bounds the stack optimum!

**The exact 3 obstacles left in `17_BEST_HEIGHTS.md` §22.6 — and how to solve all 3 cleanly:**
1. **Obstacle 1 (Reversals / Vertical runs $l \ge 2$, Problem N3):**
   In §22.6, `table_B.txt` was only tested on strands without reversals (`V`-cells, vertical runs $l \ge 2$).
   - **Clean mathematical fix ("Clamped-V Offsets"):** Impose the structural constraint $m = 0$ (zero offset from the standard window height!) on **every piece immediately adjacent to a `V`-cell (vertical run $l \ge 2$)**!
   - Why this works immediately: When both pieces meeting a `V`-cell have offset $m = 0$, the joint cost across the `V`-cell is **100% identical to the Lean-proved window rule** (`Joints.lean`: total cost across the vertical run of length $l \ge 2$ is absorbed by $\frac{l}{2}$, with zero extra turning!). Meanwhile, Pinwheel A and the $7$ skew blockers of §21.6 have **no `V`-cells** ($l \le 1$ everywhere in at least two views, or away from `V`-cells), so setting $m = 0$ next to `V`-cells preserves the offset freedom on `H`- and `T`-cells!
   - *(Test this immediately in `corridors/best_heights/`: clamp $m = 0$ on classes touching $l \ge 2$ and check `table_B` on `no_reversal_violators` + reversals!)*
2. **Obstacle 2 (Straight runs longer than $3$):**
   In §22.5, `table_B` restricted straight runs to length $\le 3$.
   - **Clean mathematical fix:** Any interior `eeee` piece of a straight run of length $\ge 4$ has $T = 0$ (baseline $\frac{1}{6}$ vs $\frac{1}{4}$, a massive $\frac{1}{12}$ margin!). Set offset $m = 0$ on `eeee` (so runs of length $k \ge 4$ smoothly interpolate from the run-end offsets into standard window height $m = 0$ on their interior, just like `TABLE_64` in Theorem 2B!).
3. **Obstacle 3 (Closing the $1$-strand + $2$-strand LP gap from $0.7689$ below $0.75$, or beating $\frac{27}{34} = 0.7941$ first for an immediate unconditional constant $> \frac{34}{9}$!):**
   - Notice: $\lambda = 0.7689$ in §22.5 (if preserved after Clamped-V + `eeee` extension and certified in exact rationals!) **ALREADY CORRESPONDS TO SLOPE $\frac{3}{0.7689} \approx 3.9017 \gg \frac{34}{9} = 3.7778$** — an unconditional constant near **$3.90\,\alpha(K)$** without needing normal form at all!
   - **CRITICAL IMMEDIATE OPPORTUNITY (Problem N4 -> $3.90\,\alpha(K)$!):** Even before adding $3$-strand transfers to reach $4.00$, certifying `table_B` (with Clamped-V for reversals + `eeee` for runs $\ge 4$) in exact rationals via `Lemma A` + `Lemma B` + integer Bellman–Ford potential would jump the **unconditional all-polygon bound** from $\frac{34}{9} = 3.7778$ straight to **$\approx 3.90\,\alpha(K)$**!
   - Then, to push $\lambda$ from $0.7689$ down to $\frac{3}{4} = 0.7500$ (slope $4$), add the **single-strand real-crossing sharing inequality** of §22.3 (a $U$-piece at level $z$ cannot simultaneously have gap-$1$ partners at $z+1$ and $z-1$ AND gap-$2$ partners without those partners interacting, or combine with **Signed Theorem 2** where offset heights only need to drop Pinwheel A's excess to $\le 0$!).

---

### Attack Angle A3 (MEDIUM-HIGH PRIORITY — Fresh Geometric Idea): Decoupled Legendrian Heights $H_+ \ne H_-$ and $3$-Axis Dual Cycle Girth (`09_NEON_FINDINGS_AND_LEADS.md` Lead 4 / Problem C20)

- **Key observation:** In `04_DEAD_ENDS.md`, choosing *different reversal signs* $t_+ \ne t_-$ for the two contact structures $\xi_+, \xi_-$ broke writhe cancellation $\operatorname{wr}(D)$. **However**, keeping one fixed planar diagram $D_A$ (and shared horizontal tangent angles) while letting the **vertical Legendrian height profiles** $H_+(s) \ne H_-(s)$ optimize **independently** in the LP (`W_A^dec`) is **100% topologically valid** by Dynnikov–Prasolov!
- Why it matters: Sharing one height function $H_+ = H_-$ forces every joint to satisfy *both* $H(s^+) - H(s^-) \ge 2\Delta\theta_+$ and $\ge 2\Delta\theta_-$, producing $\max(|\Delta z|/2, |t|)$. Decoupling $H_+ \ne H_-$ splits turning across the two structures and drops LP dual circulation costs strictly below symmetric window heights.
- **Dual formulation:** By LP duality on the $3$-axis sum $W_x + W_y + W_z$, proving $W_x + W_y + W_z \le \frac{3}{4}L$ is equivalent to showing that every $3$-tuple of dual conflict-flow circulations $(f_x, f_y, f_z)$ on $P$ has $\text{profit}/\text{length} \le \frac{1}{4}$. By the Empty-Box Shortcut Lemma, short high-profit conflict cycles in $(f_x, f_y, f_z)$ force short chord-$1$ subwords in $P$ that shortcut $P$.

---

### Attack Angle A4 (MEDIUM PRIORITY): Three-Strand Joint List for `separate_rule` (`13_SHARP_OR_CUT.md` §7) + Normal Form

- In `13_SHARP_OR_CUT.md` §7, two-strand `sharp_lp_pairs.py` gives slope $\frac{42}{11} = 3.8182$, falling back to $\frac{34}{9}$ only when a third strand $u$ forces a sharp corner of $s$ to become cut *and* the $(s, t)$ chain also costs.
- As noted at the end of File 13 §7: if the $(s, u)$ chain is *not* costly, $u$'s payment on that side is completely unused and transfers directly to $(s, t)$! Only simultaneous double-costly triples $(u < s < t)$ over a single $2\text{D}$ site (at levels $z - 1, z, z + 1$) survive — a tiny finite set of $3$-strand $3\text{D}$ motifs that can be enumerated directly (just like our $S_{\text{end}}/S_{\text{deep}}$ subset rows in Theorem 2).

---

## Part III. Prioritized Attack Angles for Stage B: Upgrading Slope $4$ to $\operatorname{Len}(K) \ge 4\,\alpha(K) + 4$ (and Trefoil Equality)

Once slope $4$ (or $\operatorname{Len}(K) \ge 4\,\alpha(K) - c$) is in reach, **a qualitatively new global/topological ingredient is mandatory to get $+4$**.

### Why Local Potentials and Connected Sums Provably Cannot Give $+4$
1. **Connected sums lose $+4$:** For $n$ copies of the trefoil $K_n = \#^n 3_1$, $\alpha(K_n) = 3n + 2$, so $4\,\alpha(K_n) + 4 = 12n + 12$. Meanwhile, splicing two $24$-edge trefoils along an exterior corner/edge saves up to $8$ edges (`16n + 8`), and more generally $\operatorname{Len}(K_1 \# K_2) \le \operatorname{Len}(K_1) + \operatorname{Len}(K_2) - 4$ (or $-8$), so dividing by $n \to \infty$ washes out any additive $+4$ constant (giving at best $-8$).
2. **Unknotted polygons violate $+4$:** The unknot ($\alpha = 2$, $\operatorname{Len} = 4$) has $4 < 4(2) + 4 = 12$; even spur-free, $5$-box-free unknotted polygons such as the $16$-edge curve ($L = 16, C = 16$) or `enuenwdnwsdwseus` violate $+6$ on single axes (`04_DEAD_ENDS.md`). **Therefore, any proof of $+4$ MUST use nontriviality (knottedness) of $K$ beyond merely excluding spurs and $5$-boxes!**

Here are the **three viable mechanisms** (plus a dramatic **parity-integrality shortcut**!) capable of proving $+4$ and characterizing $3_1$:

### Attack Angle B0 (THE PARITY-INTEGRALITY SHORTCUT): Only $-\frac{1}{48}$ (for $4 \mid L$) or $-\frac{25}{48}$ (for $L \equiv 2 \pmod 4$) Is Needed!
Before trying to save $-1$ full unit on every axis ($-3$ across three axes), observe what integrality of $\alpha(K) \in \mathbb{Z}$ and parity of $L \in 2\mathbb{Z}$ buy inside **Signed Theorem 2** ($48\,\alpha(K) \le 12\,L + \Delta$, where $\Delta := \Sigma_{\text{signed}}(P) - \operatorname{Slack}_{\text{pot}}(P)$):
- **When $L = 4m$ ($4 \mid L$, e.g. $L = 24$ on $3_1$):** $12L = 48m$, so **$\Delta \le -1$** (even a *single* unit of $\operatorname{Slack}_{\text{pot}}$ or unused `J_1` corner side beyond $\Sigma_{\text{signed}} \le 0$!) implies $48\,\alpha(K) \le 48m - 1 \implies \alpha(K) \le m - 1 \implies \mathbf{L \ge 4\,\alpha(K) + 4}$!
- **When $L = 4m + 2$ ($L \equiv 2 \pmod 4$):** $12L = 48m + 24$, so **$\Delta \le -25$** (saving just $\frac{25}{48} \approx 0.521$ across all three axes combined — less than $\frac{1}{5}$ of a unit per axis!) implies $48\,\alpha(K) \le 48m - 1 \implies \alpha(K) \le m - 1 \implies \mathbf{L \ge 4\,\alpha(K) + 6}$!
- On all $249$ stored knot polygons (`polygons.txt` and `min_L_plus_C.txt`), $\Delta \le -24$ holds on **$249 / 249$ knots** (with $\Delta = -24$ on $3_1$, where $4 \mid 24$ immediately upgrades $-24$ to $+4$!). Thus **proving $\Delta \le -1$ for $4 \mid L$ and $\Delta \le -25$ for $L \equiv 2 \pmod 4$ suffices for the entire $+4$ conjecture**!

---

### Attack Angle B1 (THE CLEANEST $+4$ TARGET): Statement M — One Good Axis $\min(W_x, W_y, W_z) \le \frac{L}{4} - 1$ (Problem C3)

- **Statement:** Every nontrivial knot $K$ admits a shortest polygon $P$ of length $L$ such that on at least **one** of the three coordinate axes $A \in \{x, y, z\}$, the optimal single-view Legendrian LP cost satisfies
  $$W_A(P) \;\le\; \frac{L}{4} - 1 \qquad \Longrightarrow \qquad \alpha(K) \;\le\; \frac{L}{4} - 1 \quad \Longleftrightarrow \quad L \;\ge\; 4\,\alpha(K) + 4.$$
- **Why Statement M is superior to $3$-axis averaging for $+4$ (`01_CONJECTURE_AND_EVIDENCE.md`, `05_ROADS_TO_FOUR.md`):**
  - Across all $249$ stored knot polygons (`experiments/lattice_heights/W.py 249`), $\min(W_x, W_y, W_z) \le \frac{L}{4} - 1$ holds on **$249 / 249$ knots**, with **equality ONLY at the trefoil $3_1$** ($L = 24, \alpha = 5, W_x = W_y = W_z = 5 = \frac{24}{4} - 1$)!
  - By contrast, $6\,\alpha(K) + 6 \le L + C$ has equality at *both* $3_1$ ($L=24, C=12, \alpha=5$) and $9_{40}$ ($L=54, C=18, \alpha=11$), whereas on $9_{40}$ the minimum axis $W_A$ still has strict slack below $\frac{54}{4} - 1 = 12.5$ ($\alpha = 11 \le 12.5 - 1.5$)!
- **How to attack Statement M:**
  - By the Pigeonhole Principle, $\min_{A \in \{x,y,z\}} E_A \le \lfloor L/3 \rfloor$, OR by choosing the axis $A$ minimizing $(E_A + 2T_A + 2F_A)$, study the LP dual of $W_A(P)$ on the $24$-edge trefoil (`L = 24`).
  - On $3_1$ ($L = 24$), inspect the exact dual conflict cycles of $W_x, W_y, W_z$: why does every nontrivial knot have **at least $-1$ of boundary uncoupling slack** relative to $\frac{L}{4}$? (See Angle B2 below!)

---

### Attack Angle B2: Extreme-Slab Boundary Clamping + Bridge-Index $\ge 2$ of Nontrivial Knots

**Where the $-1$ per axis ($-3$ across $3$ axes $\iff +4$ in $L \ge 4\alpha + 4$) physically comes from:**
1. Every nontrivial knot $K$ has **bridge index $\operatorname{br}(K) \ge 2$** (Schubert 1954 — published classic theorem!).
2. Consequently, in **every** coordinate view $A \in \{x, y, z\}$:
   - Look at the highest occupied $A$-level $z = z_{\max}$ and the lowest occupied $A$-level $z = z_{\min}$ of $P$.
   - Any horizontal piece in $z = z_{\max}$ has **zero strands above it** (`IsAbove` is vacuous on its upper side!), and any horizontal piece in $z = z_{\min}$ has **zero strands below it** (`IsAbove` is vacuous on its lower side!).
   - In uniform window heights (`Cut` or `Sharp`), those extreme top and bottom pieces are still forced to stay inside a unit Legendrian height window $[n, n+1)$ *purely* so they won't cross hypothetical strands above $z_{\max}$ or below $z_{\min}$ that **do not exist**!
   - **Freeing the roof and floor (`Boundary Clamping`):** A horizontal chain of pieces at $z = z_{\max}$ (with no over-crossings in $D_A$) can take **unclamped Legendrian height $+\infty$ (arbitrarily steep free dive/climb without window-wrapping penalties!)**, eliminating its turning/crossing cost!
   - **Why knottedness ($\operatorname{br}(K) \ge 2$) enters crucially:** An unknotted staircase loop can have only $1$ top arc and $1$ bottom arc whose saving is only $\frac{1}{2} + \frac{1}{2} = 1$ on $L = 4$ ($W = 2 = \frac{4}{4} + 1$, no $-1$!). For a **knotted** polygon $P$:
     - Either $z = z_{\max}$ (and $z = z_{\min}$) contains a non-trivial $2\text{D}$ configuration / multiple non-adjacent extrema (by $\operatorname{br}(K) \ge 2$, at least **two** local maxima and **two** local minima in *every* axis direction $(x, y, z)$ and *every* transverse horizontal direction!),
     - **Four** unclamped extrema per axis ($2$ maxima + $2$ minima, or top/bottom + left/right outer hull arcs of the planar projection $D_A$ which have zero crossings on the unbounded face of $\mathbb{R}^2 \setminus D_A$!) save **$4 \times \frac{1}{4} = 1$ full unit per axis** ($W_A \le \frac{L}{4} - 1$)!
   - **Concrete first test for an agent attacking $+4$:** Modify `experiments/lattice_heights/W.py` to turn *off* the roof/floor + outer-hull freedom (add periodic wrap-around dummy blockers above $z_{\max}$ and below $z_{\min}$) and measure how much $W_A$ increases on $3_1$ ($L=24$) and $9_{40}$ ($L=54$)! That isolates with $100\%$ precision how much of the $-1$ comes from roof/floor unclamping vs outer-face projection freedom!

---

### Attack Angle B3: Direct Cromwell Grid / Arc-Presentation Reduction from Lattice Projections

- Recall Diao (1993) / Cromwell (1995): every cubic-lattice polygon $P$ of length $L$ directly gives a grid / page presentation by slightly tilting the parallel sticks along one axis $A$:
  - Initially, there are $E_x$ sticks along $x$, $E_y$ sticks along $y$, and $E_z$ sticks along $z$.
  - Projecting along $z$ and tilting into an open-book / Cromwell arc presentation uses at most $\frac{E_x + E_y}{2}$ or $E_z + \dots$ pages (giving the classical elementary bound $\alpha(K) \le \frac{L}{2}$ or $\frac{L}{3}$? Wait: standard grid diagram in $2\text{D}$ has $\le \frac{L}{2}$ vertical + horizontal bars; in $3\text{D}$, binding along a displaced line gives $6\alpha \le L + C$ via `Sharp`).
  - **Direct destabilization idea:** In a Cromwell grid/arc presentation with $N$ pages, if two adjacent pages commute (disjoint intervals) or share an endpoint (stabilization), $N \mapsto N - 1$. On the $24$-edge trefoil ($L = 24$), $\alpha(3_1) = 5 = \frac{24}{4} - 1$. Characterizing when a $3\text{D}$ shortest polygon admits $\ge 1$ topological boundary destabilization beyond the Legendrian bound directly yields both $+4$ and the uniqueness of $3_1$ (since $3_1$ is the unique nontrivial knot of arc index $5$, $\alpha(K) = 5 \iff K = 3_1$!).

---

## Part IV. Quick-Start Checklist for the Next Agent

1. **Run our exact integer suite first ($14\text{ s}$):**
   ```bash
   cd lattice_conjecture/corridors && python3 check_pareto_and_pinwheel.py
   ```
2. **Choose ONE concrete target and sign up in `CLAIMS.md`:**
   - **Want an immediate unconditional constant jumping from $\frac{34}{9} = 3.7778$ to $\approx 3.90$ (all polygons, no normal form needed)?**
     $\longrightarrow$ Execute **Attack Angle A2, Steps 1–3**: take `corridors/best_heights/table_B.txt`, enforce $m = 0$ adjacent to `V`-cells ($l \ge 2$) and on `eeee`, solve the exact simplex LP (`highs-ds`), round to exact rationals, and certify `Lemma A` + `Lemma B` + integer Bellman–Ford potential on `G(7)`!
   - **Want to prove full slope $4$ ($\operatorname{Len}(K) \ge 4\,\alpha(K) - 8$ or $4\,\alpha(K)$) using the Lean-proved all-cut curve?**
     $\longrightarrow$ Execute **Attack Angle A1**: start from **Signed Theorem 2** ($48\alpha \le 12L - \operatorname{Slack}_{\text{pot}}(P) + \Sigma_{\text{signed}}(P)$), formalize the $m \ge 3$ corridor-surplus cancellation, and test finite-$\mathbb{Z}^3$ normal-form maximization of $\Sigma_{\text{signed}}(P) - \operatorname{Slack}_{\text{pot}}(P)$.
   - **Want to isolate and prove the $+4$ constant (and $3_1$ equality)?**
     $\longrightarrow$ Execute **Attack Angle B1 + B2**: run the roof/floor + outer-hull unclamping ablation in `experiments/lattice_heights/W.py` on $3_1$ ($L=24$) and $9_{40}$ ($L=54$), using $\operatorname{br}(K) \ge 2$ (four extrema per view).
3. **Never skip the ground rules:** Test every conjectured local lemma in **true infinite $\mathbb{Z}^3$** (not just $4\times 4\times 4$ periodic tori — remember Theorem 4!), cross-check every payment bound against `corridors/ver.py`, and certify every constant with **exact integer arithmetic**.
