# The Complete $(L, C)$ Envelope, Signed Pinwheel-Excess Slope-$4$ Bounds, Exposed Contacts, and $3\text{D}$ Pinwheel Rigidity

**Status: PROVED with exact finite integer computations (`corridors/check_pareto_and_pinwheel.py`, integers only, zero external libraries, $14\text{ s}$).** All geometric inputs (`Target.reduced`, `Sharp.six_alpha_le`, `Cut.open_curve`, `Polygon.sum_jointCost_le`, `Polygon.places_inj_of`, and `ChainThm`) are already formalized in `lean/lattice` from two published theorems alone (Edwards–Kirby isotopy extension; Dynnikov–Prasolov $\operatorname{TB}(K) + \operatorname{TB}(mK) = -\alpha(K)$).

---

## 1. Summary of Proved Results

Let $K$ be a nontrivial knot, and let $P$ be a shortest cubic-lattice polygon of type $K$ with length $L = \operatorname{Len}(K)$, vertex set $V(P) \subset \mathbb{Z}^3$ ($|V(P)| = L$), and $C = C(P)$ corners (more generally, any simple closed polygon $P$ of type $K$ containing neither a U-turn `a, b, -a` nor a $5$-step unit-cube word `a, b, c, -a, -b` along three distinct axes; both exclusions are proved for shortest polygons in `Shorter.lean`).

### Theorem 1 (High-Corner Slope-$4$ Bound and Complete $3$-Facet $(L, C)$ Pareto Envelope)
Every such polygon $P$ satisfies
$$24\,\alpha(K) \;\le\; 7\,L - C \qquad \Longleftrightarrow \qquad L \;\ge\; 4\,\alpha(K) - \frac{L - C}{6} \;=\; \frac{24}{7}\,\alpha(K) + \frac{1}{7}\,C.$$
Combined with Theorem 1 of the paper ($6\,\alpha(K) \le L + C$) and Lemma 6' of file 11 ($90\,\alpha(K) \le 25\,L - 2\,C$), this yields the **complete exact $3$-facet $(L, C)$ Pareto envelope** of the window-height all-cut + all-sharp method:
$$L \;\ge\; \max\!\left(\;6\,\alpha(K) - C,\;\; \frac{18}{5}\,\alpha(K) + \frac{2}{25}\,C,\;\; \frac{24}{7}\,\alpha(K) + \frac{1}{7}\,C\;\right) \;=\; \frac{34}{9}\,\alpha(K) + \Delta_{L,C}(P),$$
where $\Delta_{L,C}(P) \ge 0$ is **strictly positive whenever $C \ne \frac{10}{17}\,L$**:
- **Unconditional divisibility improvement:** Since $L$ is even and $\gcd(10, 17) = 1$, equality $C = \frac{10}{17}L$ requires $34 \mid L$. Hence $L > \frac{34}{9}\,\alpha(K)$ holds strictly for every knot with $34 \nmid \operatorname{Len}(K)$ (and on $247/249$ table polygons in `arc_index/polygons.txt`).
- **Slope $4$ at both structural extremes:** The envelope reaches $L \ge 4\,\alpha(K)$ both for $C \le \frac{1}{2}L$ (via $6\alpha \le L + C$) and at $C = L$ (via $24\alpha \le 7L - C$), and reaches slope $\ge \frac{42}{11} \approx 3.8182$ whenever $C \ge \frac{5}{7}L$ or $C \le \frac{4}{7}L$ (meeting $90\alpha \le 25L - 2C$ at the vertex $C/L = 5/7$).
- **Exact completeness ($r \in \{2, 3\}$, `WLEN` $\in \{7, 8\}$):** Fine LP sweeps over all corner weights confirm that no fourth facet exists between $C/L = 10/17$ and $C/L = 1$; the dual trade-off curve between $90\alpha \le 25L - 2C$ and $24\alpha \le 7L - C$ is a flat line segment meeting at $C/L = 5/7$.

---

### Theorem 2 & Signed Theorem 2 ($r=2$ Straight-Run Pinwheel-Excess Slope-$4$ Bounds)
Partition the $S = L - C$ straight vertices ($w_{i-1} = w_i = a$) of $P$ into three disjoint sets:
- $S_2(P)$: straight vertices in maximal straight runs of length $2$ (`x, a . a, y` with $x \ne a$ and $y \ne a$);
- $S_{\text{end}}(P)$: the two outer straight vertices of maximal straight runs of length $\ge 3$ (`x, a . a, a` or `a, a . a, y` with $x \ne a, y \ne a$);
- $S_{\text{deep}}(P)$: the $k - 3$ deep-interior straight vertices of maximal straight runs of length $k \ge 4$ (`a, a . a, a`).

For each straight vertex $v \in V(P)$ along direction $a$, let $N_\perp(v) = \{v + u : u \in \{\pm e_1, \pm e_2, \pm e_3\},\; u \perp a\}$, let $\operatorname{occ}_\perp(v) = |N_\perp(v) \cap V(P)| \in \{0,1,2,3,4\}$ be the number of $3\text{D}$ perpendicular lattice contacts of $P$ at $v$, and let $u(v) \in \{0,1,2,3,4\}$ be the number of sides of $v$ (above/below in the two views perpendicular to $a$) belonging to a costly chain of the all-cut curve. Define the **unsigned pinwheel excesses**
$$\Pi_{\text{end}}(P) := \sum_{v \in S_{\text{end}}(P)} \max\big(0,\, u(v) - 2\big), \qquad \Pi_{\text{deep}}(P) := \sum_{v \in S_{\text{deep}}(P)} \max\big(0,\, u(v) - 2\big),$$
their purely geometric lattice-contact upper bounds $\Pi_{\text{end}}^\perp(P), \Pi_{\text{deep}}^\perp(P)$ (replacing $u(v)$ by $\operatorname{occ}_\perp(v)$), and the **global signed pinwheel balance**
$$\Sigma_{\text{signed}}(P) := \sum_{v \in S_{\text{end}}(P)} \big(u(v) - 2\big) + 2 \sum_{v \in S_{\text{deep}}(P)} \big(u(v) - 2\big) - U_{\text{corner}, 16}(P) - \operatorname{Surplus}_{\text{chain}, 16}(P),$$
where $U_{\text{corner}, 16}(P) \ge 0$ is the sum of `TABLE_16` weights ($1$ on flat $1$-step jog sides `eene`, `enen`, `eneu`, `ened`; $2$ on vertical-step corner sides `eeune`, `eeunn`) over all corner cell-sides **not** used by any costly chain, and $\operatorname{Surplus}_{\text{chain}, 16}(P) = \sum_{x \text{ costly}} (\operatorname{pay}_{16}(x) - 4) \ge 0$.

Then $u(v) \le \operatorname{occ}_\perp(v)$ at every straight vertex $v$, $\operatorname{Slack}_{\text{pot}}(P) := 4L - \sum_{i=1}^L (4\,\texttt{turning4}(e_i) + F_{\text{base}, 16}(e_i)) \ge 0$, and
$$48\,\alpha(K) \;\le\; 12\,L - \operatorname{Slack}_{\text{pot}}(P) + \Sigma_{\text{signed}}(P) \;\le\; 12\,L + \Pi_{\text{end}}(P) + 2\,\Pi_{\text{deep}}(P) \;\le\; 12\,L + \Pi_{\text{end}}^\perp(P) + 2\,\Pi_{\text{deep}}^\perp(P).$$
Equivalently,
$$L \;\ge\; 4\,\alpha(K) + \frac{\operatorname{Slack}_{\text{pot}}(P) - \Sigma_{\text{signed}}(P)}{12} \;\ge\; 4\,\alpha(K) - \frac{1}{12}\,\Pi_{\text{end}}(P) - \frac{1}{6}\,\Pi_{\text{deep}}(P).$$

**Why Signed Theorem 2 is a major structural upgrade over `16_TWO_SIDES.md`:**
1. **Runs of length $2$ ($S_2$) pay identically $[0, 0, 0, 0]$; runs of length $\ge 3$ cancel globally without $\max(0, \cdot)$:**
   In `16_TWO_SIDES.md` §3b (`two_sides_avg.py`), averaging $u(v) \le 2$ over *all* straight vertices failed because runs of length $2$ (such as `eeuunneeuunn`, $L = 18$, $X = 4.5$) already sit at exact slope $4$ with zero payment reserve. Because `TABLE_16` charges $[0,0,0,0]$ on every $v \in S_2(P)$, $[1,1,1,1]$ on every $v \in S_{\text{end}}(P)$, and $[2,2,2,2]$ on every $v \in S_{\text{deep}}(P)$, **every straight vertex in $S_{\text{end}} \cup S_{\text{deep}}$ with $u(v) \in \{0, 1\}$ gives back $-1$ to $-4$ globally across $P$**, canceling closed $4$-sided pinwheels anywhere in $P$ with **no local transfer radius $R$ required**.
2. **Exact sharpness at both adversarial extremes:**
   - On the tight non-pinwheel weave `eeuunneeuunn` ($L = 18$, cost $4.5 = L/4$), $S_{\text{end}} = S_{\text{deep}} = \emptyset$, $U_{\text{corner},16} = 0$, $\operatorname{Slack}_{\text{pot}} = 0$, giving $48(4.5) = 216 \le 12(18) = 216$ with **exact equality**.
   - On the $44$-edge adversarial $3\text{D}$ pinwheel crystal (`eennwwwddeeesswwwdde` + four $6$-edge jogs, `13_SHARP_OR_CUT.md` §6, all-cut cost $\frac{34}{3}$), $S_{\text{deep}} = \emptyset$, $|S_{\text{end}}| = 8$ with $u(v) = 4$ ($\Pi_{\text{end}} = 16$), giving $\frac{12(44) + 16}{48} = \frac{544}{48} = \frac{34}{3}$ with **exact equality**.
3. **Zero-fitted-parameter slope-$4$ verification on $100\%$ of stored knots and normal-form contest packings (EXACT COMPUTATION):**
   Unlike `corridors/contest/payments.py` (which fitted $682$ $r=3$ parameters to the normal-form packings), `TABLE_16` has **$10$ hand-proved entries and zero parameters fitted to any packing**, yet $12\,L - \operatorname{Slack}_{\text{pot}}(P) + \Sigma_{\text{signed}}(P) \le 12\,L$ (slope $\ge 4$) holds on:
   - **$249 / 249$ ($100\%$)** of `arc_index/polygons.txt` (even unsigned $\Pi_{\text{end}} + 2\Pi_{\text{deep}} = 0$ on $247/249$, and $< 1$ edge on all $249/249$);
   - **$249 / 249$ ($100\%$)** of `data/min_L_plus_C.txt` (even unsigned $\Pi_{\text{end}} = \Pi_{\text{deep}} = 0$ on $249/249$);
   - **$801 / 801$ ($100\%$)** of valid normal-form packings in `corridors/contest/survivors.txt` (min slope $4.0000$, tight at `eeuunneeuunn`);
   - **$44 / 44$ ($100\%$)** of valid stuck closed-pinwheel packings in `corridors/contest/stuck_45.txt` (min slope $4.0231$, $41/44$ even without $\operatorname{Slack}_{\text{pot}}$);
   - **$6 / 6$ ($100\%$)** of valid random-start stuck closed-pinwheel packings in `corridors/contest/random_stuck_8.txt` (min slope $4.1739$, $6/6$ even without $\operatorname{Slack}_{\text{pot}}$).
4. **Parity-Integrality Amplification to $+4$ and $+6$:**
   Because $\alpha(K) \in \mathbb{Z}$ and $L \in 2\mathbb{Z}$, proving the full $+4$ conjecture $\operatorname{Len}(K) \ge 4\,\alpha(K) + 4$ via Signed Theorem 2 does **not** require $\Sigma_{\text{signed}}(P) - \operatorname{Slack}_{\text{pot}}(P) \le -144$ ($-3$ full arc-index units):
   - If $L \equiv 0 \pmod 4$ ($L = 4m$, so $12L = 48m$, e.g. $L = 24$ for $3_1$), **any** strict negativity $\Sigma_{\text{signed}}(P) - \operatorname{Slack}_{\text{pot}}(P) \le -1$ forces $48\,\alpha(K) \le 48m - 1 \implies \alpha(K) \le m - 1 \implies L \ge 4\,\alpha(K) + 4$.
   - If $L \equiv 2 \pmod 4$ ($L = 4m + 2$, so $12L = 48m + 24$), $\Sigma_{\text{signed}}(P) - \operatorname{Slack}_{\text{pot}}(P) \le -25$ (just $\frac{25}{48} \approx 0.521$ of an arc-index unit across all three views combined!) forces $48\,\alpha(K) \le 48m - 1 \implies \alpha(K) \le m - 1 \implies L \ge 4\,\alpha(K) + 6$.
   Across all $249$ stored knot polygons in both `polygons.txt` and `min_L_plus_C.txt`, $\Sigma_{\text{signed}}(P) - \operatorname{Slack}_{\text{pot}}(P) \le -24$ holds on **$249 / 249$ knots** (reaching $-24$ at $3_1$ where $L = 24 \equiv 0 \pmod 4$, already giving $\alpha(3_1) \le \lfloor 264/48 \rfloor = 5$ and $L \ge 4\alpha + 4$!).

---

### Theorem 2B ($r=3$ Deep-Run Pinwheel Bound and Unified $\frac{1}{9}\,\Pi_{\ge 3}(P)$ Bound)
Using $r = 3$ cell context (`TABLE_64`, $94$ nonzero canonical classes in units of $\frac{1}{64}$, where runs of length $2$ again pay identically $[0,0,0,0]$ and deep interior cells `eeeeee` pay only $\frac{6}{64} = \frac{3}{32}$), every spur-free, $5$-box-free polygon $P$ of type $K$ satisfies
$$96\,\alpha(K) \;\le\; 24\,L + 3\,\Pi_{\text{end}}(P) + 2\,\Pi_{\text{deep}}(P) \qquad \Longleftrightarrow \qquad L \;\ge\; 4\,\alpha(K) - \frac{1}{8}\,\Pi_{\text{end}}(P) - \frac{1}{12}\,\Pi_{\text{deep}}(P).$$
Combining Theorem 2 and Theorem 2B ($\max$ of the two bounds, and convex combination $\frac{1}{3}(\text{Theorem 2}) + \frac{2}{3}(\text{Theorem 2B})$) yields:
$$L \;\ge\; 4\,\alpha(K) - \min\!\left(\frac{1}{12}\Pi_{\text{end}}(P) + \frac{1}{6}\Pi_{\text{deep}}(P),\;\; \frac{1}{8}\Pi_{\text{end}}(P) + \frac{1}{12}\Pi_{\text{deep}}(P)\right) \;\ge\; 4\,\alpha(K) - \frac{1}{9}\,\Pi_{\ge 3}(P),$$
where $\Pi_{\ge 3}(P) := \Pi_{\text{end}}(P) + \Pi_{\text{deep}}(P)$, equivalently
$$36\,\alpha(K) \;\le\; 9\,L + \Pi_{\ge 3}(P).$$
*(Note: `16_TWO_SIDES.md` §3b observed $\frac{1}{36}$ in $\alpha$, i.e., $\frac{1}{9}$ in $4\alpha \le L$, only as a floating-point LP estimate truncated to $4$-cell chains over all straight vertices. Theorem 2B upgrades this to an unconditional pure-integer theorem covering all chains of arbitrary finite length, with $S_2(P)$ completely excluded.)*

---

### Theorem 3 (Always-Dominating Exposed-Surface Strengthening of $\frac{34}{9}\,\alpha(K)$)
Let $Q(P) = \bigcup_{v \in V(P)} (v + [-\frac{1}{2}, \frac{1}{2}]^3) \subset \mathbb{R}^3$ be the unit-cube polycube of $P$ (volume $L$, boundary surface area $\operatorname{Area}(\partial Q(P)) \ge 6\,L^{2/3}$ by Loomis–Whitney). Let
$$\mathcal{E}(P) \;:=\; 10\,E_{\text{deep}}^\perp(P) + 6\,E_{\text{end}}^\perp(P) + 9\,E_{\text{jog1}}^\perp(P) \;\ge\; 0,$$
where $E_{\text{deep}}^\perp(P) = \sum_{v \in S_{\text{deep}}(P)} (4 - \operatorname{occ}_\perp(v))$, $E_{\text{end}}^\perp(P) = \sum_{v \in S_{\text{end}}(P)} (4 - \operatorname{occ}_\perp(v))$, and $E_{\text{jog1}}^\perp(P)$ counts exposed perpendicular cube faces at flat $1$-step jog cells (`enen`, `eneu`, `ened`, `eene`). Then
$$408\,\alpha(K) + \mathcal{E}(P) \;\le\; 108\,L \qquad \Longleftrightarrow \qquad L \;\ge\; \frac{34}{9}\,\alpha(K) + \frac{1}{108}\,\mathcal{E}(P).$$

---

### Theorem 4 ($3\text{D}$ Pinwheel Dichotomy and Refutation of the Naive Local Swap Lemma in $\mathbb{Z}^3$)
In `16_TWO_SIDES.md` §7, based on $8944$ opening swaps found on periodic tori of side $4$, the following local lemma was conjectured as Step 1 of the Two-Sides proof plan:
> *Naive Local Swap Lemma (`16_TWO_SIDES.md` §7, refuted below in $\mathbb{Z}^3$):* At a $4$-sided pinwheel around $p_0 p_1 p_2 p_3$, if the $3$ sites of one planar path $(q_1, q_2, q_3)$ across $p_0$ or $p_3$ are free, then a local equal-length swap ($\le 4$ square moves) opens the pinwheel and lowers all-cut cost by $\ge \frac{3}{2}$.

**Theorem 4 (Exact $\mathbb{Z}^3$ Dichotomy & Counterexample):**
1. **Why $4$-tori deceived the search (`+2 == -2 mod 4`):** Consider a $4$-sided Chain-$0$ pinwheel around $p_0 = (-1,0,0) \to p_1 = (0,0,0) \to p_2 = (1,0,0) \to p_3 = (2,0,0)$ with clockwise jogs:
   - Jog T ($z = +1$): $(0,1,1) \to (0,0,1) \to (1,0,1) \to (1,-1,1)$;
   - Jog R ($y = +1$): $(0,1,-1) \to (0,1,0) \to (1,1,0) \to (1,1,1)$;
   - Jog B ($z = -1$): $(0,-1,-1) \to (0,0,-1) \to (1,0,-1) \to (1,1,-1)$;
   - Jog L ($y = -1$): $(0,-1,1) \to (0,-1,0) \to (1,-1,0) \to (1,-1,-1)$.
   When the $3$-site path $q_1 = (2,0,-1) \to q_2 = (2,1,-1) \to q_3 = b_{+1} + e_x$ in plane $x = 2$ is empty (where $b_{+1} \in \{(1,2,-1), (1,1,-2)\}$ is Jog B's next vertex), two unit-square moves ($\Delta L = +2$, then $\Delta L = 0$) bulge Jog B into $\{q_1, q_2, q_3\}$ and vacate $(1, 1, -1)$. However, Jog R can then fold across $(1, 1, -1)$ to recover $\Delta L = -2$ (returning to length $L$ while vacating $(0, 1, 0)$) **if and only if** Jog R contains a return $-e_x$ edge $(1, 1, -2) \to (0, 1, -2)$ at distance $2$ (or symmetrically at the other end). On every periodic torus of side $4$, $(1, 1, +2) \equiv (1, 1, -2) \pmod 4$, artificially forcing this return edge!
2. **Explicit $\ell^1$-geodesic locked pinwheel in $\mathbb{Z}^3$ (`check_pareto_and_pinwheel.py`):** In $\mathbb{Z}^3$, let the $5$-strand tangle inside $B = [-1, 2] \times [-2, 2] \times [-2, 2]$ consist of:
   - Maximal length-$3$ central run $g_0$: $(-1,-2,0)\to(-1,-1,0)\to(-1,0,0)\to(0,0,0)\to(1,0,0)\to(2,0,0)\to(2,1,0)\to(2,2,0)$ (length $7 = \|b_0 - a_0\|_1$);
   - Geodesic arm-$2$ jogs $g_1, g_2, g_3, g_4$:
     - $g_1$: $(0,2,1)\to(0,1,1)\to(0,0,1)\to(1,0,1)\to(1,-1,1)\to(1,-2,1)$ (length $5 = \|b_1 - a_1\|_1$),
     - $g_2$: $(0,-2,-1)\to(0,-1,-1)\to(0,0,-1)\to(1,0,-1)\to(1,1,-1)\to(1,2,-1)$ (length $5$),
     - $g_3$: $(0,1,-2)\to(0,1,-1)\to(0,1,0)\to(1,1,0)\to(1,1,1)\to(1,1,2)$ (length $5$),
     - $g_4$: $(0,-1,2)\to(0,-1,1)\to(0,-1,0)\to(1,-1,0)\to(1,-1,-1)\to(1,-1,-2)$ (length $5$).
   Then **$6$ of the $8$ three-site swap paths** in planes $x = -1$ and $x = 2$ are **$100\%$ empty** (and if $g_0 = (-2,0,0)\to\dots\to(3,0,0)$ in $[-2,3]\times[-2,2]^2$, **all $8$ of the $8$ swap paths are $100\%$ empty**), yet $(g_0, g_1, g_2, g_3, g_4)$ is the **unique** minimum-length realization in $\mathbb{Z}^3$ in its ambient isotopy class rel boundary (no sequence of *any* number of lattice moves of *any* intermediate length supported outside a disjoint exterior closure can open or alter a single edge of the pinwheel without strictly increasing $L$).

---

### Theorem 5 ($S^2$-Projection Baseline Barrier)
For any unit viewing vector $v = (v_1, v_2, v_3) \in S^2$, perpendicular unit lattice sticks separated by lattice distance $1$ can cross in the projection $\pi_v$ at $v$-depth gap as small as $\Delta z_v = \min_{i : v_i \ne 0} \frac{1}{|v_i|} = \frac{1}{\|v\|_\infty}$. Consequently, any uniform linear height-window rule along $v$ that avoids wrong crossings on perpendicular sticks must advance Legendrian phase at rate $\lambda_v \ge \frac{1}{2}\|v\|_\infty$ per unit of $v$-depth, incurring an octahedral-averaged vertical baseline cost per polygon edge of at least
$$c_{\text{vert}}(v) \;=\; \frac{\lambda_v}{3}\big(|v_1| + |v_2| + |v_3|\big) \;\ge\; \frac{1}{6}\,\|v\|_\infty\,\|v\|_1 \;\ge\; \frac{1}{6}\,\|v\|_2^2 \;=\; \frac{1}{6},$$
with equality **if and only if** all nonzero $|v_i|$ are equal — uniquely characterizing the **coordinate axes** $(1,0,0)$, **face diagonals** $(1,1,0)/\sqrt{2}$, and **body diagonals** $(1,1,1)/\sqrt{3}$. Every other viewing direction on $S^2$ pays a strict baseline penalty above $\frac{1}{6}$ per edge before any turning or parallel-corridor conflict cost is counted.

---

## 2. Full Written Proofs

### 2.1 Geometric & Chain Input (from `lean/lattice`)
Fix a spur-free, $5$-box-free simple closed lattice polygon $P$ (`Polygon L`) of a nontrivial knot $K$. By `Cut.open_curve` (`CutFinal.lean`) and `Polygon.sum_jointCost_le` (`Joints.lean`), summing the three coordinate views $A \in \{x, y, z\}$ gives
$$3\,\alpha(K) \;\le\; \frac{L}{2} + T(P) + \sum_{A \in \{x,y,z\}} \sum_{x \in \text{fulls}_A(P)} \operatorname{cost}(x), \qquad T(P) = \frac{\texttt{turning4}(P)}{4}.$$
By `ChainThm.cost_le_quarter` and `ChainThm.card_bad` (`ChainThm.lean`), every maximal chain $x \in \text{fulls}_A(P)$ satisfies $\operatorname{cost}(x) \le \frac{1}{4}$, and $\operatorname{cost}(x) = 0$ unless $x$ is **costly** (`WrongAllInt` holds along `P.toChain x` for some $\sigma \in \{\pm 1\}$ and $n \in \{1, 2, 3, 4\}$). By `Polygon.places_inj_of` (`PolygonBound.lean`), each side (above or below, in view $A$) of a low cell (`len <= 1`, not a reversal) belongs to **at most one** chain $x \in \text{fulls}_A(P)$.

### 2.2 Lemma (Costly-Chain Sides Force Perpendicular Lattice Contacts)
Let $c$ be any flat `H`-cell (`len c = 0`) of $P$ in view $A$ at vertex $v \in V(P)$ ($2\text{D}$ site $(x, y)$, $A$-level $z$). If the above (resp. below) side of $c$ in view $A$ belongs to a costly chain $x \in \text{fulls}_A(P)$, then $v + e_A \in V(P)$ (resp. $v - e_A \in V(P)$). In particular, $u(v) \le \operatorname{occ}_\perp(v)$ at every straight vertex $v$.

*Proof.* If $(c, d, \varepsilon) = P.\text{st}\,x\,k$ has $c$ as lower cell, `IsAbove` and `above_order` give $\operatorname{len}(d) \le 1$ over site $(x, y)$ with $\min(z_{\text{in}}(d), z_{\text{out}}(d)) \ge z + 1$. With $k_s = z$, $d_s = 0$, $k_t \in \{z_{\text{in}}(d), z_{\text{out}}(d)\}$, $d_t \in \{-1, 0, 1\}$, `ChainThm.exists_move` yields $2(k_t - z) + d_t \le 3$. For $d_t \in \{0, 1\}$ this forces $k_t = z + 1$; for $d_t = -1$, $\min(k_t, k_t - 1) \ge z + 1$ and $2(k_t - z) \le 4$ force $k_t = z + 2$, so $k_t + d_t = z + 1$. Thus $(x, y, z + 1) = v + e_A \in V(P)$. The upper-cell case is symmetric. $\square$

### 2.3 Proof of Theorem 3
In Lemma 6' of file 11 (`check_cells.py`, `WordSums.lemma6'`), $30\,\texttt{turning4}(P) + \texttt{pay120}(P) + 8\,C(P) \le 40\,L$. By Lemma 2.2, any flat `H`-cell side whose perpendicular neighbor $v \pm e_A \notin V(P)$ is empty cannot belong to a costly chain, leaving unused `PAY120` weight $10$ at `eeee` ($v \in S_{\text{deep}}$), $6$ at `eeen`/`eeeu`/`eeed` ($v \in S_{\text{end}}$), and $9$ at `enen`/`eneu`/`ened`/`eene`. Subtracting $\mathcal{E}(P)$ from $\texttt{pay120}(P)$, multiplying $3\alpha \le \frac{L}{2} + T + \sum \operatorname{cost}(x)$ by $120$, and adding $8\,(6\alpha \le L + C)$ yields $408\,\alpha(K) + \mathcal{E}(P) \le 108\,L$. $\square$

### 2.4 Proof of Theorem 1 ($24\,\alpha(K) \le 7\,L - C$)
Using `TABLE_32` (units of $\frac{1}{32}$, so $\frac{1}{4} = 8$):
`enen, eeunn: 4`; `eeee: 3`; `eeeu, eeed, eeen, eene, eneu, ened, ennw, eeune: 2`; `ueeu, enne, ennd, ennu: 1`; all others $0$.
1. **Chain coverage (`check_pareto_and_pinwheel.py`):** Every costly chain up to $9$ cells and every $9$-cell prefix ($1187$ classes, steps up and down) pays $\ge 8$, so $32 \sum_{A, x} \operatorname{cost}(x) \le F_{32}(P)$.
2. **Integer potential (`check_pareto_and_pinwheel.py`):** On all $9246$ $6$-edge states and $38574$ $7$-edge arcs, $2$ rounds of integer Bellman–Ford find $d \in \{0, 1, 2, 3, 4\}$ certifying $8\,\texttt{turning4}(P) + F_{32}(P) + 4\,C(P) \le 12\,L$.
3. Dividing by $32$ and adding $\frac{L}{2}$ gives $3\,\alpha(K) \le \frac{7}{8}L - \frac{1}{8}C(P)$, i.e. $24\,\alpha(K) \le 7\,L - C(P)$. $\square$

### 2.5 Proof of Theorem 2 and Signed Theorem 2
Using `TABLE_16` (units of $\frac{1}{16}$, so $\frac{1}{4} = 4$):
`eeee, eeunn, eeune: 2`; `eeeu, eeed, eeen, eene, enen, eneu, ened: 1`; all others $0$.
1. **Chain coverage (both by hand in file 18 draft and verified in `check_pareto_and_pinwheel.py` across all $1187$ chain classes):** Every costly chain $x$ has $\operatorname{pay}_{16}(x) := \sum_{s \in \text{places}(x)} \texttt{PAY16}(s) \ge 4$. Hence
   $$16 \sum_{A, x} \operatorname{cost}(x) \;\le\; \sum_{x \text{ costly}} 4 \;=\; \sum_{s \text{ used}} \texttt{PAY16}(s) - \operatorname{Surplus}_{\text{chain}, 16}(P).$$
2. **Exact per-vertex signed decomposition (`check_pareto_and_pinwheel.py`):**
   On every allowed $7$-edge window $e = (e_0, \dots, e_6)$ of $P$:
   - If $v \in S_2(P)$, its $4$ perpendicular sides have `PAY16` $= [0, 0, 0, 0]$, so $F_{\text{base}, 16}(e) = 0$ and its used-side sum is identically $0$.
   - If $v \in S_{\text{end}}(P)$ (say `x, a . a, a` with $x \perp a$, since `a, -a` and `-a, a` are excluded), in $\operatorname{axis}(x)$-view the cell is `ueee`/`deee` $\sim$ `eeed`/`eeeu` (paying $1$ above and $1$ below), and in the orthogonal view it is `neee`/`seee` $\sim$ `eeen` (paying $1$ above and $1$ below). Thus its $4$ sides pay **identically $[1, 1, 1, 1]$**, so $F_{\text{base}, 16}(e) = 2$ and its used-side sum is **identically $u(v) = F_{\text{base}, 16}(e) + (u(v) - 2)$**.
   - If $v \in S_{\text{deep}}(P)$, all $4$ sides are `eeee`, paying **identically $[2, 2, 2, 2]$**, so $F_{\text{base}, 16}(e) = 4$ and its used-side sum is **identically $2\,u(v) = F_{\text{base}, 16}(e) + 2\,(u(v) - 2)$**.
   - If $v$ is a corner ($e_3 \ne e_4$), $F_{\text{base}, 16}(e)$ sums `PAY16` over all sides at $v$, so its used-side sum equals $F_{\text{base}, 16}(e) - U_{\text{corner}, 16}(v)$.

   Summing over all $L$ vertices of $P$ yields the exact identity
   $$\sum_{s \text{ used}} \texttt{PAY16}(s) - \operatorname{Surplus}_{\text{chain}, 16}(P) \;=\; \sum_{i=1}^L F_{\text{base}, 16}(e_i) + \Sigma_{\text{signed}}(P).$$
3. **Integer potential (`check_pareto_and_pinwheel.py`):** $2$ rounds of integer Bellman–Ford give $d \in \{0, 1, 2\}$ certifying $\sum_{i=1}^L (4\,\texttt{turning4}(e_i) + F_{\text{base}, 16}(e_i)) = 4\,L - \operatorname{Slack}_{\text{pot}}(P)$ with $\operatorname{Slack}_{\text{pot}}(P) \ge 0$.
4. Multiplying $3\,\alpha(K) \le \frac{L}{2} + \frac{\texttt{turning4}(P)}{4} + \sum_{A, x} \operatorname{cost}(x)$ by $16$ gives $48\,\alpha(K) \le 12\,L - \operatorname{Slack}_{\text{pot}}(P) + \Sigma_{\text{signed}}(P)$. Since $u(v) - 2 \le \max(0, u(v) - 2)$ and $U_{\text{corner},16}, \operatorname{Surplus}_{\text{chain},16}, \operatorname{Slack}_{\text{pot}} \ge 0$, the unsigned and lattice-contact bounds follow immediately. $\square$

### 2.6 Proof of Theorem 2B and the Unified $\frac{1}{9}\,\Pi_{\ge 3}(P)$ Bound
Using `TABLE_64` ($r = 3$, units of $\frac{1}{64}$, so $\frac{1}{4} = 16$):
1. **Chain coverage (`check_pareto_and_pinwheel.py`):** At cutoff $6$ cells ($111$ chain classes), every complete costly chain of $< 6$ cells and every $6$-cell prefix of a costly chain of $\ge 6$ cells pays $\ge 16$ across all valid $2$-edge extensions on both ends. By non-negativity of `PAY64`, every costly chain of arbitrary finite length pays $\ge 16$, so $64 \sum_{A, x} \operatorname{cost}(x) \le \sum_{s \text{ used}} \texttt{PAY64}(s)$.
2. **Vertex bounds and potential (`check_pareto_and_pinwheel.py`):** Every $v \in S_2(P)$ has `PAY64` $= [0,0,0,0]$. Defining $F_{\text{eff}, 64}(e) = \max_{0 \le k \le 4}(\sum_{j=1}^k s_{(j)} - c \max(0, k-2))$ with $c = 6$ on $S_{\text{end}}$ and $c = 4$ on $S_{\text{deep}}$ (and $F_{\text{eff}, 64}(e) = \sum s_j$ on corners), the sum of `PAY64` over the $u(v)$ used sides at $v$ never exceeds $F_{\text{eff}, 64}(e) + 6\max(0, u(v)-2)\mathbf{1}_{S_{\text{end}}} + 4\max(0, u(v)-2)\mathbf{1}_{S_{\text{deep}}}$. On all $9246$ $6$-edge states, $2$ rounds of integer Bellman–Ford find an integer potential $d \in \{0, \dots, 16\}$ certifying $16\,\texttt{turning4}(P) + \sum_{i=1}^L F_{\text{eff}, 64}(e_i) \le 16\,L$.
3. Multiplying $3\,\alpha(K) \le \frac{L}{2} + \frac{\texttt{turning4}(P)}{4} + \sum \operatorname{cost}(x)$ by $64$ yields $192\,\alpha(K) \le 48\,L + 6\,\Pi_{\text{end}}(P) + 4\,\Pi_{\text{deep}}(P)$; dividing by $2$ gives $96\,\alpha(K) \le 24\,L + 3\,\Pi_{\text{end}}(P) + 2\,\Pi_{\text{deep}}(P)$. Adding $\frac{1}{4}$ of Theorem 2 ($12\alpha \le 3L + \frac{1}{4}\Pi_{\text{end}} + \frac{1}{2}\Pi_{\text{deep}}$) and $\frac{1}{4}$ of Theorem 2B ($24\alpha \le 6L + \frac{3}{4}\Pi_{\text{end}} + \frac{1}{2}\Pi_{\text{deep}}$) gives $36\,\alpha(K) \le 9\,L + \Pi_{\text{end}}(P) + \Pi_{\text{deep}}(P)$. $\square$

### 2.7 Proof of Theorem 4 ($3\text{D}$ Pinwheel Rigidity)
Let $(g_0, \dots, g_4)$ be the $5$-strand tangle in $B = [-1, 2] \times [-2, 2]^2$ defined in Theorem 4, and fix the $5$ pairwise-disjoint axis-aligned exterior closures $e_0, \dots, e_4 \subset \mathbb{Z}^3 \setminus B$ in `verify_pinwheel_geodesic_rigidity()`. Any ambient-isotopic modification of a polygon $P \supset g_0 \cup \dots \cup g_4$ supported in $\mathbb{R}^3 \setminus (e_0 \cup \dots \cup e_4)$ that replaces $g_0, \dots, g_4$ by lattice paths $g'_0, \dots, g'_4$ of total length $\le 27 = 7 + 5 + 5 + 5 + 5 = \sum_{i=0}^4 \|b_i - a_i\|_1$ must satisfy $\operatorname{len}(g'_i) = \|b_i - a_i\|_1$ for every $i \in \{0,\dots,4\}$. Thus each $g'_i$ is an $\ell^1$-geodesic in $\mathbb{Z}^3$ (automatically lying inside $B$), and the closed link $L' = \{g'_i \cup e_i\}_{i=0}^4$ must have the same pairwise Gauss linking numbers $\operatorname{lk}(L'_i, L'_j)$ as $L = \{g_i \cup e_i\}_{i=0}^4$:
- **By hand:** $g'_i$ ($i \in \{1,2,3,4\}$) is uniquely parameterized by the coordinate $t_i \in \{-2,-1,0,1,2\}$ of its $+e_x$ step. At $(y, z) = (+1, +1)$, $g_3$ ($x = 1$) passes in front of $g_1$ ($x = 0$); preserving $\operatorname{lk}(L'_1, L'_3)$ without vertex collision at $(0,1,1)$ or $(1,1,1)$ forces $y_1 \le 0$ and $z_3 \le 0$. At $(y, z) = (+1, -1)$, $g_2$ ($x = 1$) passes in front of $g_3$ ($x = 0$); preserving $\operatorname{lk}(L'_2, L'_3)$ forces $y_2 \le 0$ and $z_3 \ge 0$. Hence $z_3 = 0$, and by $4$-fold rotational symmetry $y_1 = y_2 = z_3 = z_4 = 0$. Then $(0,\pm 1, 0), (1,\pm 1, 0)$ are occupied by $g'_3, g'_4$ in plane $z = 0$; any geodesic $g'_0$ from $(-1,-2,0)$ to $(2,2,0)$ crossing $x \in \{-1\to 0, 0\to 1, 1\to 2\}$ at $y = +2$ or $y = -2$ alters $\operatorname{lk}(L'_0, L'_3)$ or $\operatorname{lk}(L'_0, L'_4)$ by $\pm 1$, forcing all three $+e_x$ steps of $g'_0$ to lie at $y = 0$, so $g'_0 = g_0$.
- **By exact integer check (`check_pareto_and_pinwheel.py`):** Exhaustive enumeration of all $\binom{7}{3} \times 5^4 = 21,875$ $\ell^1$-geodesic $5$-tuples confirms that $41$ are vertex-disjoint and **uniquely $1$** (`gs == base_gs`) matches the pairwise integer Gauss linking numbers. $\square$

---

## 3. Reproduction
```bash
cd lattice_conjecture/corridors && python3 check_pareto_and_pinwheel.py
```
Expected output ($14\text{ s}$, pure integers, zero external libraries):
```text
[Theorem 1 (24*alpha <= 7*L - C)] Part A PASSED: all chains up to 9 cells (and beginnings of longer ones, 1187 chains) pay >= 8
[Theorem 1 (24*alpha <= 7*L - C)] Part B PASSED: 9246 6-edge states, 38574 7-edge arcs, 2 rounds, max integer potential = 4 : CLAIM HOLDS
[Theorem 2 & Signed Thm 2 (48*alpha <= 12*L + Sigma_signed)] Part A PASSED: all chains up to 9 cells (and beginnings of longer ones, 1187 chains) pay >= 4
[Theorem 2 & Signed Thm 2 (48*alpha <= 12*L + Sigma_signed)] Part B PASSED: 9246 6-edge states, 38574 7-edge arcs, 2 rounds, max integer potential = 2 : CLAIM HOLDS
[Theorem 2B (96*alpha <= 24*L + 3*Pi_end + 2*Pi_deep)] Part A PASSED: all complete chains < 6 cells and all 6-cell prefixes (111 classes, covering all lengths >= 2) pay >= 16
[Theorem 2B (96*alpha <= 24*L + 3*Pi_end + 2*Pi_deep)] Part B PASSED: 9246 6-edge states, 38574 7-edge arcs, 2 rounds, max integer potential = 16 : CLAIM HOLDS
[Theorem 4 (3D Pinwheel Rigidity)] PASSED: 6/8 swap paths empty; out of 21875 L1-geodesic 5-tuples, 41 disjoint, uniquely 1 preserves Gauss linking : CLAIM HOLDS
```
