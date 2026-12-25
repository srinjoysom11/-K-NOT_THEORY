/- Closed polylines in space as links, and the isotopy of a moving polyline.

`path V` runs through the points `V m` (`m` an integer) at unit parameter speed. `iso` is the only topological step:
a family of simple closed polylines, with nonzero edges and no edge doubling back on the one before, has one
isotopy type. It uses the isotopy extension theorem of Edwards and Kirby. -/
import Lattice.Knot
import Ropelength.IsotopyDerive
import Ropelength.Turns

open Ropelength Real Set
open scoped Topology RealInnerProductSpace

namespace Lattice

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- the polyline through the points `V m` -/
noncomputable def path (V : ℤ → E) (x : ℝ) : E := V ⌊x⌋ + (x - ⌊x⌋) • (V (⌊x⌋+1) - V ⌊x⌋)

theorem path_cell (V : ℤ → E) (m : ℤ) {x : ℝ} (hx : x ∈ Icc (m:ℝ) (m+1)) :
    path V x = V m + (x - m) • (V (m+1) - V m) := by
  rcases lt_or_eq_of_le hx.2 with h | h
  · have f : ⌊x⌋ = m := Int.floor_eq_iff.2 ⟨hx.1, h⟩
    unfold path; rw [f]
  · have f : ⌊x⌋ = m+1 := by rw [h]; exact_mod_cast Int.floor_intCast (R := ℝ) (m+1)
    unfold path; rw [f, h]
    push_cast
    rw [sub_self, zero_smul, add_zero, add_sub_cancel_left, one_smul]
    abel

theorem path_int (V : ℤ → E) (m : ℤ) : path V m = V m := by
  unfold path; rw [Int.floor_intCast, sub_self, zero_smul, add_zero]

theorem mem_cell (x : ℝ) : x ∈ Icc ((⌊x⌋:ℤ):ℝ) ((⌊x⌋:ℤ)+1) := ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩

theorem path_deriv (V : ℤ → E) (m : ℤ) (x : ℝ) (hx : x ∈ Icc (m:ℝ) (m+1)) :
    HasDerivWithinAt (path V) (V (m+1) - V m) (Icc (m:ℝ) (m+1)) x := by
  have d : HasDerivAt (fun x : ℝ => V m + (x - m) • (V (m+1) - V m)) (V (m+1) - V m) x := by
    simpa using (((hasDerivAt_id x).sub_const (m:ℝ)).smul_const (V (m+1) - V m)).const_add (V m)
  exact d.hasDerivWithinAt.congr (fun y hy => path_cell V m hy) (path_cell V m hx)

/-- on a bounded stretch the polyline is a finite sum of clamped edges -/
theorem path_sum (V : ℤ → E) (M : ℤ) (K : ℕ) : ∀ x : ℝ, (M:ℝ) ≤ x → x ≤ M + K →
    path V x = V M + ∑ j ∈ Finset.range K, max 0 (min 1 (x - M - j)) • (V (M+j+1) - V (M+j)) := by
  induction K with
  | zero =>
    intro x h1 h2
    have : x = M := by simp at h2; linarith
    rw [this, path_int]; simp
  | succ K ih =>
    intro x h1 h2
    rw [Finset.sum_range_succ, ← add_assoc]
    by_cases h : x ≤ M + K
    · rw [← ih x h1 h]
      have : max 0 (min 1 (x - M - K)) = 0 := max_eq_left (min_le_of_right_le (by linarith))
      rw [this, zero_smul, add_zero]
    · push_neg at h
      have full : ∀ j ∈ Finset.range K, max 0 (min 1 (x - M - j)) • (V (M+j+1) - V (M+j))
          = max 0 (min 1 (((M:ℝ)+K) - M - j)) • (V (M+j+1) - V (M+j)) := fun j hj => by
        have : ((j:ℝ) + 1) ≤ K := by exact_mod_cast Finset.mem_range.1 hj
        rw [min_eq_left (by linarith), min_eq_left (by linarith)]
      rw [Finset.sum_congr rfl full, ← ih ((M:ℝ)+K) (by have := Nat.cast_nonneg (α := ℝ) K; linarith) le_rfl]
      have e : ((M:ℝ)+K) = ((M+K : ℤ) : ℝ) := by push_cast; ring
      have c : x ∈ Icc (((M+K : ℤ)) : ℝ) (((M+K : ℤ) : ℝ) + 1) := by
        rw [← e]; push_cast at h2; exact ⟨h.le, by linarith⟩
      rw [e, path_int, path_cell V _ c]
      have : max 0 (min 1 (x - M - K)) = x - ((M+K : ℤ) : ℝ) := by
        push_cast at h2 ⊢
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
      rw [this]

/-- a polyline that depends continuously on a time is jointly continuous -/
theorem path_cont_family {V : ℝ → ℤ → E} (c : ∀ m, Continuous fun t => V t m) :
    Continuous fun q : ℝ × ℝ => path (V q.1) q.2 := by
  rw [continuous_iff_continuousAt]
  intro q
  set M : ℤ := ⌊q.2⌋ - 1 with hM
  have a := Int.floor_le q.2
  have b := Int.lt_floor_add_one q.2
  have m : (M:ℝ) = ⌊q.2⌋ - 1 := by rw [hM]; push_cast; ring
  have near : ∀ᶠ p : ℝ × ℝ in 𝓝 q, p.2 ∈ Ioo (M:ℝ) (M+3) :=
    continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  have f : Continuous fun p : ℝ × ℝ => V p.1 M + ∑ j ∈ Finset.range 3,
      max 0 (min 1 (p.2 - M - j)) • (V p.1 (M+j+1) - V p.1 (M+j)) := by
    have cv : ∀ m, Continuous fun p : ℝ × ℝ => V p.1 m := fun m => (c m).comp continuous_fst
    refine (cv M).add (continuous_finset_sum _ fun j _ => ?_)
    exact (continuous_const.max (continuous_const.min ((continuous_snd.sub continuous_const).sub
      continuous_const))).smul ((cv _).sub (cv _))
  refine f.continuousAt.congr (near.mono fun p hp => ?_)
  exact (path_sum (V p.1) M 3 p.2 hp.1.le (by push_cast; exact hp.2.le)).symm

theorem path_cont (V : ℤ → E) : Continuous (path V) :=
  (path_cont_family (V := fun _ => V) fun _ => continuous_const).comp (Continuous.prodMk_right (0:ℝ))

theorem path_shift (V : ℤ → E) (k : ℤ) (x : ℝ) : path (fun m => V (m + k)) x = path V (x + k) := by
  unfold path
  rw [Int.floor_add_intCast, add_right_comm ⌊x⌋ k 1]
  congr 2
  push_cast; ring

theorem path_periodic (V : ℤ → E) (N : ℕ) (per : ∀ m, V (m + N) = V m) : Function.Periodic (path V) (N:ℝ) :=
  fun x => by
    have e : (fun m => V (m + (N:ℤ))) = V := funext per
    have := path_shift V (N:ℤ) x
    rw [e] at this
    exact_mod_cast this.symm
end

/-- A simple closed polyline with `N` edges in space. -/
structure Poly (N : ℕ) where
  V : ℤ → E3
  pos : 0 < N
  per : ∀ m, V (m + N) = V m
  ne : ∀ m, V (m+1) ≠ V m
  simple : ∀ s s', path V s = path V s' → ∃ k : ℤ, s' = s + k * (N:ℝ)

namespace Poly
variable {N M : ℕ} (P : Poly N)

noncomputable def link : Link where
  n := 1
  γ _ := path P.V
  ℓ _ := N
  ℓ_pos _ := Nat.cast_pos.2 P.pos
  cont _ := path_cont _
  periodic _ := path_periodic _ _ P.per
  simple i j s s' e := ⟨Subsingleton.elim i j, P.simple s s' e⟩
  pieces _ := by
    refine ⟨N, fun j => ((j:ℕ) : ℝ), fun a b ab => by simpa using ab, by simp, fun j => ?_⟩
    have e1 : ((j.castSucc : ℕ) : ℝ) = ((j:ℕ) : ℤ) := by simp
    have e2 : ((j.succ : ℕ) : ℝ) = ((j:ℕ) : ℤ) + 1 := by simp
    simp only [e1, e2]
    generalize (((j:ℕ) : ℤ)) = m
    have lt : (m:ℝ) < m + 1 := by linarith
    have d : ∀ t ∈ Icc (m:ℝ) (m+1), derivWithin (path P.V) (Icc (m:ℝ) (m+1)) t = P.V (m+1) - P.V m := fun t ht =>
      (path_deriv _ m t ht).derivWithin (uniqueDiffOn_Icc lt t ht)
    refine ⟨?_, fun t ht => by rw [d t ht]; exact sub_ne_zero.2 (P.ne m)⟩
    refine ContDiffOn.congr (f := fun t : ℝ => P.V m + (t - m) • (P.V (m+1) - P.V m)) ?_
      (fun t ht => path_cell P.V m ht)
    exact (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)).contDiffOn

/-- a change of parameter -/
theorem equiv_param (Q : Poly M) (τ : ℝ → ℝ) (c : Continuous τ) (mono : StrictMono τ)
    (per : ∀ s, τ (s + N) = τ s + M) (e : ∀ s, path P.V s = path Q.V (τ s)) : P.link.Equiv Q.link :=
  ⟨fun _ => Homeomorph.refl E3, continuous_snd, continuous_snd, rfl, Equiv.refl _,
    fun _ => ⟨τ, c, mono, per, e⟩⟩

/-- a translation -/
theorem equiv_translate (Q : Poly N) (a : E3) (e : ∀ m, Q.V m = P.V m + a) : P.link.Equiv Q.link := by
  refine ⟨fun t => Homeomorph.addRight (t • a), ?_, ?_, ?_, Equiv.refl _, fun _ => ⟨id, continuous_id,
    strictMono_id, fun _ => rfl, fun s => ?_⟩⟩
  · exact continuous_snd.add (continuous_fst.smul continuous_const)
  · exact continuous_snd.add (continuous_fst.smul continuous_const).neg
  · ext x; simp
  · change path P.V s + (1:ℝ) • a = path Q.V s
    rw [one_smul]
    unfold path
    rw [e, e, add_sub_add_right_eq_sub]; abel

/-- reparametrisation by the polyline through the numbers `σ m` -/
theorem equiv_reparam (Q : Poly M) (σ : ℤ → ℝ) (mono : StrictMono σ) (per : ∀ m, σ (m + N) = σ m + M)
    (h : ∀ m : ℤ, ∃ j : ℤ, (j:ℝ) ≤ σ m ∧ σ (m+1) ≤ j+1 ∧ P.V m = Q.V j + (σ m - j) • (Q.V (j+1) - Q.V j) ∧
      P.V (m+1) = Q.V j + (σ (m+1) - j) • (Q.V (j+1) - Q.V j)) : P.link.Equiv Q.link := by
  have val : ∀ x, ∀ m : ℤ, x ∈ Icc (m:ℝ) (m+1) → path σ x = σ m + (x - m) * (σ (m+1) - σ m) :=
    fun x m hx => by rw [path_cell σ m hx, smul_eq_mul]
  have pos : ∀ m : ℤ, 0 < σ (m+1) - σ m := fun m => sub_pos.2 (mono (by omega))
  have mem : ∀ x, path σ x ∈ Ico (σ ⌊x⌋) (σ (⌊x⌋+1)) := fun x => by
    have a := Int.floor_le x
    have b := Int.lt_floor_add_one x
    have p := pos ⌊x⌋
    rw [val x ⌊x⌋ (mem_cell x)]
    constructor <;> nlinarith
  refine P.equiv_param Q (path σ) (path_cont σ) (fun x y xy => ?_) (fun x => ?_) fun x => ?_
  · rcases lt_or_eq_of_le (Int.floor_le_floor xy.le) with l | l
    · exact lt_of_lt_of_le (mem x).2 ((mono.monotone (show ⌊x⌋+1 ≤ ⌊y⌋ by omega)).trans (mem y).1)
    · rw [val x ⌊x⌋ (mem_cell x), val y ⌊x⌋ (by rw [l]; exact mem_cell y)]
      have := pos ⌊x⌋
      nlinarith
  · have f : ⌊x + (N:ℝ)⌋ = ⌊x⌋ + N := Int.floor_add_natCast x N
    unfold path
    rw [f, per, show ⌊x⌋ + (N:ℤ) + 1 = (⌊x⌋+1) + N by ring, per]
    simp only [smul_eq_mul]; push_cast; ring
  · set m := ⌊x⌋
    have hx := mem_cell x
    obtain ⟨j, h1, h2, h3, h4⟩ := h m
    have s0 : 0 ≤ x - m := by linarith [hx.1]
    have s1 : x - m ≤ 1 := by linarith [hx.2]
    have p := pos m
    have c : path σ x ∈ Icc (j:ℝ) (j+1) := by
      rw [val x m hx]; constructor <;> nlinarith
    rw [path_cell P.V m hx, path_cell Q.V j c, val x m hx, h3, h4]
    module

/-- there is a functional that is positive on both: the two edges do not point in opposite directions -/
def Fwd (e f : E3) : Prop := ∃ l : E3, 0 < ⟪l, e⟫ ∧ 0 < ⟪l, f⟫

/-- near a point that rests, a moving polyline is a graph over one line -/
theorem loc {N : ℕ} (pos : 0 < N) (V : ℝ → ℤ → E3) (cont : ∀ m, Continuous fun t => V t m)
    (ne : ∀ t ∈ I01, ∀ m, V t (m+1) ≠ V t m)
    (fwd : ∀ t ∈ I01, ∀ m, Fwd (V t (m+1) - V t m) (V t (m+2) - V t (m+1)))
    (simple : ∀ t ∈ I01, ∀ s s', path (V t) s = path (V t) s' → ∃ k : ℤ, s' = s + k * (N:ℝ))
    (t0 : ℝ) (ht0 : t0 ∈ I01) (x0 x1 : ℝ) (le : x0 ≤ x1) (rest : ∀ w ∈ Icc x0 x1, path (V t0) w = path (V t0) x0) :
    ∃ l : E3, ∃ c > 0, ∃ δ > 0, ∀ t, |t - t0| < δ → ∀ x y, x0 - δ < x → x ≤ y → y < x1 + δ →
      c * ‖path (V t) y - path (V t) x‖ ≤ ⟪l, path (V t) y - path (V t) x⟫ := by
  -- only single points rest
  have x01 : x0 = x1 := by
    by_contra h
    have lt : x0 < x1 := lt_of_le_of_ne le h
    set z := min x1 (x0 + 1/2) with hz
    have zl : x0 < z := lt_min lt (by linarith)
    obtain ⟨k, hk⟩ := simple t0 ht0 x0 z (rest z ⟨zl.le, min_le_left _ _⟩).symm
    have n1 : (1:ℝ) ≤ N := by exact_mod_cast pos
    have zu : z ≤ x0 + 1/2 := min_le_right _ _
    have k0 : 0 < (k:ℝ) := by
      by_contra c; push_neg at c
      nlinarith
    have k1 : (k:ℝ) < 1 := by
      by_contra c; push_neg at c
      nlinarith
    have a : 0 < k := by exact_mod_cast k0
    have b : k < 1 := by exact_mod_cast k1
    omega
  subst x01
  set m : ℤ := ⌈x0⌉ - 1 with hm
  have c1 := Int.le_ceil x0
  have c2 := Int.ceil_lt_add_one x0
  have mr : (m:ℝ) = ⌈x0⌉ - 1 := by rw [hm]; push_cast; ring
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℤ → E3, e = fun t j => V t (j+1) - V t j := ⟨_, rfl⟩
  have ec : ∀ j, Continuous fun t => e t j := fun j => by rw [he]; exact (cont (j+1)).sub (cont j)
  -- the two cells around the point, and a functional for both
  obtain ⟨j2, hj2, cover⟩ : ∃ j2 : ℤ, (j2 = m ∨ j2 = m+1) ∧ ∃ δ > (0:ℝ), ∀ x y, x0 - δ < x → x ≤ y →
      y < x0 + δ → ((m:ℝ) ≤ x ∧ y ≤ j2 + 1) := by
    rcases lt_or_eq_of_le c1 with h | h
    · refine ⟨m, Or.inl rfl, min (x0 - m) (⌈x0⌉ - x0), lt_min (by linarith) (by linarith), fun x y a _ b => ?_⟩
      have := min_le_left (x0 - m) (⌈x0⌉ - x0)
      have := min_le_right (x0 - m) (⌈x0⌉ - x0)
      exact ⟨by linarith, by linarith⟩
    · refine ⟨m+1, Or.inr rfl, 1/2, by norm_num, fun x y a _ b => ?_⟩
      push_cast; exact ⟨by linarith, by linarith⟩
  obtain ⟨l, l1, l2⟩ : ∃ l : E3, 0 < ⟪l, e t0 m⟫ ∧ 0 < ⟪l, e t0 j2⟫ := by
    rcases hj2 with h | h
    · subst h
      have n0 : e t0 m ≠ 0 := by rw [he]; exact sub_ne_zero.2 (ne t0 ht0 m)
      exact ⟨e t0 m, real_inner_self_pos.2 n0, real_inner_self_pos.2 n0⟩
    · subst h
      have := fwd t0 ht0 m
      simpa only [Fwd, he, show m + 1 + 1 = m + 2 by ring] using this
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min ⟪l, e t0 m⟫ ⟪l, e t0 j2⟫ / 2 := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; exact div_pos (lt_min l1 l2) two_pos
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max ‖e t0 m‖ ‖e t0 j2‖ + 1 := ⟨_, rfl⟩
  have B0 : 0 < B := by
    rw [hB]; have := norm_nonneg (e t0 m); have := le_max_left ‖e t0 m‖ ‖e t0 j2‖; linarith
  have ev : ∀ᶠ t in 𝓝 t0, a < ⟪l, e t m⟫ ∧ a < ⟪l, e t j2⟫ ∧ ‖e t m‖ < B ∧ ‖e t j2‖ < B := by
    have ip : ∀ j, Continuous fun t => ⟪l, e t j⟫ := fun j => continuous_const.inner (ec j)
    have h1 : a < ⟪l, e t0 m⟫ := by
      have := min_le_left ⟪l, e t0 m⟫ ⟪l, e t0 j2⟫; rw [ha]; linarith [lt_min l1 l2]
    have h2 : a < ⟪l, e t0 j2⟫ := by
      have := min_le_right ⟪l, e t0 m⟫ ⟪l, e t0 j2⟫; rw [ha]; linarith [lt_min l1 l2]
    have h3 : ‖e t0 m‖ < B := by rw [hB]; linarith [le_max_left ‖e t0 m‖ ‖e t0 j2‖]
    have h4 : ‖e t0 j2‖ < B := by rw [hB]; linarith [le_max_right ‖e t0 m‖ ‖e t0 j2‖]
    exact ((ip m).continuousAt.eventually_const_lt h1).and <| ((ip j2).continuousAt.eventually_const_lt h2).and <|
      ((ec m).norm.continuousAt.eventually_lt_const h3).and ((ec j2).norm.continuousAt.eventually_lt_const h4)
  obtain ⟨δ1, δ10, h1⟩ := Metric.eventually_nhds_iff.1 ev
  obtain ⟨δ2, δ20, h2⟩ := cover
  refine ⟨l, a / B, div_pos a0 B0, min δ1 δ2, lt_min δ10 δ20, fun t td x y xl xy yu => ?_⟩
  have md := min_le_right δ1 δ2
  obtain ⟨xm, yj⟩ := h2 x y (by linarith) xy (by linarith)
  obtain ⟨p1, p2, p3, p4⟩ := h1 (y := t) (by rw [Real.dist_eq]; exact td.trans_le (min_le_left _ _))
  -- the difference is a combination of the two edges with coefficients that are not negative
  obtain ⟨u, w, u0, w0, d⟩ : ∃ u w : ℝ, 0 ≤ u ∧ 0 ≤ w ∧ path (V t) y - path (V t) x = u • e t m + w • e t j2 := by
    rcases hj2 with h | h
    · rw [h] at yj ⊢
      refine ⟨y - x, 0, by linarith, le_rfl, ?_⟩
      rw [path_cell (V t) m ⟨by linarith, yj⟩, path_cell (V t) m ⟨xm, by linarith⟩]
      simp only [he]; module
    · rw [h] at yj ⊢
      push_cast at yj
      have cell : ∀ z, (m:ℝ) ≤ z → z ≤ m+1+1 → path (V t) z - V t (m+1)
          = -(max 0 ((m:ℝ)+1 - z)) • e t m + max 0 (z - ((m:ℝ)+1)) • e t (m+1) := by
        intro z za zb
        rcases le_total z ((m:ℝ)+1) with c | c
        · rw [path_cell (V t) m ⟨za, c⟩, max_eq_right (by linarith), max_eq_left (by linarith)]
          simp only [he]; module
        · rw [path_cell (V t) (m+1) ⟨by push_cast; linarith, by push_cast; linarith⟩, max_eq_left (by linarith),
            max_eq_right (by linarith)]
          simp only [he]; push_cast; module
      refine ⟨max 0 ((m:ℝ)+1 - x) - max 0 ((m:ℝ)+1 - y), max 0 (y - ((m:ℝ)+1)) - max 0 (x - ((m:ℝ)+1)),
        sub_nonneg.2 (max_le_max le_rfl (by linarith)), sub_nonneg.2 (max_le_max le_rfl (by linarith)), ?_⟩
      have cy := cell y (by linarith) yj
      have cx := cell x xm (by linarith)
      rw [show path (V t) y - path (V t) x = (path (V t) y - V t (m+1)) - (path (V t) x - V t (m+1)) by abel,
        cy, cx]
      module
  rw [d, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have n : ‖u • e t m + w • e t j2‖ ≤ (u + w) * B := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg u0, Real.norm_of_nonneg w0, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left p3.le u0) (mul_le_mul_of_nonneg_left p4.le w0)
  have k : a * (u + w) ≤ u * ⟪l, e t m⟫ + w * ⟪l, e t j2⟫ := by
    rw [mul_add, mul_comm a u, mul_comm a w]
    exact add_le_add (mul_le_mul_of_nonneg_left p1.le u0) (mul_le_mul_of_nonneg_left p2.le w0)
  refine le_trans ?_ k
  rw [div_mul_eq_mul_div, div_le_iff₀ B0, mul_assoc]
  exact mul_le_mul_of_nonneg_left n a0.le

/-- **A moving polyline.** -/
theorem iso (IE : IsotopyExtensionThm) {N : ℕ} (P Q : Poly N) (V : ℝ → ℤ → E3) (cont : ∀ m, Continuous fun t => V t m)
    (V0 : V 0 = P.V) (V1 : V 1 = Q.V) (per : ∀ t m, V t (m + N) = V t m)
    (ne : ∀ t ∈ I01, ∀ m, V t (m+1) ≠ V t m)
    (fwd : ∀ t ∈ I01, ∀ m, Fwd (V t (m+1) - V t m) (V t (m+2) - V t (m+1)))
    (simple : ∀ t ∈ I01, ∀ s s', path (V t) s = path (V t) s' → ∃ k : ℤ, s' = s + k * (N:ℝ)) :
    P.link.Equiv Q.link := by
  set G : ℝ → Fin 1 → ℝ → E3 := fun t _ x => path (V t) x with hG
  have cn : Continuous fun q : ℝ × ℝ => path (V q.1) q.2 := path_cont_family cont
  have reg : RegularFamily (fun _ : Fin 1 => (N:ℝ)) G := by
    refine ⟨fun _ => Nat.cast_pos.2 P.pos, fun _ => cn, fun t _ => path_periodic _ _ (per t), ?_, ?_⟩
    · intro t ht i j x y e
      obtain ⟨k, hk⟩ := simple t ht x y e
      refine ⟨Subsingleton.elim i j, -k, fun w hw => ?_⟩
      have : y + ((-k : ℤ) : ℝ) * N = x := by rw [hk]; push_cast; ring
      rw [this, uIcc_self, mem_singleton_iff] at hw
      rw [hw]
    · intro t0 ht0 d _ i x0 x1 le rest
      obtain ⟨l, c, c0, δ, δ0, h⟩ := loc P.pos V cont ne fwd simple t0 ht0 x0 x1 le rest
      exact ⟨l, c, c0, δ, δ0, fun t _ _ td x y xl xy yu => h t td x y xl xy yu⟩
  have end1 : ∀ i, PieceReg (N:ℝ) (G 1 i) := fun _ => by
    refine pieceReg_of_cells fun m => Or.inr ⟨fun _ => V 1 (m+1) - V 1 m, continuousOn_const, fun x hx => ?_⟩
    exact ⟨path_deriv _ m x hx, sub_ne_zero.2 (ne 1 ⟨zero_le_one, le_rfl⟩ m)⟩
  have start : HasType P.link (fun _ : Fin 1 => (N:ℝ)) (G 0) := by
    refine ⟨P.link, ⟨fun _ => Homeomorph.refl E3, continuous_snd, continuous_snd, rfl, Equiv.refl _, fun i =>
      ⟨id, continuous_id, strictMono_id, fun _ => rfl, fun _ => rfl⟩⟩, Equiv.refl _, fun _ =>
      ⟨id, continuous_id, monotone_id, fun _ => rfl, fun x => by change path (V 0) x = path P.V x; rw [V0]⟩⟩
  obtain ⟨L, h, σ, H⟩ := isotopyExtension_of_thm IE 1 _ G reg end1 P.link start
  refine h.trans (Link.Equiv.symm ?_)
  -- the parametrisation of the end is strictly monotone
  choose τ c mono per' val using H
  have val' : ∀ i x, path Q.V x = L.γ (σ i) (τ i x) := fun i x => by rw [← V1]; exact val i x
  have strict : ∀ i, StrictMono (τ i) := fun i x y xy => by
    refine lt_of_le_of_ne (mono i xy.le) fun e => ?_
    set z := min y (x + 1/2) with hz
    have zl : x < z := lt_min xy (by linarith)
    have ez : τ i x = τ i z := le_antisymm (mono i zl.le) (e ▸ mono i (min_le_left _ _))
    obtain ⟨k, hk⟩ := Q.simple x z (by rw [val' i x, val' i z, ez])
    have n1 : (1:ℝ) ≤ N := by exact_mod_cast P.pos
    have zu : z ≤ x + 1/2 := min_le_right _ _
    have k0 : 0 < (k:ℝ) := by
      by_contra c; push_neg at c
      nlinarith
    have k1 : (k:ℝ) < 1 := by
      by_contra c; push_neg at c
      nlinarith
    have a : 0 < k := by exact_mod_cast k0
    have b : k < 1 := by exact_mod_cast k1
    omega
  exact ⟨fun _ => Homeomorph.refl E3, continuous_snd, continuous_snd, rfl, σ, fun i =>
    ⟨τ i, c i, strict i, per' i, val' i⟩⟩

end Poly
end Lattice
