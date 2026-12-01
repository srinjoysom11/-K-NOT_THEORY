/-
  Lean42.Frame -- crossings of a strand with the sides of a drawn triangle, in barycentric coordinates
  (DELTA_TO_R.md, 2.3).

  Fix a projection `(α, β)` and a triangle with corners `a b c` of Q^3 whose drawing is not degenerate.  The three
  barycentric coordinates `la, lb, lc` of the drawing of a point (`LemmaH.lean`) are affine along a segment.  The sides
  of the triangle, as path edges, are `B = (a, b)` (where `lc = 0`), `L = (a, c)` (where `lb = 0`) and `R = (c, b)`
  (where `la = 0`).  A strand `(u, v)` crosses the open side `B` iff `lc` has strictly opposite signs at `u` and `v`
  and at the zero of `lc` on the strand both other coordinates are positive (`xing_B_iff`), and similarly for `L`, `R`.
  The parameter of the crossing on the strand is `lc u / (lc u - lc v)`, and on the side it is the coordinate of the
  end point of the side.
-/
import Lean42.Step
import Lean42.LemmaH

namespace Lean42

/-- the point at parameter `t` of a drawn segment -/
def dl (p q : ℚ × ℚ) (t : ℚ) : ℚ × ℚ := (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2))

theorem prj_lerp3 (α β : ℚ) (x y : Pt) (t : ℚ) : prj α β (lerp3 x y t) = dl (prj α β x) (prj α β y) t := by
  simp only [prj, dl, lerp3_apply]
  ext <;> simp only <;> ring

theorem lf_dl (p q : ℚ × ℚ) (m n : ℚ × ℚ) (t : ℚ) :
    lf p q (dl m n t) = (1 - t) * lf p q m + t * lf p q n := by
  simp only [lf, dl]; ring

/-- the parameters at which the lines of two drawn segments meet -/
def cram (p q p' q' : ℚ × ℚ) : ℚ × ℚ :=
  (((p'.1 - p.1) * (q'.2 - p'.2) - (p'.2 - p.2) * (q'.1 - p'.1)) / ((q.1 - p.1) * (q'.2 - p'.2) - (q.2 - p.2) * (q'.1 - p'.1)),
   ((p'.1 - p.1) * (q.2 - p.2) - (p'.2 - p.2) * (q.1 - p.1)) / ((q.1 - p.1) * (q'.2 - p'.2) - (q.2 - p.2) * (q'.1 - p'.1)))

theorem dl_cramer (p q p' q' : ℚ × ℚ) (hd : (q.1 - p.1) * (q'.2 - p'.2) - (q.2 - p.2) * (q'.1 - p'.1) ≠ 0) :
    dl p q (cram p q p' q').1 = dl p' q' (cram p q p' q').2 := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨p1', p2'⟩ := p'
  obtain ⟨q1', q2'⟩ := q'
  simp only [cram, dl] at hd ⊢
  set D := (q1 - p1) * (q2' - p2') - (q2 - p2) * (q1' - p1') with hD
  ext
  · simp only
    field_simp
    rw [hD]; ring
  · simp only
    field_simp
    rw [hD]; ring

theorem prms_eq_cram (a b : ℚ) (e e' : Edge) : prms a b e e' = cram (dP a b e) (dQ a b e) (dP a b e') (dQ a b e') := rfl

theorem pd_den_coord (a b : ℚ) (e e' : Edge) :
    (pd a b e e').2.2.1 = ((dQ a b e).1 - (dP a b e).1) * ((dQ a b e').2 - (dP a b e').2) -
      ((dQ a b e).2 - (dP a b e).2) * ((dQ a b e').1 - (dP a b e').1) := rfl

/-- the crossing point is on both drawn edges -/
theorem xing_point (a b : ℚ) (e e' : Edge) (x : Xing) (h : xing a b e e' = some x) :
    dl (dP a b e) (dQ a b e) x.s = dl (dP a b e') (dQ a b e') x.t := by
  rw [xing_unfold'] at h
  have hd : (pd a b e e').2.2.1 ≠ 0 := by
    intro h0; rw [if_pos h0] at h; simp at h
  rw [if_neg hd] at h
  have hc : 0 < (prms a b e e').1 ∧ (prms a b e e').1 < 1 ∧ 0 < (prms a b e e').2 ∧ (prms a b e e').2 < 1 := by
    by_contra hn; rw [if_neg hn] at h; simp at h
  rw [if_pos hc] at h
  have hx : x.s = (prms a b e e').1 ∧ x.t = (prms a b e e').2 := by
    split_ifs at h <;> (have := Option.some.inj h; subst this; exact ⟨rfl, rfl⟩)
  rw [hx.1, hx.2, prms_eq_cram]
  exact dl_cramer _ _ _ _ (by rw [← pd_den_coord]; exact hd)

/-- a crossing exists if the line of `e'` separates the end points of `e` and the two segments share a point
    interior to both -/
theorem xing_of_point (a b : ℚ) (e e' : Edge)
    (hl : lf (dP a b e') (dQ a b e') (dP a b e) * lf (dP a b e') (dQ a b e') (dQ a b e) < 0)
    (s t : ℚ) (hs : 0 < s ∧ s < 1) (ht : 0 < t ∧ t < 1)
    (hpt : dl (dP a b e) (dQ a b e) s = dl (dP a b e') (dQ a b e') t) : (xing a b e e').isSome := by
  rw [xing_isSome_iff]
  refine ⟨hl, ?_⟩
  have h0 : lf (dP a b e) (dQ a b e) (dl (dP a b e') (dQ a b e') t) = 0 := by
    rw [← hpt, lf_dl]
    simp only [lf]; ring
  rw [lf_dl] at h0
  set A := lf (dP a b e) (dQ a b e) (dP a b e') with hA
  set B := lf (dP a b e) (dQ a b e) (dQ a b e') with hB
  by_cases hA0 : A = 0
  · exfalso
    rw [hA0] at h0
    have hB0 : B = 0 := by
      have : t * B = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ht.1.ne'
      · exact h
    -- both end points of `e'` are on the line of `e`
    set P := dP a b e with hP
    set Q := dQ a b e with hQ
    set P' := dP a b e' with hP'
    set Q' := dQ a b e' with hQ'
    have hA' : (Q.1 - P.1) * (P'.2 - P.2) - (Q.2 - P.2) * (P'.1 - P.1) = 0 := hA0
    have hB' : (Q.1 - P.1) * (Q'.2 - P.2) - (Q.2 - P.2) * (Q'.1 - P.1) = 0 := hB0
    have hX : lf P' Q' P = 0 := by
      by_cases hd : Q.1 - P.1 = 0 ∧ Q.2 - P.2 = 0
      · exfalso
        have hQP : Q = P := Prod.ext (by linarith [hd.1]) (by linarith [hd.2])
        rw [hQP] at hl
        nlinarith [sq_nonneg (lf P' Q' P)]
      · have e1 : (Q.1 - P.1) * lf P' Q' P = 0 := by
          simp only [lf]
          linear_combination (P'.1 - P.1) * hB' - (Q'.1 - P.1) * hA'
        have e2 : (Q.2 - P.2) * lf P' Q' P = 0 := by
          simp only [lf]
          linear_combination (P'.2 - P.2) * hB' - (Q'.2 - P.2) * hA'
        rcases not_and_or.1 hd with h | h
        · exact (mul_eq_zero.1 e1).resolve_left h
        · exact (mul_eq_zero.1 e2).resolve_left h
    rw [hX] at hl
    simp at hl
  · have h1 : A * B * t = -((1 - t) * A ^ 2) := by linear_combination A * h0
    have h2 : 0 < (1 - t) * A ^ 2 := mul_pos (by linarith) (by positivity)
    by_contra hc
    push_neg at hc
    have := mul_nonneg hc ht.1.le
    nlinarith

/-! ## The three sides of a drawn triangle -/

section sides
variable {α β : ℚ} {a b c : Pt}

theorem lb_prj (x y : Pt) (h : prj α β x = prj α β y) : lb α β a b c x = lb α β a b c y := by
  simp only [lb, h]

theorem lc_prj (x y : Pt) (h : prj α β x = prj α β y) : lc α β a b c x = lc α β a b c y := by
  simp only [lc, h]

theorem la_prj (x y : Pt) (h : prj α β x = prj α β y) : la α β a b c x = la α β a b c y := by
  simp only [la, lb_prj (a := a) (b := b) (c := c) x y h, lc_prj (a := a) (b := b) (c := c) x y h]

theorem det2_self (u : ℚ × ℚ) : det2 u u = 0 := by unfold det2; ring

theorem lb_a : lb α β a b c a = 0 := by simp [lb, det2]
theorem lc_a : lc α β a b c a = 0 := by simp [lc, det2]
theorem la_a : la α β a b c a = 1 := by simp [la, lb_a, lc_a]
theorem lb_b (hO : Odet α β a b c ≠ 0) : lb α β a b c b = 1 := by
  unfold lb; exact div_self hO
theorem lc_b : lc α β a b c b = 0 := by unfold lc; rw [det2_self]; simp
theorem la_b (hO : Odet α β a b c ≠ 0) : la α β a b c b = 0 := by
  simp [la, lb_b hO, lc_b]
theorem lc_c (hO : Odet α β a b c ≠ 0) : lc α β a b c c = 1 := by
  unfold lc; exact div_self hO
theorem lb_c : lb α β a b c c = 0 := by unfold lb; rw [det2_self]; simp
theorem la_c (hO : Odet α β a b c ≠ 0) : la α β a b c c = 0 := by
  simp [la, lb_c, lc_c hO]

theorem lf_B (hO : Odet α β a b c ≠ 0) (x : Pt) :
    lf (prj α β a) (prj α β b) (prj α β x) = Odet α β a b c * lc α β a b c x := by
  unfold lc lf det2
  field_simp

theorem lf_L (hO : Odet α β a b c ≠ 0) (x : Pt) :
    lf (prj α β a) (prj α β c) (prj α β x) = -Odet α β a b c * lb α β a b c x := by
  unfold lb lf det2
  field_simp
  ring

theorem lf_R (hO : Odet α β a b c ≠ 0) (x : Pt) :
    lf (prj α β c) (prj α β b) (prj α β x) = -Odet α β a b c * la α β a b c x := by
  unfold la lb lc lf det2
  field_simp
  unfold Odet det2
  ring

theorem prj_side_B (hO : Odet α β a b c ≠ 0) (H : Pt) (hg : lc α β a b c H = 0) :
    prj α β H = dl (prj α β a) (prj α β b) (lb α β a b c H) := by
  have hr := recon hO H
  rw [hg] at hr
  rw [hr]
  simp only [dl]; ext <;> simp only <;> ring

theorem prj_side_L (hO : Odet α β a b c ≠ 0) (H : Pt) (hg : lb α β a b c H = 0) :
    prj α β H = dl (prj α β a) (prj α β c) (lc α β a b c H) := by
  have hr := recon hO H
  rw [hg] at hr
  rw [hr]
  simp only [dl]; ext <;> simp only <;> ring

theorem prj_side_R (hO : Odet α β a b c ≠ 0) (H : Pt) (hg : la α β a b c H = 0) :
    prj α β H = dl (prj α β c) (prj α β b) (lb α β a b c H) := by
  have hr := recon hO H
  have hc : lc α β a b c H = 1 - lb α β a b c H := by unfold la at hg; linarith
  rw [hc] at hr
  rw [hr]
  simp only [dl]; ext <;> simp only <;> ring

theorem xing_B_iff (hO : Odet α β a b c ≠ 0) (u v : Pt) :
    (xing α β (u, v) (a, b)).isSome ↔
      lc α β a b c u * lc α β a b c v < 0 ∧
      0 < la α β a b c (lerp3 u v (lc α β a b c u / (lc α β a b c u - lc α β a b c v))) ∧
      0 < lb α β a b c (lerp3 u v (lc α β a b c u / (lc α β a b c u - lc α β a b c v))) := by
  have hO2 : 0 < Odet α β a b c ^ 2 := by positivity
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    have hl := (xing_isSome_iff α β (u, v) (a, b)).1 h
    simp only [dP, dQ] at hl
    rw [lf_B hO, lf_B hO] at hl
    have hprod : lc α β a b c u * lc α β a b c v < 0 := by
      by_contra hc; push_neg at hc
      nlinarith [mul_nonneg hO2.le hc]
    obtain ⟨hs1, hs2, hs3⟩ := xing_params α β (u, v) (a, b) x hx
    simp only [dP, dQ] at hs1 hs2 hs3
    rw [lf_B hO, lf_B hO] at hs1
    have hne : lc α β a b c u - lc α β a b c v ≠ 0 := by
      intro h0
      have : lc α β a b c u = lc α β a b c v := by linarith
      rw [this] at hprod; nlinarith [sq_nonneg (lc α β a b c v)]
    have hs : x.s = lc α β a b c u / (lc α β a b c u - lc α β a b c v) := by
      rw [hs1, show Odet α β a b c * lc α β a b c u - Odet α β a b c * lc α β a b c v =
        Odet α β a b c * (lc α β a b c u - lc α β a b c v) by ring]
      rw [mul_div_mul_left _ _ hO]
    refine ⟨hprod, ?_⟩
    have hpt := xing_point α β (u, v) (a, b) x hx
    simp only [dP, dQ] at hpt
    rw [← prj_lerp3, ← prj_lerp3] at hpt
    rw [← hs]
    have e1 := la_prj (α := α) (β := β) (a := a) (b := b) (c := c) _ _ hpt
    have e2 := lb_prj (α := α) (β := β) (a := a) (b := b) (c := c) _ _ hpt
    have e1' : la α β a b c (lerp3 u v x.s) = 1 - x.t := by
      rw [e1, la_lerp, la_a, la_b hO]; ring
    have e2' : lb α β a b c (lerp3 u v x.s) = x.t := by
      rw [e2, lb_lerp, lb_a, lb_b hO]; ring
    constructor
    · rw [e1']; linarith [hs3.2.2.2]
    · rw [e2']; linarith [hs3.2.2.1]
  · rintro ⟨hprod, h1, h2⟩
    have hne : lc α β a b c u - lc α β a b c v ≠ 0 := by
      intro h0
      have : lc α β a b c u = lc α β a b c v := by linarith
      rw [this] at hprod; nlinarith [sq_nonneg (lc α β a b c v)]
    set s0 := lc α β a b c u / (lc α β a b c u - lc α β a b c v) with hs0
    set H := lerp3 u v s0 with hH
    have hsu : 0 < s0 ∧ s0 < 1 := by
      rw [hs0, unit_iff hne]; nlinarith
    have hgH : lc α β a b c H = 0 := by
      rw [hH, lc_lerp, hs0]; field_simp; ring
    have hlaH : la α β a b c H = 1 - lb α β a b c H := by unfold la; rw [hgH]; ring
    have hpt : prj α β H = dl (prj α β a) (prj α β b) (lb α β a b c H) := prj_side_B hO H hgH
    refine xing_of_point α β (u, v) (a, b) ?_ s0 (lb α β a b c H) hsu ⟨h2, by linarith⟩ ?_
    · simp only [dP, dQ]
      rw [lf_B hO, lf_B hO]
      nlinarith [mul_nonneg hO2.le (le_of_lt (neg_pos.2 hprod))]
    · simp only [dP, dQ]
      rw [← hpt, hH, prj_lerp3]



theorem xing_L_iff (hO : Odet α β a b c ≠ 0) (u v : Pt) :
    (xing α β (u, v) (a, c)).isSome ↔
      lb α β a b c u * lb α β a b c v < 0 ∧
      0 < la α β a b c (lerp3 u v (lb α β a b c u / (lb α β a b c u - lb α β a b c v))) ∧
      0 < lc α β a b c (lerp3 u v (lb α β a b c u / (lb α β a b c u - lb α β a b c v))) := by
  have hO2 : 0 < Odet α β a b c ^ 2 := by positivity
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    have hl := (xing_isSome_iff α β (u, v) (a, c)).1 h
    simp only [dP, dQ] at hl
    rw [lf_L hO, lf_L hO] at hl
    have hprod : lb α β a b c u * lb α β a b c v < 0 := by
      by_contra hc; push_neg at hc
      nlinarith [mul_nonneg hO2.le hc]
    obtain ⟨hs1, hs2, hs3⟩ := xing_params α β (u, v) (a, c) x hx
    simp only [dP, dQ] at hs1 hs2 hs3
    rw [lf_L hO, lf_L hO] at hs1
    have hne : lb α β a b c u - lb α β a b c v ≠ 0 := by
      intro h0
      have : lb α β a b c u = lb α β a b c v := by linarith
      rw [this] at hprod; nlinarith [sq_nonneg (lb α β a b c v)]
    have hs : x.s = lb α β a b c u / (lb α β a b c u - lb α β a b c v) := by
      rw [hs1, show -Odet α β a b c * lb α β a b c u - -Odet α β a b c * lb α β a b c v =
        -Odet α β a b c * (lb α β a b c u - lb α β a b c v) by ring]
      rw [mul_div_mul_left _ _ (neg_ne_zero.2 hO)]
    refine ⟨hprod, ?_⟩
    have hpt := xing_point α β (u, v) (a, c) x hx
    simp only [dP, dQ] at hpt
    rw [← prj_lerp3, ← prj_lerp3] at hpt
    rw [← hs]
    have e1 := la_prj (α := α) (β := β) (a := a) (b := b) (c := c) _ _ hpt
    have e2 := lc_prj (α := α) (β := β) (a := a) (b := b) (c := c) _ _ hpt
    have e1' : la α β a b c (lerp3 u v x.s) = 1 - x.t := by
      rw [e1, la_lerp, la_a, la_c hO]; ring
    have e2' : lc α β a b c (lerp3 u v x.s) = x.t := by
      rw [e2, lc_lerp, lc_a, lc_c hO]; ring
    constructor
    · rw [e1']; linarith [hs3.2.2.2]
    · rw [e2']; linarith [hs3.2.2.1]
  · rintro ⟨hprod, h1, h2⟩
    have hne : lb α β a b c u - lb α β a b c v ≠ 0 := by
      intro h0
      have : lb α β a b c u = lb α β a b c v := by linarith
      rw [this] at hprod; nlinarith [sq_nonneg (lb α β a b c v)]
    set s0 := lb α β a b c u / (lb α β a b c u - lb α β a b c v) with hs0
    set H := lerp3 u v s0 with hH
    have hsu : 0 < s0 ∧ s0 < 1 := by
      rw [hs0, unit_iff hne]; nlinarith
    have hgH : lb α β a b c H = 0 := by
      rw [hH, lb_lerp, hs0]; field_simp; ring
    have hlaH : la α β a b c H = 1 - lc α β a b c H := by unfold la; rw [hgH]; ring
    have hpt : prj α β H = dl (prj α β a) (prj α β c) (lc α β a b c H) := prj_side_L hO H hgH
    refine xing_of_point α β (u, v) (a, c) ?_ s0 (lc α β a b c H) hsu ⟨h2, by linarith⟩ ?_
    · simp only [dP, dQ]
      rw [lf_L hO, lf_L hO]
      nlinarith [mul_nonneg hO2.le (le_of_lt (neg_pos.2 hprod))]
    · simp only [dP, dQ]
      rw [← hpt, hH, prj_lerp3]


theorem xing_R_iff (hO : Odet α β a b c ≠ 0) (u v : Pt) :
    (xing α β (u, v) (c, b)).isSome ↔
      la α β a b c u * la α β a b c v < 0 ∧
      0 < lc α β a b c (lerp3 u v (la α β a b c u / (la α β a b c u - la α β a b c v))) ∧
      0 < lb α β a b c (lerp3 u v (la α β a b c u / (la α β a b c u - la α β a b c v))) := by
  have hO2 : 0 < Odet α β a b c ^ 2 := by positivity
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    have hl := (xing_isSome_iff α β (u, v) (c, b)).1 h
    simp only [dP, dQ] at hl
    rw [lf_R hO, lf_R hO] at hl
    have hprod : la α β a b c u * la α β a b c v < 0 := by
      by_contra hc; push_neg at hc
      nlinarith [mul_nonneg hO2.le hc]
    obtain ⟨hs1, hs2, hs3⟩ := xing_params α β (u, v) (c, b) x hx
    simp only [dP, dQ] at hs1 hs2 hs3
    rw [lf_R hO, lf_R hO] at hs1
    have hne : la α β a b c u - la α β a b c v ≠ 0 := by
      intro h0
      have : la α β a b c u = la α β a b c v := by linarith
      rw [this] at hprod; nlinarith [sq_nonneg (la α β a b c v)]
    have hs : x.s = la α β a b c u / (la α β a b c u - la α β a b c v) := by
      rw [hs1, show -Odet α β a b c * la α β a b c u - -Odet α β a b c * la α β a b c v =
        -Odet α β a b c * (la α β a b c u - la α β a b c v) by ring]
      rw [mul_div_mul_left _ _ (neg_ne_zero.2 hO)]
    refine ⟨hprod, ?_⟩
    have hpt := xing_point α β (u, v) (c, b) x hx
    simp only [dP, dQ] at hpt
    rw [← prj_lerp3, ← prj_lerp3] at hpt
    rw [← hs]
    have e1 := lc_prj (α := α) (β := β) (a := a) (b := b) (c := c) _ _ hpt
    have e2 := lb_prj (α := α) (β := β) (a := a) (b := b) (c := c) _ _ hpt
    have e1' : lc α β a b c (lerp3 u v x.s) = 1 - x.t := by
      rw [e1, lc_lerp, lc_c hO, lc_b]; ring
    have e2' : lb α β a b c (lerp3 u v x.s) = x.t := by
      rw [e2, lb_lerp, lb_c, lb_b hO]; ring
    constructor
    · rw [e1']; linarith [hs3.2.2.2]
    · rw [e2']; linarith [hs3.2.2.1]
  · rintro ⟨hprod, h1, h2⟩
    have hne : la α β a b c u - la α β a b c v ≠ 0 := by
      intro h0
      have : la α β a b c u = la α β a b c v := by linarith
      rw [this] at hprod; nlinarith [sq_nonneg (la α β a b c v)]
    set s0 := la α β a b c u / (la α β a b c u - la α β a b c v) with hs0
    set H := lerp3 u v s0 with hH
    have hsu : 0 < s0 ∧ s0 < 1 := by
      rw [hs0, unit_iff hne]; nlinarith
    have hgH : la α β a b c H = 0 := by
      rw [hH, la_lerp, hs0]; field_simp; ring
    have hlaH : lc α β a b c H = 1 - lb α β a b c H := by unfold la at hgH; linarith
    have hpt : prj α β H = dl (prj α β c) (prj α β b) (lb α β a b c H) := prj_side_R hO H hgH
    refine xing_of_point α β (u, v) (c, b) ?_ s0 (lb α β a b c H) hsu ⟨h2, by linarith⟩ ?_
    · simp only [dP, dQ]
      rw [lf_R hO, lf_R hO]
      nlinarith [mul_nonneg hO2.le (le_of_lt (neg_pos.2 hprod))]
    · simp only [dP, dQ]
      rw [← hpt, hH, prj_lerp3]



theorem xing_B_data (hO : Odet α β a b c ≠ 0) (u v : Pt) (x : Xing) (hx : xing α β (u, v) (a, b) = some x) :
    x.s = lc α β a b c u / (lc α β a b c u - lc α β a b c v) ∧
    x.t = lb α β a b c (lerp3 u v x.s) ∧ la α β a b c (lerp3 u v x.s) = 1 - x.t ∧ lc α β a b c (lerp3 u v x.s) = 0 ∧
    (0 < x.s ∧ x.s < 1 ∧ 0 < x.t ∧ x.t < 1) := by
  have hO2 : 0 < Odet α β a b c ^ 2 := by positivity
  have h : (xing α β (u, v) (a, b)).isSome := by rw [hx]; rfl
  have hl := (xing_isSome_iff α β (u, v) (a, b)).1 h
  simp only [dP, dQ] at hl
  rw [lf_B hO, lf_B hO] at hl
  have hprod : lc α β a b c u * lc α β a b c v < 0 := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg hO2.le hc]
  obtain ⟨hs1, hs2, hs3⟩ := xing_params α β (u, v) (a, b) x hx
  simp only [dP, dQ] at hs1 hs2 hs3
  rw [lf_B hO, lf_B hO] at hs1
  have hne : lc α β a b c u - lc α β a b c v ≠ 0 := by
    intro h0
    have : lc α β a b c u = lc α β a b c v := by linarith
    rw [this] at hprod; nlinarith [sq_nonneg (lc α β a b c v)]
  have hs : x.s = lc α β a b c u / (lc α β a b c u - lc α β a b c v) := by
    rw [hs1, show Odet α β a b c * lc α β a b c u - Odet α β a b c * lc α β a b c v =
      Odet α β a b c * (lc α β a b c u - lc α β a b c v) by ring]
    rw [mul_div_mul_left _ _ hO]
  have hpt := xing_point α β (u, v) (a, b) x hx
  simp only [dP, dQ] at hpt
  rw [← prj_lerp3, ← prj_lerp3] at hpt
  have e1 := la_prj (α := α) (β := β) (a := a) (b := b) (c := c) _ _ hpt
  have e2 := lb_prj (α := α) (β := β) (a := a) (b := b) (c := c) _ _ hpt
  have e3 := lc_prj (α := α) (β := β) (a := a) (b := b) (c := c) _ _ hpt
  have e1' : la α β a b c (lerp3 u v x.s) = 1 - x.t := by
    rw [e1, la_lerp, la_a, la_b hO]; ring
  have e2' : lb α β a b c (lerp3 u v x.s) = x.t := by
    rw [e2, lb_lerp, lb_a, lb_b hO]; ring
  have e3' : lc α β a b c (lerp3 u v x.s) = 0 := by
    rw [e3, lc_lerp, lc_a, lc_b]; ring
  exact ⟨hs, e2'.symm, e1', e3', hs3⟩


theorem xing_L_data (hO : Odet α β a b c ≠ 0) (u v : Pt) (x : Xing) (hx : xing α β (u, v) (a, c) = some x) :
    x.s = lb α β a b c u / (lb α β a b c u - lb α β a b c v) ∧
    x.t = lc α β a b c (lerp3 u v x.s) ∧ la α β a b c (lerp3 u v x.s) = 1 - x.t ∧ lb α β a b c (lerp3 u v x.s) = 0 ∧
    (0 < x.s ∧ x.s < 1 ∧ 0 < x.t ∧ x.t < 1) := by
  have hO2 : 0 < Odet α β a b c ^ 2 := by positivity
  have h : (xing α β (u, v) (a, c)).isSome := by rw [hx]; rfl
  have hl := (xing_isSome_iff α β (u, v) (a, c)).1 h
  simp only [dP, dQ] at hl
  rw [lf_L hO, lf_L hO] at hl
  have hprod : lb α β a b c u * lb α β a b c v < 0 := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg hO2.le hc]
  obtain ⟨hs1, hs2, hs3⟩ := xing_params α β (u, v) (a, c) x hx
  simp only [dP, dQ] at hs1 hs2 hs3
  rw [lf_L hO, lf_L hO] at hs1
  have hne : lb α β a b c u - lb α β a b c v ≠ 0 := by
    intro h0
    have : lb α β a b c u = lb α β a b c v := by linarith
    rw [this] at hprod; nlinarith [sq_nonneg (lb α β a b c v)]
  have hs : x.s = lb α β a b c u / (lb α β a b c u - lb α β a b c v) := by
    rw [hs1, show -Odet α β a b c * lb α β a b c u - -Odet α β a b c * lb α β a b c v =
      -Odet α β a b c * (lb α β a b c u - lb α β a b c v) by ring]
    rw [mul_div_mul_left _ _ (neg_ne_zero.2 hO)]
  have hpt := xing_point α β (u, v) (a, c) x hx
  simp only [dP, dQ] at hpt
  rw [← prj_lerp3, ← prj_lerp3] at hpt
  have e1 := la_prj (α := α) (β := β) (a := a) (b := b) (c := c) _ _ hpt
  have e2 := lc_prj (α := α) (β := β) (a := a) (b := b) (c := c) _ _ hpt
  have e3 := lb_prj (α := α) (β := β) (a := a) (b := b) (c := c) _ _ hpt
  have e1' : la α β a b c (lerp3 u v x.s) = 1 - x.t := by
    rw [e1, la_lerp, la_a, la_c hO]; ring
  have e2' : lc α β a b c (lerp3 u v x.s) = x.t := by
    rw [e2, lc_lerp, lc_a, lc_c hO]; ring
  have e3' : lb α β a b c (lerp3 u v x.s) = 0 := by
    rw [e3, lb_lerp, lb_a, lb_c]; ring
  exact ⟨hs, e2'.symm, e1', e3', hs3⟩

theorem xing_R_data (hO : Odet α β a b c ≠ 0) (u v : Pt) (x : Xing) (hx : xing α β (u, v) (c, b) = some x) :
    x.s = la α β a b c u / (la α β a b c u - la α β a b c v) ∧
    x.t = lb α β a b c (lerp3 u v x.s) ∧ lc α β a b c (lerp3 u v x.s) = 1 - x.t ∧ la α β a b c (lerp3 u v x.s) = 0 ∧
    (0 < x.s ∧ x.s < 1 ∧ 0 < x.t ∧ x.t < 1) := by
  have hO2 : 0 < Odet α β a b c ^ 2 := by positivity
  have h : (xing α β (u, v) (c, b)).isSome := by rw [hx]; rfl
  have hl := (xing_isSome_iff α β (u, v) (c, b)).1 h
  simp only [dP, dQ] at hl
  rw [lf_R hO, lf_R hO] at hl
  have hprod : la α β a b c u * la α β a b c v < 0 := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg hO2.le hc]
  obtain ⟨hs1, hs2, hs3⟩ := xing_params α β (u, v) (c, b) x hx
  simp only [dP, dQ] at hs1 hs2 hs3
  rw [lf_R hO, lf_R hO] at hs1
  have hne : la α β a b c u - la α β a b c v ≠ 0 := by
    intro h0
    have : la α β a b c u = la α β a b c v := by linarith
    rw [this] at hprod; nlinarith [sq_nonneg (la α β a b c v)]
  have hs : x.s = la α β a b c u / (la α β a b c u - la α β a b c v) := by
    rw [hs1, show -Odet α β a b c * la α β a b c u - -Odet α β a b c * la α β a b c v =
      -Odet α β a b c * (la α β a b c u - la α β a b c v) by ring]
    rw [mul_div_mul_left _ _ (neg_ne_zero.2 hO)]
  have hpt := xing_point α β (u, v) (c, b) x hx
  simp only [dP, dQ] at hpt
  rw [← prj_lerp3, ← prj_lerp3] at hpt
  have e1 := lc_prj (α := α) (β := β) (a := a) (b := b) (c := c) _ _ hpt
  have e2 := lb_prj (α := α) (β := β) (a := a) (b := b) (c := c) _ _ hpt
  have e3 := la_prj (α := α) (β := β) (a := a) (b := b) (c := c) _ _ hpt
  have e1' : lc α β a b c (lerp3 u v x.s) = 1 - x.t := by
    rw [e1, lc_lerp, lc_c hO, lc_b]; ring
  have e2' : lb α β a b c (lerp3 u v x.s) = x.t := by
    rw [e2, lb_lerp, lb_c, lb_b hO]; ring
  have e3' : la α β a b c (lerp3 u v x.s) = 0 := by
    rw [e3, la_lerp, la_c hO, la_b hO]; ring
  exact ⟨hs, e2'.symm, e1', e3', hs3⟩
end sides

end Lean42
