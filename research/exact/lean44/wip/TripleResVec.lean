import Lean42.TripleRes

/-! Unfinished scratch (2 Dec 2026), kept as a record: vector classification lemmas for the
    conic case of the triple-point condition. Not used by the TopHyp proof, which closed that case
    through openness without the distinct-lines hypothesis (Open.lean, pairA_coll). wip/Branch.lean
    builds on these lemmas. -/

set_option autoImplicit false

namespace Lean42

/-- the dot product of a coefficient vector `x` with a direction `d` -/
def dot3 (x d : Pt) : ℚ := x 0 * d 0 + x 1 * d 1 + x 2 * d 2

theorem dot3_add (x w v : Pt) : dot3 x (w + v) = dot3 x w + dot3 x v := by
  unfold dot3; simp only [Pi.add_apply]; ring

theorem dot3_smul (x w : Pt) (k : ℚ) : dot3 x (k • w) = k * dot3 x w := by
  unfold dot3; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem dot3_sub (x w v : Pt) : dot3 (x - w) v = dot3 x v - dot3 w v := by
  unfold dot3; simp only [Pi.sub_apply]; ring

theorem dot3_smul_left (k : ℚ) (x d : Pt) : dot3 (k • x) d = k * dot3 x d := by
  unfold dot3; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem dot_ne_zero {a : Pt} (ha : a ≠ 0) : ∃ d0 : Pt, dot3 a d0 ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply ha
  have h0 := hc ![1, 0, 0]
  have h1 := hc ![0, 1, 0]
  have h2 := hc ![0, 0, 1]
  simp [dot3] at h0 h1 h2
  funext i
  fin_cases i <;> simp [h0, h1, h2]

/-- a linear form `a` with `a·d ·q·d = 0` for all `d` forces `q = 0` -/
theorem lem_zero_of_dot {a q : Pt} (ha : a ≠ 0) (h : ∀ d, dot3 a d * dot3 q d = 0) : q = 0 := by
  obtain ⟨d0, hd0⟩ := dot_ne_zero ha
  have hq : ∀ w, dot3 q w = 0 := by
    intro w
    by_cases hw : dot3 a w = 0
    · have h1 := h (w + d0)
      have h2 := h (w + (2:ℚ) • d0)
      simp only [dot3_add, dot3_smul, hw, zero_add] at h1 h2
      have e1 : dot3 q w + dot3 q d0 = 0 := (mul_eq_zero.1 h1).resolve_left hd0
      have e2 : dot3 q w + 2 * dot3 q d0 = 0 :=
        (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero hd0)
      linarith
    · have := h w
      exact (mul_eq_zero.1 this).resolve_left hw
  have q0 := hq ![1, 0, 0]
  have q1 := hq ![0, 1, 0]
  have q2 := hq ![0, 0, 1]
  simp [dot3] at q0 q1 q2
  funext i
  fin_cases i <;> simp [q0, q1, q2]

/-- if every `x` with `a·x = 0` has `b·x = 0`, then `b` is a multiple of `a` -/
theorem lem_par {a b : Pt} (ha : a ≠ 0) (h : ∀ x, dot3 a x = 0 → dot3 b x = 0) :
    ∃ l : ℚ, b = l • a := by
  by_cases h0 : a 0 ≠ 0
  · refine ⟨b 0 / a 0, ?_⟩
    have k1 := h ![a 1, -a 0, 0] (by simp [dot3]; ring)
    have k2 := h ![a 2, 0, -a 0] (by simp [dot3]; ring)
    simp [dot3] at k1 k2
    have e1 : b 1 = b 0 / a 0 * a 1 := by field_simp; linarith
    have e2 : b 2 = b 0 / a 0 * a 2 := by field_simp; linarith
    funext i
    fin_cases i
    · simp; field_simp
    · simp [e1]
    · simp [e2]
  · by_cases h1 : a 1 ≠ 0
    · refine ⟨b 1 / a 1, ?_⟩
      have k1 := h ![a 1, -a 0, 0] (by simp [dot3]; ring)
      have k2 := h ![0, -a 2, a 1] (by simp [dot3]; ring)
      simp [dot3] at k1 k2
      have e0 : b 0 = b 1 / a 1 * a 0 := by
        have h0' : a 0 = 0 := by simpa using h0
        field_simp; linarith
      have e2 : b 2 = b 1 / a 1 * a 2 := by field_simp; linarith
      funext i
      fin_cases i
      · simp [e0]
      · simp; field_simp
      · simp [e2]
    · have h2 : a 2 ≠ 0 := by
        intro h2
        apply ha
        have h0' : a 0 = 0 := by simpa using h0
        have h1' : a 1 = 0 := by simpa using h1
        funext i
        fin_cases i <;> simp [h0', h1', h2]
      refine ⟨b 2 / a 2, ?_⟩
      have k1 := h ![a 2, 0, -a 0] (by simp [dot3]; ring)
      have k2 := h ![0, a 2, -a 1] (by simp [dot3]; ring)
      simp [dot3] at k1 k2
      have h0' : a 0 = 0 := by simpa using h0
      have h1' : a 1 = 0 := by simpa using h1
      have e0 : b 0 = b 2 / a 2 * a 0 := by
        have hm : b 0 * a 2 = 0 := by rw [h0'] at k1; linarith
        have hb0 : b 0 = 0 := (mul_eq_zero.1 hm).resolve_right h2
        rw [hb0, h0']; ring
      have e1 : b 1 = b 2 / a 2 * a 1 := by
        have hm : b 1 * a 2 = 0 := by rw [h1'] at k2; linarith
        have hb1 : b 1 = 0 := (mul_eq_zero.1 hm).resolve_right h2
        rw [hb1, h1']; ring
      funext i
      fin_cases i
      · simp [e0]
      · simp [e1]
      · simp; field_simp

/-- **Classification.**  If `b·d · c·d = p·d · a·d` for all `d`, and `a ≠ 0`, then either `b = l a`, `p = l c`
    or `c = m a`, `p = m b`. -/
theorem classify {a b c p : Pt} (ha : a ≠ 0) (hF : ∀ d, dot3 b d * dot3 c d = dot3 p d * dot3 a d) :
    (∃ l : ℚ, b = l • a ∧ p = l • c) ∨ (∃ m : ℚ, c = m • a ∧ p = m • b) := by
  by_cases hK : ∀ x, dot3 a x = 0 → dot3 b x = 0
  · obtain ⟨l, hl⟩ := lem_par ha hK
    left
    refine ⟨l, hl, ?_⟩
    have hz : p - l • c = 0 := by
      apply lem_zero_of_dot ha
      intro d
      have h := hF d
      rw [hl, dot3_smul_left] at h
      rw [dot3_sub, dot3_smul_left]
      linear_combination -h
    exact sub_eq_zero.1 hz
  · right
    push_neg at hK
    obtain ⟨x, hx0, hx1⟩ := hK
    have hcx : dot3 c x = 0 := by
      have h := hF x
      rw [hx0, mul_zero] at h
      exact (mul_eq_zero.1 h).resolve_left hx1
    have hc : ∀ y, dot3 a y = 0 → dot3 c y = 0 := by
      intro y hy
      by_contra hcy
      have hby : dot3 b y = 0 := by
        have h := hF y
        rw [hy, mul_zero] at h
        exact (mul_eq_zero.1 h).resolve_right hcy
      have hz : dot3 a (x + y) = 0 := by rw [dot3_add, hx0, hy, add_zero]
      have key := hF (x + y)
      rw [hz, mul_zero] at key
      simp only [dot3_add, hx0, hy, hby, hcx, zero_add, add_zero] at key
      exact mul_ne_zero hx1 hcy key
    obtain ⟨m, hm⟩ := lem_par ha hc
    refine ⟨m, hm, ?_⟩
    have hz : p - m • b = 0 := by
      apply lem_zero_of_dot ha
      intro d
      have h := hF d
      rw [hm, dot3_smul_left] at h
      rw [dot3_sub, dot3_smul_left]
      linear_combination -h
    exact sub_eq_zero.1 hz

end Lean42
