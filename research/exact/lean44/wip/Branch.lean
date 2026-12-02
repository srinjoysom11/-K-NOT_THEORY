import Lean42.TripleRes
-- needs wip/TripleResVec.lean (cvec uses dot3, classify)

set_option autoImplicit false

namespace Lean42

/-- the coefficient vector `x × y` of the drawn determinant `ev3 x y` -/
def cvec (x y : Pt) : Pt := ![cr0 x y, cr1 x y, cr2 x y]

theorem comp_of_eq {x y z w : Pt} {l : ℚ} (h : cvec x y = l • cvec z w) :
    cr0 x y = l * cr0 z w ∧ cr1 x y = l * cr1 z w ∧ cr2 x y = l * cr2 z w := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [cvec] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

theorem cvec_ne_of_not_zl {x y : Pt} (h : ¬ zl x y) : cvec x y ≠ 0 := by
  intro h0
  apply h
  have c0 := congrFun h0 0
  have c1 := congrFun h0 1
  have c2 := congrFun h0 2
  simp [cvec] at c0 c1 c2
  unfold zl lin3
  simp only [cr0, cr1, cr2] at c0 c1 c2 ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

theorem quadP_lin (x y : Pt) (α β : ℚ) :
    quadP (lin3 x y).1 (lin3 x y).2.1 (lin3 x y).2.2 0 0 0 α β = ev3 x y α β := by
  rw [ev3_lin]; unfold quadP; ring

theorem hF_of_tripQ (e f g : Edge) (k0 : (tripQ e f g).1 = 0) (k1 : (tripQ e f g).2.1 = 0)
    (k2 : (tripQ e f g).2.2.1 = 0) (k3 : (tripQ e f g).2.2.2.1 = 0)
    (k4 : (tripQ e f g).2.2.2.2.1 = 0) (k5 : (tripQ e f g).2.2.2.2.2 = 0) (d : Pt) :
    dot3 (cvec (f.1 - e.1) (f.2 - f.1)) d * dot3 (cvec (e.2 - e.1) (g.2 - g.1)) d
      = dot3 (cvec (g.1 - e.1) (g.2 - g.1)) d * dot3 (cvec (e.2 - e.1) (f.2 - f.1)) d := by
  simp only [tripQ, lin3, cr0, cr1, cr2, cvec, dot3, Pi.sub_apply] at k0 k1 k2 k3 k4 k5 ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at k0 k1 k2 k3 k4 k5 ⊢
  linear_combination (d 2) ^ 2 * k0 - d 0 * d 2 * k1 - d 1 * d 2 * k2 + d 0 ^ 2 * k3
    + d 0 * d 1 * k4 + d 1 ^ 2 * k5

end Lean42
