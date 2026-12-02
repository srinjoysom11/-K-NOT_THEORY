/-
  Lean42.BadDir -- the bad directions of a simple polygon form a finite set of values of the parameter ε along a
  line of directions `(α, β) = (D1 + ε, D2 + k ε)` through a base direction `(D1, D2)`.

  Projection: `prj α β p = (p 0 + α p 2, p 1 + β p 2)`.  Two points project to the same drawing iff their difference is
  a multiple of `v = (-α, -β, 1)`.  For 3D vectors `x, y` put `x × y` for the cross product and
  `ev3 x y α β = (x × y) · v`.  The drawn determinant of the drawn vectors of `x` and `y` is exactly `ev3 x y α β`
  (`det_dv`), so it is affine in (α, β): along the line it is affine in ε.  An affine function of ε that is not
  identically zero has at most one root, which is an explicit rational `A / S`.  So each failure of a genericity
  condition forces `ε` to be one of finitely many explicit values, collected in a `Finset`.

  The slope `k` is chosen once for all polygons (`exists_k`), so that the slope `S = cr0 + k cr1` vanishes only when
  `cr1 = 0`; then the constant `cr2` decides.
-/
import Lean42.GenDef
import Lean42.Meet
import Lean42.FanGen

set_option autoImplicit false

namespace Lean42

open Classical

/-! ## 1. Algebra -/

/-- `c0 + c1 x + c2 x² = 0` at three distinct points forces all coefficients to vanish (Vandermonde). -/
theorem quad_roots (c0 c1 c2 x y z : ℚ) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx : c0 + c1 * x + c2 * x ^ 2 = 0) (hy : c0 + c1 * y + c2 * y ^ 2 = 0)
    (hz : c0 + c1 * z + c2 * z ^ 2 = 0) : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have h1 : (x - y) * (c1 + c2 * (x + y)) = 0 := by linear_combination hx - hy
  have h2 : (y - z) * (c1 + c2 * (y + z)) = 0 := by linear_combination hy - hz
  have h3 : c1 + c2 * (x + y) = 0 := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hxy)
  have h4 : c1 + c2 * (y + z) = 0 := (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hyz)
  have h5 : c2 * (x - z) = 0 := by linear_combination h3 - h4
  have hc2 : c2 = 0 := (mul_eq_zero.1 h5).resolve_right (sub_ne_zero.2 hxz)
  have hc1 : c1 = 0 := by rw [hc2] at h3; linarith
  have hc0 : c0 = 0 := by rw [hc1, hc2] at hx; linarith
  exact ⟨hc0, hc1, hc2⟩

/-- An affine function `A - ε S` with `S ≠ 0` vanishes only at `ε = A / S`. -/
theorem affine_ne (A S ε : ℚ) (hS : S ≠ 0) (hε : ε ≠ A / S) : A - ε * S ≠ 0 := by
  intro h
  apply hε
  rw [eq_div_iff hS]
  linarith

/-! ## 2. Cross products and the drawn determinant -/

/-- components of the cross product `x × y` -/
def cr0 (x y : Pt) : ℚ := x 1 * y 2 - x 2 * y 1
def cr1 (x y : Pt) : ℚ := x 2 * y 0 - x 0 * y 2
def cr2 (x y : Pt) : ℚ := x 0 * y 1 - x 1 * y 0

/-- `ev3 x y α β = (x × y) · (-α, -β, 1)`: the drawn determinant of the drawn vectors of `x` and `y` -/
def ev3 (x y : Pt) (α β : ℚ) : ℚ := cr2 x y - α * cr0 x y - β * cr1 x y

/-- the drawn vector of a 3D vector `x` for the direction `(α, β)` -/
def dv (α β : ℚ) (x : Pt) : ℚ × ℚ := (x 0 + α * x 2, x 1 + β * x 2)

/-- the determinant of two drawn vectors -/
def ddet (u v : ℚ × ℚ) : ℚ := u.1 * v.2 - u.2 * v.1

theorem det_dv (α β : ℚ) (x y : Pt) : ddet (dv α β x) (dv α β y) = ev3 x y α β := by
  simp only [ddet, dv, ev3, cr0, cr1, cr2]
  ring

/-- the drawing of a difference of two points is the drawn vector of the difference -/
theorem prj_sub (α β : ℚ) (p q : Pt) : prj α β q - prj α β p = dv α β (q - p) := by
  refine Prod.ext ?_ ?_ <;> simp [prj, dv] <;> ring

/-- the drawn point of a point of a segment, in coordinates -/
theorem dpt_coords (α β : ℚ) (e : Edge) (s : ℚ) :
    dpt α β e s = ((e.1 0 + s * (e.2 0 - e.1 0)) + α * (e.1 2 + s * (e.2 2 - e.1 2)),
      (e.1 1 + s * (e.2 1 - e.1 1)) + β * (e.1 2 + s * (e.2 2 - e.1 2))) := by
  ext
  · simp only [dpt, dl, prj]
    ring
  · simp only [dpt, dl, prj]
    ring

/-- the drawn point `e.1 + s (e.2 - e.1)` of a 3D point -/
theorem zpt_eq (e : Edge) (s : ℚ) : zpt e s = e.1 2 + s * (e.2 2 - e.1 2) := rfl

/-! ## 3. The line of directions -/

/-- along the line `(D1 + ε, D2 + k ε)` the determinant `ev3` is affine in `ε` -/
theorem ev3_line (x y : Pt) (D1 D2 k ε : ℚ) :
    ev3 x y (D1 + ε) (D2 + k * ε) = ev3 x y D1 D2 - ε * (cr0 x y + k * cr1 x y) := by
  unfold ev3
  ring

/-- the slope `k` is chosen so that a slope `cr0 + k cr1` vanishes only when `cr1` does (hence `cr0` too) -/
theorem exists_k (V : Finset Pt) : ∃ k : ℚ, ∀ x ∈ V, ∀ y ∈ V, cr0 x y + k * cr1 x y = 0 → cr1 x y = 0 := by
  haveI : Infinite ℚ := Infinite.of_injective (fun n : ℕ => (n : ℚ)) Nat.cast_injective
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset
    ((V ×ˢ V).image fun p : Pt × Pt => -(cr0 p.1 p.2) / cr1 p.1 p.2)
  refine ⟨k, fun x hx y hy h => ?_⟩
  by_contra hne
  apply hk
  rw [Finset.mem_image]
  refine ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, ?_⟩
  show -(cr0 x y) / cr1 x y = k
  rw [div_eq_iff hne]
  linarith

/-! ## 4. Vertices and the vertex condition GVert -/

/-- the edge endpoints are distinct for a simple polygon -/
theorem edge_ne {L : List Pt} (hS : Simple L) {e : Edge} (he : e ∈ edges L) : e.1 ≠ e.2 := by
  obtain ⟨hlen, hnd, -⟩ := hS
  rw [edges_eq_zip, List.mem_iff_getElem] at he
  obtain ⟨i, hi, rfl⟩ := he
  intro h
  simp only [List.getElem_zip, List.getElem_rotate] at h
  have hi' : i < L.length := by simpa [List.length_zip, List.length_rotate] using hi
  have key := (List.Nodup.getElem_inj_iff hnd).1 h
  rcases Nat.lt_or_ge (i + 1) L.length with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at key
    omega
  · have h2 : i + 1 = L.length := by omega
    rw [h2, Nat.mod_self] at key
    omega

/-! ## 4. The vertex condition GVert -/

/-- the value of `ε` at which the edge `e` is drawn as a point on the line `(D1 + ε, D2 + k ε)` -/
def vroot (D1 : ℚ) (e : Edge) : ℚ := -((e.2 0 - e.1 0) / (e.2 2 - e.1 2)) - D1

/-- an edge with distinct ends is drawn as a segment off the root `vroot` -/
theorem gvert_of_ne (D1 D2 k : ℚ) (e : Edge) (he : e.1 ≠ e.2) (ε : ℚ) (hε : ε ≠ vroot D1 e) :
    prj (D1 + ε) (D2 + k * ε) e.1 ≠ prj (D1 + ε) (D2 + k * ε) e.2 := by
  intro h
  simp only [prj, Prod.mk.injEq] at h
  obtain ⟨h0, h1⟩ := h
  by_cases hd : e.2 2 - e.1 2 = 0
  · apply he
    have hz : e.2 2 = e.1 2 := by linarith
    have hx0 : e.1 0 = e.2 0 := by rw [hz] at h0; linarith
    have hx1 : e.1 1 = e.2 1 := by rw [hz] at h1; linarith
    funext i
    fin_cases i
    · show e.1 0 = e.2 0
      exact hx0
    · show e.1 1 = e.2 1
      exact hx1
    · show e.1 2 = e.2 2
      exact hz.symm
  · apply hε
    have key : (D1 + ε) * (e.2 2 - e.1 2) = e.1 0 - e.2 0 := by linear_combination (-1 : ℚ) * h0
    have hα : D1 + ε = (e.1 0 - e.2 0) / (e.2 2 - e.1 2) := by
      rw [eq_div_iff hd]
      exact key
    have hr : (e.1 0 - e.2 0) / (e.2 2 - e.1 2) = -((e.2 0 - e.1 0) / (e.2 2 - e.1 2)) := by ring
    unfold vroot
    linarith [hα, hr]

/-- the finite set of bad values of `ε` for the vertex condition -/
def vertB (D1 : ℚ) (es : List Edge) : Finset ℚ := (es.map (vroot D1)).toFinset

theorem gvert_fin (D1 D2 k : ℚ) (es : List Edge) (hne : ∀ e ∈ es, e.1 ≠ e.2) (ε : ℚ)
    (hε : ε ∉ vertB D1 es) : ∀ e ∈ es, prj (D1 + ε) (D2 + k * ε) e.1 ≠ prj (D1 + ε) (D2 + k * ε) e.2 := by
  intro e he
  apply gvert_of_ne D1 D2 k e (hne e he) ε
  intro h
  apply hε
  unfold vertB
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨e, he, h.symm⟩

/-! ## 5. The height condition of Reg holds in every direction -/

theorem hgt_of_simple (α β : ℚ) (L : List Pt) (hS : Simple L) :
    ∀ e ∈ edges L, ∀ e' ∈ edges L, nonAdj e e' = true → ∀ s t : ℚ, 0 < s → s < 1 → 0 < t → t < 1 →
      dpt α β e s = dpt α β e' t → zpt e s ≠ zpt e' t := by
  intro e he e' he' hadj s t hs0 hs1 ht0 ht1 hd hz
  have hne : e ≠ e' := by
    simp only [nonAdj, decide_eq_true_eq] at hadj
    exact hadj.1
  have hpo := hS.2.2 e he e' he' hne
  have he1 := edge_ne hS he
  obtain ⟨i, hi⟩ : ∃ i, e.1 i ≠ e.2 i := by
    by_contra hc
    push_neg at hc
    exact he1 (funext hc)
  have hc := dpt_coords α β e s
  have hc' := dpt_coords α β e' t
  have E := hd
  rw [hc, hc'] at E
  have E0 : e.1 0 + s * (e.2 0 - e.1 0) + α * (e.1 2 + s * (e.2 2 - e.1 2)) =
      e'.1 0 + t * (e'.2 0 - e'.1 0) + α * (e'.1 2 + t * (e'.2 2 - e'.1 2)) := congrArg Prod.fst E
  have E1 : e.1 1 + s * (e.2 1 - e.1 1) + β * (e.1 2 + s * (e.2 2 - e.1 2)) =
      e'.1 1 + t * (e'.2 1 - e'.1 1) + β * (e'.1 2 + t * (e'.2 2 - e'.1 2)) := congrArg Prod.snd E
  have hz' : e.1 2 + s * (e.2 2 - e.1 2) = e'.1 2 + t * (e'.2 2 - e'.1 2) := hz
  obtain ⟨x, hxd⟩ : ∃ x : Pt, x = e.1 + s • (e.2 - e.1) := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y : Pt, y = e'.1 + t • (e'.2 - e'.1) := ⟨_, rfl⟩
  have hxy : x = y := by
    funext j
    fin_cases j
    · show x 0 = y 0
      rw [hxd, hyd]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination E0 - α * hz'
    · show x 1 = y 1
      rw [hxd, hyd]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination E1 - β * hz'
    · show x 2 = y 2
      rw [hxd, hyd]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination hz'
  have hx : x ∈ seg e.1 e.2 := by
    rw [hxd]; exact mem_seg.2 ⟨s, hs0.le, hs1.le, rfl⟩
  have hy : x ∈ seg e'.1 e'.2 := by
    rw [hxy, hyd]; exact mem_seg.2 ⟨t, ht0.le, ht1.le, rfl⟩
  obtain ⟨h1, -⟩ := hpo x hx hy
  rcases h1 with h1 | h1
  · have h3 := congrFun h1 i
    rw [hxd] at h3
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h3
    have : s * (e.2 i - e.1 i) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact hi (by linarith)
  · have h3 := congrFun h1 i
    rw [hxd] at h3
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h3
    have : (s - 1) * (e.2 i - e.1 i) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact hi (by linarith)

/-! ## 6. The adjacency condition GAdj -/

theorem exists_coord_ne {a b : Pt} (h : a ≠ b) : ∃ i, a i ≠ b i := by
  by_contra hc
  push_neg at hc
  exact h (funext hc)

/-- a segment cannot have its two ends exchanged: the edges `(a, b)` and `(b, a)` are not allowed -/
theorem no_two_cycle {a b : Pt} (hab : a ≠ b) (hpo : PairOK (a, b) (b, a)) : False := by
  have hm1 : a + (1 / 2 : ℚ) • (b - a) ∈ seg a b := mem_seg.2 ⟨1 / 2, by norm_num, by norm_num, rfl⟩
  have hm2 : a + (1 / 2 : ℚ) • (b - a) ∈ seg b a := by
    refine mem_seg.2 ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  obtain ⟨h1, -⟩ := hpo _ hm1 hm2
  obtain ⟨i, hi⟩ := exists_coord_ne hab
  rcases h1 with h1 | h1 <;>
  · have h3 := congrFun h1 i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h3
    exact hi (by linarith)

/-- the algebra of a collinear triple: if the drawn points of two drawn vectors are equal with `W = 0` -/
theorem alg_core (δ0 δ1 δ2 W0 W1 W2 α β : ℚ) (hX : δ0 + α * δ2 ≠ 0 ∨ δ1 + β * δ2 ≠ 0)
    (hW0 : W0 + α * W2 = 0) (hW1 : W1 + β * W2 = 0)
    (c1 : δ1 * W2 - δ2 * W1 = 0) (c2 : δ2 * W0 - δ0 * W2 = 0) : W0 = 0 ∧ W1 = 0 ∧ W2 = 0 := by
  have k0 : W2 * (δ0 + α * δ2) = 0 := by linear_combination (-1 : ℚ) * c2 + δ2 * hW0
  have k1 : W2 * (δ1 + β * δ2) = 0 := by linear_combination c1 + δ2 * hW1
  have hW2 : W2 = 0 := by
    rcases hX with h | h
    · exact (mul_eq_zero.1 k0).resolve_right h
    · exact (mul_eq_zero.1 k1).resolve_right h
  subst hW2
  refine ⟨?_, ?_, rfl⟩
  · linarith
  · linarith

/-- two drawn points of a non-degenerate pair of drawn vectors: the algebra of the adjacency condition -/
theorem alg_adj (δ0 δ1 δ2 γ0 γ1 γ2 α β s t : ℚ)
    (E0 : (s - 1) * (δ0 + α * δ2) - t * (γ0 + α * γ2) = 0)
    (E1 : (s - 1) * (δ1 + β * δ2) - t * (γ1 + β * γ2) = 0)
    (hdet : (δ0 * γ1 - δ1 * γ0) - α * (δ1 * γ2 - δ2 * γ1) - β * (δ2 * γ0 - δ0 * γ2) ≠ 0) :
    s = 1 ∧ t = 0 := by
  have key : (s - 1) * ((δ0 * γ1 - δ1 * γ0) - α * (δ1 * γ2 - δ2 * γ1) - β * (δ2 * γ0 - δ0 * γ2)) = 0 := by
    linear_combination (γ1 + β * γ2) * E0 - (γ0 + α * γ2) * E1
  have hs : s = 1 := by
    have := (mul_eq_zero.1 key).resolve_right hdet
    linarith
  subst hs
  have hY0 : t * (γ0 + α * γ2) = 0 := by linear_combination (-1 : ℚ) * E0
  have hY1 : t * (γ1 + β * γ2) = 0 := by linear_combination (-1 : ℚ) * E1
  refine ⟨rfl, ?_⟩
  by_contra hte
  apply hdet
  have hY0' := (mul_eq_zero.1 hY0).resolve_left hte
  have hY1' := (mul_eq_zero.1 hY1).resolve_left hte
  linear_combination (δ0 + α * δ2) * hY1' - (δ1 + β * δ2) * hY0'

/-- the collinear case: the three points `a, b, c` lie on one line in space -/
theorem adj_n0 (α β : ℚ) (a b c : Pt) (hab : a ≠ b) (hbc : b ≠ c)
    (hV : (b 0 - a 0) + α * (b 2 - a 2) ≠ 0 ∨ (b 1 - a 1) + β * (b 2 - a 2) ≠ 0)
    (hcr0 : (b 1 - a 1) * (c 2 - b 2) - (b 2 - a 2) * (c 1 - b 1) = 0)
    (hcr1 : (b 2 - a 2) * (c 0 - b 0) - (b 0 - a 0) * (c 2 - b 2) = 0)
    (hpo : PairOK (a, b) (b, c)) (s t : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : a 0 + s * (b 0 - a 0) + α * (a 2 + s * (b 2 - a 2)) =
      b 0 + t * (c 0 - b 0) + α * (b 2 + t * (c 2 - b 2)))
    (h1 : a 1 + s * (b 1 - a 1) + β * (a 2 + s * (b 2 - a 2)) =
      b 1 + t * (c 1 - b 1) + β * (b 2 + t * (c 2 - b 2))) :
    s = 1 ∧ t = 0 := by
  have hW0 : ((s - 1) * (b 0 - a 0) - t * (c 0 - b 0)) + α * ((s - 1) * (b 2 - a 2) - t * (c 2 - b 2)) = 0 := by
    linear_combination h0
  have hW1 : ((s - 1) * (b 1 - a 1) - t * (c 1 - b 1)) + β * ((s - 1) * (b 2 - a 2) - t * (c 2 - b 2)) = 0 := by
    linear_combination h1
  have c1 : (b 1 - a 1) * ((s - 1) * (b 2 - a 2) - t * (c 2 - b 2)) -
      (b 2 - a 2) * ((s - 1) * (b 1 - a 1) - t * (c 1 - b 1)) = 0 := by
    linear_combination (-t) * hcr0
  have c2 : (b 2 - a 2) * ((s - 1) * (b 0 - a 0) - t * (c 0 - b 0)) -
      (b 0 - a 0) * ((s - 1) * (b 2 - a 2) - t * (c 2 - b 2)) = 0 := by
    linear_combination (-t) * hcr1
  obtain ⟨w0, w1, w2⟩ := alg_core (b 0 - a 0) (b 1 - a 1) (b 2 - a 2) _ _ _ α β hV hW0 hW1 c1 c2
  have hall : ∀ j : Fin 3, (s - 1) * (b j - a j) - t * (c j - b j) = 0 := by
    intro j
    fin_cases j
    · exact w0
    · exact w1
    · exact w2
  have hxy : a + s • (b - a) = b + t • (c - b) := by
    funext j
    have hj := hall j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination hj
  have hx : a + s • (b - a) ∈ seg a b := mem_seg.2 ⟨s, hs0, hs1, rfl⟩
  have hy : a + s • (b - a) ∈ seg b c := by
    rw [hxy]
    exact mem_seg.2 ⟨t, ht0, ht1, rfl⟩
  obtain ⟨h1', h2'⟩ := hpo _ hx hy
  have hxb : a + s • (b - a) = b := by
    rcases h1' with h1' | h1'
    · rcases h2' with h2' | h2'
      · exact absurd (h1'.symm.trans h2') hab
      · exfalso
        have hac : a = c := h1'.symm.trans h2'
        rw [← hac] at hpo
        exact no_two_cycle hab hpo
    · exact h1'
  have hs : s = 1 := by
    obtain ⟨i, hi⟩ := exists_coord_ne hab
    have h := congrFun hxb i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h
    have h' : (s - 1) * (b i - a i) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right (sub_ne_zero.2 (Ne.symm hi)))
  obtain ⟨j, hj⟩ := exists_coord_ne hbc
  have ht : t = 0 := by
    have h := hall j
    rw [hs] at h
    have hne : c j - b j ≠ 0 := sub_ne_zero.2 (Ne.symm hj)
    have h2 : t * (c j - b j) = 0 := by linear_combination (-1 : ℚ) * h
    exact (mul_eq_zero.1 h2).resolve_right hne
  exact ⟨hs, ht⟩

/-- the drawn determinant of the two drawn edges, as a function of the line parameter -/
def adjRoot (D1 D2 k : ℚ) (e e' : Edge) : ℚ :=
  ev3 (e.2 - e.1) (e'.2 - e'.1) D1 D2 /
    (cr0 (e.2 - e.1) (e'.2 - e'.1) + k * cr1 (e.2 - e.1) (e'.2 - e'.1))

/-- the finite set of exceptional values of `ε` for the adjacency condition -/
def adjB (D1 D2 k : ℚ) (es : List Edge) : Finset ℚ :=
  ((es.map (vroot D1)) ++ (es.flatMap fun e => es.map fun e' => adjRoot D1 D2 k e e')).toFinset

theorem X_ne {α β : ℚ} {a b : Pt} (h : prj α β a ≠ prj α β b) :
    (b 0 - a 0) + α * (b 2 - a 2) ≠ 0 ∨ (b 1 - a 1) + β * (b 2 - a 2) ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply h
  refine Prod.ext ?_ ?_
  · simp only [prj]
    linear_combination (-1 : ℚ) * hc.1
  · simp only [prj]
    linear_combination (-1 : ℚ) * hc.2

/-- one pair of consecutive edges `e = (a, b)`, `e' = (b, c)` is drawn without a fold, off the exceptional values -/
theorem adj_pair_ok (D1 D2 k ε : ℚ) (e e' : Edge) (heq : e.2 = e'.1) (hne1 : e.1 ≠ e.2)
    (hne2 : e'.1 ≠ e'.2) (hpo : PairOK e e') (hVe : ε ≠ vroot D1 e)
    (hB : ε ≠ adjRoot D1 D2 k e e')
    (hk : cr0 (e.2 - e.1) (e'.2 - e'.1) + k * cr1 (e.2 - e.1) (e'.2 - e'.1) = 0 →
      cr1 (e.2 - e.1) (e'.2 - e'.1) = 0)
    (s t : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hd : dpt (D1 + ε) (D2 + k * ε) e s = dpt (D1 + ε) (D2 + k * ε) e' t) : s = 1 ∧ t = 0 := by
  obtain ⟨a, b⟩ := e
  obtain ⟨b', c⟩ := e'
  dsimp only at heq hne1 hne2 hpo hVe hB hk hd ⊢
  subst heq
  have h0 : a 0 + s * (b 0 - a 0) + (D1 + ε) * (a 2 + s * (b 2 - a 2)) =
      b 0 + t * (c 0 - b 0) + (D1 + ε) * (b 2 + t * (c 2 - b 2)) := by
    have := congrArg Prod.fst hd
    rw [dpt_coords, dpt_coords] at this
    exact this
  have h1 : a 1 + s * (b 1 - a 1) + (D2 + k * ε) * (a 2 + s * (b 2 - a 2)) =
      b 1 + t * (c 1 - b 1) + (D2 + k * ε) * (b 2 + t * (c 2 - b 2)) := by
    have := congrArg Prod.snd hd
    rw [dpt_coords, dpt_coords] at this
    exact this
  by_cases hn : cr0 (b - a) (c - b) = 0 ∧ cr1 (b - a) (c - b) = 0 ∧ cr2 (b - a) (c - b) = 0
  · obtain ⟨hn0, hn1, -⟩ := hn
    have hV : (b 0 - a 0) + (D1 + ε) * (b 2 - a 2) ≠ 0 ∨ (b 1 - a 1) + (D2 + k * ε) * (b 2 - a 2) ≠ 0 :=
      X_ne (gvert_of_ne D1 D2 k (a, b) hne1 ε hVe)
    simp only [cr0, cr1, Pi.sub_apply] at hn0 hn1
    exact adj_n0 (D1 + ε) (D2 + k * ε) a b c hne1 hne2 hV hn0 hn1 hpo s t hs0 hs1 ht0 ht1 h0 h1
  · have hev : ev3 (b - a) (c - b) (D1 + ε) (D2 + k * ε) ≠ 0 := by
      rw [ev3_line]
      by_cases hS : cr0 (b - a) (c - b) + k * cr1 (b - a) (c - b) = 0
      · have hc1 := hk hS
        have hc0 : cr0 (b - a) (c - b) = 0 := by
          rw [hc1] at hS
          linarith
        have hc2 : cr2 (b - a) (c - b) ≠ 0 := fun h2 => hn ⟨hc0, hc1, h2⟩
        intro h
        rw [hS, mul_zero, sub_zero] at h
        apply hc2
        unfold ev3 at h
        rw [hc0, hc1] at h
        linarith
      · apply affine_ne _ _ _ hS
        exact hB
    have hdet : (((b - a) 0 * (c - b) 1 - (b - a) 1 * (c - b) 0) -
        (D1 + ε) * ((b - a) 1 * (c - b) 2 - (b - a) 2 * (c - b) 1) -
        (D2 + k * ε) * ((b - a) 2 * (c - b) 0 - (b - a) 0 * (c - b) 2)) ≠ 0 := by
      intro h
      apply hev
      simp only [ev3, cr0, cr1, cr2]
      linear_combination h
    simp only [Pi.sub_apply] at hdet
    exact alg_adj (b 0 - a 0) (b 1 - a 1) (b 2 - a 2) (c 0 - b 0) (c 1 - b 1) (c 2 - b 2)
      (D1 + ε) (D2 + k * ε) s t
      (by linear_combination h0) (by linear_combination h1) hdet

/-- the adjacency condition for all pairs, off a finite set of exceptional values of `ε` -/
theorem gadj_fin (D1 D2 k : ℚ) (es : List Edge) (hne : ∀ e ∈ es, e.1 ≠ e.2)
    (hpo : ∀ e ∈ es, ∀ e' ∈ es, e ≠ e' → PairOK e e')
    (hk : ∀ e ∈ es, ∀ e' ∈ es, cr0 (e.2 - e.1) (e'.2 - e'.1) + k * cr1 (e.2 - e.1) (e'.2 - e'.1) = 0 →
      cr1 (e.2 - e.1) (e'.2 - e'.1) = 0)
    (ε : ℚ) (hε : ε ∉ adjB D1 D2 k es) :
    GAdj (D1 + ε) (D2 + k * ε) es := by
  unfold GAdj
  intro e he e' he' heq hneq s t hs0 hs1 ht0 ht1 hd
  refine adj_pair_ok D1 D2 k ε e e' heq (hne e he) (hne e' he') (hpo e he e' he' hneq) ?_ ?_
    (hk e he e' he') s t hs0 hs1 ht0 ht1 hd
  · intro h
    apply hε
    unfold adjB
    rw [List.mem_toFinset, List.mem_append]
    left
    rw [List.mem_map]
    exact ⟨e, he, h.symm⟩
  · intro h
    apply hε
    unfold adjB
    rw [List.mem_toFinset, List.mem_append]
    right
    rw [List.mem_flatMap]
    exact ⟨e, he, List.mem_map.2 ⟨e', he', h.symm⟩⟩

/-! ## 7. Non-adjacent edges: GNonAdj -/

/-- the value of `ε` at which `ev3 x y` vanishes on the line `(D1 + ε, D2 + k ε)` -/
def rootEv (D1 D2 k : ℚ) (x y : Pt) : ℚ := ev3 x y D1 D2 / (cr0 x y + k * cr1 x y)

/-- the choice of `k` is good for the pair `x, y` -/
def Good (k : ℚ) (x y : Pt) : Prop := cr0 x y + k * cr1 x y = 0 → cr1 x y = 0

theorem ev_ne_root (D1 D2 k ε : ℚ) (x y : Pt) (hk : Good k x y)
    (hn : ¬ (cr0 x y = 0 ∧ cr1 x y = 0 ∧ cr2 x y = 0)) (hB : ε ≠ rootEv D1 D2 k x y) :
    ev3 x y (D1 + ε) (D2 + k * ε) ≠ 0 := by
  rw [ev3_line]
  by_cases hS : cr0 x y + k * cr1 x y = 0
  · have hc1 := hk hS
    have hc0 : cr0 x y = 0 := by
      rw [hc1] at hS
      linarith
    have hc2 : cr2 x y ≠ 0 := fun h2 => hn ⟨hc0, hc1, h2⟩
    intro h
    apply hc2
    rw [hS, mul_zero, sub_zero] at h
    unfold ev3 at h
    rw [hc0, hc1] at h
    linarith
  · exact affine_ne _ _ _ hS hB

theorem ev3_swap (x y : Pt) (α β : ℚ) : ev3 x y α β = -ev3 y x α β := by
  unfold ev3 cr0 cr1 cr2
  ring

theorem dpt_zero_e (α β : ℚ) (e : Edge) : dpt α β e 0 = prj α β e.1 := by
  simp [dpt, dl]

theorem dpt_one_e (α β : ℚ) (e : Edge) : dpt α β e 1 = prj α β e.2 := by
  simp [dpt, dl]

theorem pd_den_ev3 (α β : ℚ) (e f : Edge) : (pd α β e f).2.2.1 = ev3 (e.2 - e.1) (f.2 - f.1) α β := by
  simp only [pd, prj, ev3, cr0, cr1, cr2, Pi.sub_apply]
  ring

/-- a point drawn on the drawn edge `f`: the triple product of `f.2 - f.1` with `p - f.1` vanishes -/
theorem ev_zero_of_drawn (α β t : ℚ) (p : Pt) (f : Edge) (hm : prj α β p = dpt α β f t) :
    ev3 (f.2 - f.1) (p - f.1) α β = 0 := by
  have h0 : p 0 + α * p 2 = (f.1 0 + t * (f.2 0 - f.1 0)) + α * (f.1 2 + t * (f.2 2 - f.1 2)) := by
    have := congrArg Prod.fst hm
    rw [dpt_coords] at this
    exact this
  have h1 : p 1 + β * p 2 = (f.1 1 + t * (f.2 1 - f.1 1)) + β * (f.1 2 + t * (f.2 2 - f.1 2)) := by
    have := congrArg Prod.snd hm
    rw [dpt_coords] at this
    exact this
  unfold ev3 cr0 cr1 cr2
  simp only [Pi.sub_apply]
  linear_combination ((f.2 0 - f.1 0) + α * (f.2 2 - f.1 2)) * h1
    - ((f.2 1 - f.1 1) + β * (f.2 2 - f.1 2)) * h0

/-- a drawn point of an edge lies on the drawn line of the other edge -/
theorem pt_on_edge (α β t : ℚ) (p : Pt) (f : Edge)
    (hd : (f.2 0 - f.1 0) + α * (f.2 2 - f.1 2) ≠ 0 ∨ (f.2 1 - f.1 1) + β * (f.2 2 - f.1 2) ≠ 0)
    (hm : prj α β p = dpt α β f t)
    (hc0 : cr0 (f.2 - f.1) (p - f.1) = 0) (hc1 : cr1 (f.2 - f.1) (p - f.1) = 0) :
    p = f.1 + t • (f.2 - f.1) := by
  have h0 : p 0 + α * p 2 = (f.1 0 + t * (f.2 0 - f.1 0)) + α * (f.1 2 + t * (f.2 2 - f.1 2)) := by
    have := congrArg Prod.fst hm
    rw [dpt_coords] at this
    exact this
  have h1 : p 1 + β * p 2 = (f.1 1 + t * (f.2 1 - f.1 1)) + β * (f.1 2 + t * (f.2 2 - f.1 2)) := by
    have := congrArg Prod.snd hm
    rw [dpt_coords] at this
    exact this
  unfold cr0 at hc0
  unfold cr1 at hc1
  simp only [Pi.sub_apply] at hc0 hc1
  obtain ⟨w0, w1, w2⟩ := alg_core (f.2 0 - f.1 0) (f.2 1 - f.1 1) (f.2 2 - f.1 2)
    (p 0 - f.1 0 - t * (f.2 0 - f.1 0)) (p 1 - f.1 1 - t * (f.2 1 - f.1 1))
    (p 2 - f.1 2 - t * (f.2 2 - f.1 2)) α β hd
    (by linear_combination h0) (by linear_combination h1)
    (by linear_combination hc0) (by linear_combination hc1)
  funext j
  fin_cases j
  · show p 0 = f.1 0 + t * (f.2 0 - f.1 0)
    linear_combination w0
  · show p 1 = f.1 1 + t * (f.2 1 - f.1 1)
    linear_combination w1
  · show p 2 = f.1 2 + t * (f.2 2 - f.1 2)
    linear_combination w2

/-- the two ends of a common point of two non-adjacent edges give a contradiction -/
theorem contra_common {e f : Edge} (hpo : PairOK e f) (hinj1 : e.1 ≠ f.1) (hinj2 : e.2 ≠ f.2)
    (hx1 : e.2 ≠ f.1) (hx2 : f.2 ≠ e.1) {x : Pt} (hxe : x ∈ seg e.1 e.2) (hxf : x ∈ seg f.1 f.2) :
    False := by
  obtain ⟨h1, h2⟩ := hpo x hxe hxf
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hinj1 (h1.symm.trans h2)
  · exact hx2 (h2.symm.trans h1)
  · exact hx1 (h1.symm.trans h2)
  · exact hinj2 (h1.symm.trans h2)

/-- a drawn point of the edge `g` on the drawn line of `g` with a root off the exceptional set -/
theorem bnd_point (D1 D2 k ε s : ℚ) (g : Edge) (p : Pt) (hne : g.1 ≠ g.2)
    (hVg : ε ≠ vroot D1 g) (hG : Good k (g.2 - g.1) (p - g.1))
    (hB : ε ≠ rootEv D1 D2 k (g.2 - g.1) (p - g.1))
    (hm : prj (D1 + ε) (D2 + k * ε) p = dpt (D1 + ε) (D2 + k * ε) g s) :
    p = g.1 + s • (g.2 - g.1) := by
  have hz := ev_zero_of_drawn (D1 + ε) (D2 + k * ε) s p g hm
  have hc : cr0 (g.2 - g.1) (p - g.1) = 0 ∧ cr1 (g.2 - g.1) (p - g.1) = 0 := by
    by_contra hn
    exact ev_ne_root D1 D2 k ε _ _ hG (fun h => hn ⟨h.1, h.2.1⟩) hB hz
  exact pt_on_edge (D1 + ε) (D2 + k * ε) s p g
    (X_ne (gvert_of_ne D1 D2 k g hne ε hVg)) hm hc.1 hc.2

/-- the coordinates of the difference of two drawn points vanish: the two 3D points agree -/
theorem pt_eq_of_W (e f : Edge) (r t : ℚ)
    (z0 : e.1 0 + r * (e.2 0 - e.1 0) - (f.1 0 + t * (f.2 0 - f.1 0)) = 0)
    (z1 : e.1 1 + r * (e.2 1 - e.1 1) - (f.1 1 + t * (f.2 1 - f.1 1)) = 0)
    (z2 : e.1 2 + r * (e.2 2 - e.1 2) - (f.1 2 + t * (f.2 2 - f.1 2)) = 0) :
    e.1 + r • (e.2 - e.1) = f.1 + t • (f.2 - f.1) := by
  funext j
  fin_cases j
  · show e.1 0 + r * (e.2 0 - e.1 0) = f.1 0 + t * (f.2 0 - f.1 0)
    linear_combination z0
  · show e.1 1 + r * (e.2 1 - e.1 1) = f.1 1 + t * (f.2 1 - f.1 1)
    linear_combination z1
  · show e.1 2 + r * (e.2 2 - e.1 2) = f.1 2 + t * (f.2 2 - f.1 2)
    linear_combination z2

/-- **Non-adjacent pair**: off the explicit exceptional values, a meeting of the drawn edges is interior and not
    parallel. -/
theorem nonadj_pair_ok (D1 D2 k ε : ℚ) (e f : Edge) (hne1 : e.1 ≠ e.2) (hne2 : f.1 ≠ f.2)
    (hx1 : e.2 ≠ f.1) (hx2 : f.2 ≠ e.1) (hinj1 : e.1 ≠ f.1) (hinj2 : e.2 ≠ f.2)
    (hpo : PairOK e f) (hVe : ε ≠ vroot D1 e) (hVf : ε ≠ vroot D1 f)
    (G1 : Good k (e.2 - e.1) (f.2 - f.1)) (G2 : Good k (f.2 - f.1) (e.1 - f.1))
    (G3 : Good k (f.2 - f.1) (e.2 - f.1)) (G4 : Good k (e.2 - e.1) (f.1 - e.1))
    (G5 : Good k (e.2 - e.1) (f.2 - e.1))
    (B1 : ε ≠ rootEv D1 D2 k (e.2 - e.1) (f.2 - f.1))
    (B2 : ε ≠ rootEv D1 D2 k (f.2 - f.1) (e.1 - f.1))
    (B3 : ε ≠ rootEv D1 D2 k (f.2 - f.1) (e.2 - f.1))
    (B4 : ε ≠ rootEv D1 D2 k (e.2 - e.1) (f.1 - e.1))
    (B5 : ε ≠ rootEv D1 D2 k (e.2 - e.1) (f.2 - e.1))
    (r t : ℚ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hm : dpt (D1 + ε) (D2 + k * ε) e r = dpt (D1 + ε) (D2 + k * ε) f t) :
    0 < r ∧ r < 1 ∧ 0 < t ∧ t < 1 ∧ (pd (D1 + ε) (D2 + k * ε) e f).2.2.1 ≠ 0 := by
  rw [pd_den_ev3]
  -- r = 0: the end e.1 would lie on f
  have hr_pos : 0 < r := by
    rcases hr0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hp : prj (D1 + ε) (D2 + k * ε) e.1 = dpt (D1 + ε) (D2 + k * ε) f t := by
        rw [← dpt_zero_e (D1 + ε) (D2 + k * ε) e]
        rw [← h] at hm
        exact hm
      have hpt := bnd_point D1 D2 k ε t f e.1 hne2 hVf G2 B2 hp
      exact contra_common hpo hinj1 hinj2 hx1 hx2 (x := e.1) (left_mem_seg e.1 e.2)
        (by rw [hpt]; exact mem_seg.2 ⟨t, ht0, ht1, rfl⟩)
  -- r = 1: the end e.2 would lie on f
  have hr_lt : r < 1 := by
    rcases hr1.lt_or_eq with h | h
    · exact h
    · exfalso
      have hp : prj (D1 + ε) (D2 + k * ε) e.2 = dpt (D1 + ε) (D2 + k * ε) f t := by
        rw [← dpt_one_e (D1 + ε) (D2 + k * ε) e]
        rw [h] at hm
        exact hm
      have hpt := bnd_point D1 D2 k ε t f e.2 hne2 hVf G3 B3 hp
      exact contra_common hpo hinj1 hinj2 hx1 hx2 (x := e.2) (right_mem_seg e.1 e.2)
        (by rw [hpt]; exact mem_seg.2 ⟨t, ht0, ht1, rfl⟩)
  -- t = 0: the end f.1 would lie on e
  have ht_pos : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hp : prj (D1 + ε) (D2 + k * ε) f.1 = dpt (D1 + ε) (D2 + k * ε) e r := by
        rw [← dpt_zero_e (D1 + ε) (D2 + k * ε) f]
        rw [← h] at hm
        exact hm.symm
      have hpt := bnd_point D1 D2 k ε r e f.1 hne1 hVe G4 B4 hp
      exact contra_common hpo hinj1 hinj2 hx1 hx2 (x := f.1) (by rw [hpt]; exact mem_seg.2 ⟨r, hr0, hr1, rfl⟩)
        (left_mem_seg f.1 f.2)
  -- t = 1: the end f.2 would lie on e
  have ht_lt : t < 1 := by
    rcases ht1.lt_or_eq with h | h
    · exact h
    · exfalso
      have hp : prj (D1 + ε) (D2 + k * ε) f.2 = dpt (D1 + ε) (D2 + k * ε) e r := by
        rw [← dpt_one_e (D1 + ε) (D2 + k * ε) f]
        rw [h] at hm
        exact hm.symm
      have hpt := bnd_point D1 D2 k ε r e f.2 hne1 hVe G5 B5 hp
      exact contra_common hpo hinj1 hinj2 hx1 hx2 (x := f.2) (by rw [hpt]; exact mem_seg.2 ⟨r, hr0, hr1, rfl⟩)
        (right_mem_seg f.1 f.2)
  -- the drawn determinant is nonzero, unless the two edges are parallel in space
  by_cases hcr : cr0 (e.2 - e.1) (f.2 - f.1) = 0 ∧ cr1 (e.2 - e.1) (f.2 - f.1) = 0 ∧
      cr2 (e.2 - e.1) (f.2 - f.1) = 0
  · exfalso
    obtain ⟨hc0, hc1, hc2⟩ := hcr
    have hm0 := congrArg Prod.fst hm
    have hm1 := congrArg Prod.snd hm
    rw [dpt_coords, dpt_coords] at hm0 hm1
    have hXe := X_ne (gvert_of_ne D1 D2 k e hne1 ε hVe)
    have hc0' : (e.2 1 - e.1 1) * (f.2 2 - f.1 2) - (e.2 2 - e.1 2) * (f.2 1 - f.1 1) = 0 := by
      unfold cr0 at hc0; simp only [Pi.sub_apply] at hc0; exact hc0
    have hc1' : (e.2 2 - e.1 2) * (f.2 0 - f.1 0) - (e.2 0 - e.1 0) * (f.2 2 - f.1 2) = 0 := by
      unfold cr1 at hc1; simp only [Pi.sub_apply] at hc1; exact hc1
    have hc2' : (e.2 0 - e.1 0) * (f.2 1 - f.1 1) - (e.2 1 - e.1 1) * (f.2 0 - f.1 0) = 0 := by
      unfold cr2 at hc2; simp only [Pi.sub_apply] at hc2; exact hc2
    -- the difference of the two meeting points, in coordinates
    have hW0 : (e.1 0 + r * (e.2 0 - e.1 0) - (f.1 0 + t * (f.2 0 - f.1 0))) +
        (D1 + ε) * (e.1 2 + r * (e.2 2 - e.1 2) - (f.1 2 + t * (f.2 2 - f.1 2))) = 0 := by
      linear_combination hm0
    have hW1 : (e.1 1 + r * (e.2 1 - e.1 1) - (f.1 1 + t * (f.2 1 - f.1 1))) +
        (D2 + k * ε) * (e.1 2 + r * (e.2 2 - e.1 2) - (f.1 2 + t * (f.2 2 - f.1 2))) = 0 := by
      linear_combination hm1
    have hcontra : e.1 0 + r * (e.2 0 - e.1 0) - (f.1 0 + t * (f.2 0 - f.1 0)) = 0 →
        e.1 1 + r * (e.2 1 - e.1 1) - (f.1 1 + t * (f.2 1 - f.1 1)) = 0 →
        e.1 2 + r * (e.2 2 - e.1 2) - (f.1 2 + t * (f.2 2 - f.1 2)) = 0 → False := by
      intro z0 z1 z2
      have hxy := pt_eq_of_W e f r t z0 z1 z2
      exact contra_common hpo hinj1 hinj2 hx1 hx2 (x := e.1 + r • (e.2 - e.1))
        (mem_seg.2 ⟨r, hr0, hr1, rfl⟩) (by rw [hxy]; exact mem_seg.2 ⟨t, ht0, ht1, rfl⟩)
    by_cases hcw : cr0 (e.2 - e.1) (f.1 - e.1) = 0 ∧ cr1 (e.2 - e.1) (f.1 - e.1) = 0
    · obtain ⟨hw0, hw1⟩ := hcw
      unfold cr0 at hw0
      unfold cr1 at hw1
      simp only [Pi.sub_apply] at hw0 hw1
      obtain ⟨z0, z1, z2⟩ := alg_core (e.2 0 - e.1 0) (e.2 1 - e.1 1) (e.2 2 - e.1 2)
        (e.1 0 + r * (e.2 0 - e.1 0) - (f.1 0 + t * (f.2 0 - f.1 0)))
        (e.1 1 + r * (e.2 1 - e.1 1) - (f.1 1 + t * (f.2 1 - f.1 1)))
        (e.1 2 + r * (e.2 2 - e.1 2) - (f.1 2 + t * (f.2 2 - f.1 2))) (D1 + ε) (D2 + k * ε) hXe hW0 hW1
        (by linear_combination (-1 : ℚ) * hw0 - t * hc0')
        (by linear_combination (-1 : ℚ) * hw1 - t * hc1')
      exact hcontra z0 z1 z2
    · have hprod : (e.1 2 + r * (e.2 2 - e.1 2) - (f.1 2 + t * (f.2 2 - f.1 2))) *
          ev3 (e.2 - e.1) (f.1 - e.1) (D1 + ε) (D2 + k * ε) = 0 := by
        have hcrossW : cr0 (e.2 - e.1) (f.1 - e.1) *
              (e.1 0 + r * (e.2 0 - e.1 0) - (f.1 0 + t * (f.2 0 - f.1 0))) +
            cr1 (e.2 - e.1) (f.1 - e.1) *
              (e.1 1 + r * (e.2 1 - e.1 1) - (f.1 1 + t * (f.2 1 - f.1 1))) +
            cr2 (e.2 - e.1) (f.1 - e.1) *
              (e.1 2 + r * (e.2 2 - e.1 2) - (f.1 2 + t * (f.2 2 - f.1 2))) = 0 := by
          unfold cr0 cr1 cr2
          simp only [Pi.sub_apply]
          linear_combination ((t * (f.1 0 - e.1 0)) * hc0') + (t * (f.1 1 - e.1 1)) * hc1' +
            (t * (f.1 2 - e.1 2)) * hc2'
        unfold ev3
        linear_combination hcrossW - cr0 (e.2 - e.1) (f.1 - e.1) * hW0 - cr1 (e.2 - e.1) (f.1 - e.1) * hW1
      by_cases hW2 : e.1 2 + r * (e.2 2 - e.1 2) - (f.1 2 + t * (f.2 2 - f.1 2)) = 0
      · have z0 : e.1 0 + r * (e.2 0 - e.1 0) - (f.1 0 + t * (f.2 0 - f.1 0)) = 0 := by
          linear_combination hW0 - (D1 + ε) * hW2
        have z1 : e.1 1 + r * (e.2 1 - e.1 1) - (f.1 1 + t * (f.2 1 - f.1 1)) = 0 := by
          linear_combination hW1 - (D2 + k * ε) * hW2
        exact hcontra z0 z1 hW2
      · have hz : ev3 (e.2 - e.1) (f.1 - e.1) (D1 + ε) (D2 + k * ε) = 0 :=
          (mul_eq_zero.1 hprod).resolve_left hW2
        exact ev_ne_root D1 D2 k ε _ _ G4 (fun h => hcw ⟨h.1, h.2.1⟩) B4 hz
  · exact ⟨hr_pos, hr_lt, ht_pos, ht_lt, ev_ne_root D1 D2 k ε _ _ G1 hcr B1⟩

/-- the exceptional values of `ε` for the pair `(e, f)` of non-adjacent edges -/
def nadjRoots (D1 D2 k : ℚ) (e f : Edge) : List ℚ :=
  [rootEv D1 D2 k (e.2 - e.1) (f.2 - f.1), rootEv D1 D2 k (f.2 - f.1) (e.1 - f.1),
    rootEv D1 D2 k (f.2 - f.1) (e.2 - f.1), rootEv D1 D2 k (e.2 - e.1) (f.1 - e.1),
    rootEv D1 D2 k (e.2 - e.1) (f.2 - e.1)]

/-- all exceptional values of `ε` for the non-adjacency condition on the edge list `es` -/
def nadjB (D1 D2 k : ℚ) (es : List Edge) : Finset ℚ :=
  ((es.map (vroot D1)) ++ (es.flatMap fun e => es.flatMap fun f => nadjRoots D1 D2 k e f)).toFinset

theorem vroot_ne_nadjB {D1 D2 k ε : ℚ} {es : List Edge} (hε : ε ∉ nadjB D1 D2 k es) {e : Edge}
    (he : e ∈ es) : ε ≠ vroot D1 e := by
  intro h
  apply hε
  unfold nadjB
  rw [List.mem_toFinset, List.mem_append]
  left
  exact List.mem_map.2 ⟨e, he, h.symm⟩

theorem root_ne_nadjB {D1 D2 k ε : ℚ} {es : List Edge} (hε : ε ∉ nadjB D1 D2 k es) {e f : Edge}
    (he : e ∈ es) (hf : f ∈ es) : ∀ x ∈ nadjRoots D1 D2 k e f, ε ≠ x := by
  intro x hx h
  apply hε
  unfold nadjB
  rw [List.mem_toFinset, List.mem_append]
  right
  refine List.mem_flatMap.2 ⟨e, he, List.mem_flatMap.2 ⟨f, hf, ?_⟩⟩
  rw [h]
  exact hx

/-- the slope `k` for all pairs of differences of the vertices -/
theorem exists_k2 (Vs : Finset Pt) : ∃ k : ℚ, ∀ u ∈ Vs, ∀ v ∈ Vs, ∀ w ∈ Vs, ∀ z ∈ Vs,
    Good k (v - u) (z - w) := by
  obtain ⟨k, hk⟩ := exists_k ((Vs ×ˢ Vs).image fun p : Pt × Pt => p.2 - p.1)
  refine ⟨k, fun u hu v hv w hw z hz => hk (v - u) ?_ (z - w) ?_⟩
  · exact Finset.mem_image.2 ⟨(u, v), Finset.mem_product.2 ⟨hu, hv⟩, rfl⟩
  · exact Finset.mem_image.2 ⟨(w, z), Finset.mem_product.2 ⟨hw, hz⟩, rfl⟩

/-- **GNonAdj** for the edge list, off the finite set `nadjB` -/
theorem gnonadj_fin (D1 D2 k : ℚ) (Vs : Finset Pt) (es : List Edge) (hne : ∀ e ∈ es, e.1 ≠ e.2)
    (hVs : ∀ e ∈ es, e.1 ∈ Vs ∧ e.2 ∈ Vs)
    (hk : ∀ u ∈ Vs, ∀ v ∈ Vs, ∀ w ∈ Vs, ∀ z ∈ Vs, Good k (v - u) (z - w))
    (hpo : ∀ e ∈ es, ∀ f ∈ es, e ≠ f → PairOK e f)
    (hinj : ∀ e ∈ es, ∀ f ∈ es, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2)
    (ε : ℚ) (hε : ε ∉ nadjB D1 D2 k es) :
    GNonAdj (D1 + ε) (D2 + k * ε) es := by
  unfold GNonAdj
  intro e he f hf hn r t hr0 hr1 ht0 ht1 hm
  simp only [nonAdj, decide_eq_true_eq] at hn
  obtain ⟨hef, hx1, hx2⟩ := hn
  obtain ⟨hi1, hi2⟩ := hinj e he f hf hef
  obtain ⟨he1, he2⟩ := hVs e he
  obtain ⟨hf1, hf2⟩ := hVs f hf
  have R := root_ne_nadjB hε he hf
  have G1 := hk e.1 he1 e.2 he2 f.1 hf1 f.2 hf2
  have G2 := hk f.1 hf1 f.2 hf2 f.1 hf1 e.1 he1
  have G3 := hk f.1 hf1 f.2 hf2 f.1 hf1 e.2 he2
  have G4 := hk e.1 he1 e.2 he2 e.1 he1 f.1 hf1
  have G5 := hk e.1 he1 e.2 he2 e.1 he1 f.2 hf2
  exact nonadj_pair_ok D1 D2 k ε e f (hne e he) (hne f hf) hx1 hx2 hi1 hi2 (hpo e he f hf hef)
    (vroot_ne_nadjB hε he) (vroot_ne_nadjB hε hf) G1 G2 G3 G4 G5
    (R _ (by simp [nadjRoots])) (R _ (by simp [nadjRoots])) (R _ (by simp [nadjRoots]))
    (R _ (by simp [nadjRoots])) (R _ (by simp [nadjRoots])) r t hr0 hr1 ht0 ht1 hm

/-! ## 8. Assembly -/

theorem edges_nodup' {L : List Pt} (hS : Simple L) : (edges L).Nodup :=
  List.Nodup.of_map Prod.fst (by rw [edges_fst]; exact hS.2.1)

theorem edges_snd_inj {L : List Pt} (hL : L.Nodup) {e f : Pt × Pt} (he : e ∈ edges L) (hf : f ∈ edges L)
    (h : e.2 = f.2) : e = f := by
  have hsnd : (edges L).map Prod.snd = L.rotate 1 := by
    rw [edges_eq_zip, List.map_snd_zip]
    simp
  have hnd : ((edges L).map Prod.snd).Nodup := by
    rw [hsnd]
    exact (List.nodup_rotate).2 hL
  exact List.inj_on_of_nodup_map hnd he hf h

/-- two consecutive edges cannot form a 2-cycle -/
theorem no_two_cycle_edges {L : List Pt} (hS : Simple L) {e f : Edge} (he : e ∈ edges L) (hf : f ∈ edges L)
    (hne : e ≠ f) (h21 : e.2 = f.1) (h12 : f.2 = e.1) : False := by
  have hab : e.1 ≠ e.2 := edge_ne hS he
  have hfeq : f = (e.2, e.1) := Prod.ext h21.symm h12
  have hpo := hS.2.2 e he f hf hne
  rw [hfeq] at hpo
  exact no_two_cycle hab hpo

/-- the ε-independent part of the assembly: the vertex-root, adjacency and non-adjacency sets are finite -/
theorem exists_k3 (Vs : Finset Pt) : ∃ K : Finset ℚ, ∀ k ∉ K, ∀ u ∈ Vs, ∀ v ∈ Vs, ∀ w ∈ Vs, ∀ z ∈ Vs,
    Good k (v - u) (z - w) := by
  classical
  let W : Finset Pt := (Vs ×ˢ Vs).image fun p => p.2 - p.1
  refine ⟨(W ×ˢ W).image fun p => -(cr0 p.1 p.2) / cr1 p.1 p.2, fun k hk u hu v hv w hw z hz => ?_⟩
  unfold Good
  intro h
  by_contra hne
  apply hk
  refine Finset.mem_image.2 ⟨((v - u), (z - w)), Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
  · exact Finset.mem_image.2 ⟨(u, v), Finset.mem_product.2 ⟨hu, hv⟩, rfl⟩
  · exact Finset.mem_image.2 ⟨(w, z), Finset.mem_product.2 ⟨hw, hz⟩, rfl⟩
  · show -(cr0 (v - u) (z - w)) / cr1 (v - u) (z - w) = k
    rw [div_eq_iff hne]
    linarith

/-- **Assembly, modulo NoTriple.**  The Reg condition for every polygon of the list, for all ε off a finite set,
    on the line `(D1 + ε, D2 + k ε)`, with the slope `k` outside a given finite set `KX`.  NoTriple (no triple point)
    is taken as a hypothesis `hNT`. -/
theorem exists_good_slope (Ls : List (List Pt)) (hS : ∀ L ∈ Ls, Simple L) (D1 D2 : ℚ) (KX : Set ℚ) (hKX : KX.Finite)
    (hNT : ∃ K : Set ℚ, K.Finite ∧ ∀ L ∈ Ls, ∀ k ∉ K, ∃ B : Finset ℚ,
      ∀ ε : ℚ, ε ∉ B → NoTriple (D1 + ε) (D2 + k * ε) (edges L)) :
    ∃ k : ℚ, k ∉ KX ∧ ∀ L ∈ Ls, ∃ B : Finset ℚ, ∀ ε : ℚ, ε ∉ B →
      Reg (D1 + ε) (D2 + k * ε) (edges L) := by
  classical
  obtain ⟨KT, hKT, hT⟩ := hNT
  haveI : Infinite ℚ := Infinite.of_injective (fun n : ℕ => (n : ℚ)) Nat.cast_injective
  let Vs : Finset Pt := (Ls.flatten).toFinset
  obtain ⟨KG, hKG⟩ := exists_k3 Vs
  obtain ⟨k, hk⟩ := ((hKT.union (Finset.finite_toSet KG)).union hKX).infinite_compl.nonempty
  have hk1 : k ∉ KT := fun h => hk (Or.inl (Or.inl h))
  have hk2 : k ∉ KG := fun h => hk (Or.inl (Or.inr (Finset.mem_coe.2 h)))
  have hk3 : k ∉ KX := fun h => hk (Or.inr h)
  refine ⟨k, hk3, fun L hL => ?_⟩
  have hSL := hS L hL
  have hnd := edges_nodup' hSL
  have hL' : L.Nodup := hSL.2.1
  have hVsL : ∀ e ∈ edges L, e.1 ∈ Vs ∧ e.2 ∈ Vs := by
    intro e he
    refine ⟨List.mem_toFinset.2 (List.mem_flatten.2 ⟨L, hL, mem_edges_fst he⟩),
      List.mem_toFinset.2 (List.mem_flatten.2 ⟨L, hL, mem_edges_snd he⟩)⟩
  have hkG := hKG k hk2
  obtain ⟨BT, hBT⟩ := hT L hL k hk1
  have hne : ∀ e ∈ edges L, e.1 ≠ e.2 := fun e he => edge_ne hSL he
  have hpo : ∀ e ∈ edges L, ∀ f ∈ edges L, e ≠ f → PairOK e f := fun e he f hf h => hSL.2.2 e he f hf h
  have hinj : ∀ e ∈ edges L, ∀ f ∈ edges L, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2 := by
    intro e he f hf h
    refine ⟨fun h1 => h (edges_fst_inj hL' he hf h1), fun h2 => h (edges_snd_inj hL' he hf h2)⟩
  have hkE : ∀ e ∈ edges L, ∀ e' ∈ edges L,
      cr0 (e.2 - e.1) (e'.2 - e'.1) + k * cr1 (e.2 - e.1) (e'.2 - e'.1) = 0 →
        cr1 (e.2 - e.1) (e'.2 - e'.1) = 0 := by
    intro e he e' he' h
    exact hkG e.1 (hVsL e he).1 e.2 (hVsL e he).2 e'.1 (hVsL e' he').1 e'.2 (hVsL e' he').2 h
  have hVsF : ∀ e ∈ edges L, e.1 ∈ Vs ∧ e.2 ∈ Vs := hVsL
  let B : Finset ℚ := vertB D1 (edges L) ∪ adjB D1 D2 k (edges L) ∪ nadjB D1 D2 k (edges L) ∪ BT
  refine ⟨B, fun ε hε => ?_⟩
  simp only [B, Finset.mem_union, not_or] at hε
  obtain ⟨⟨⟨hεV, hεA⟩, hεN⟩, hεT⟩ := hε
  have hV := gvert_fin D1 D2 k (edges L) hne ε hεV
  have hA := gadj_fin D1 D2 k (edges L) hne hpo hkE ε hεA
  have hN := gnonadj_fin D1 D2 k Vs (edges L) hne hVsF
    (fun u hu v hv w hw z hz => hkG u hu v hv w hw z hz) hpo hinj ε hεN
  have hgm : ∀ e ∈ edges L, ∀ f ∈ edges L, e ≠ f → GM (D1 + ε) (D2 + k * ε) e f := by
    intro e he f hf hef r t hr0 hr1 ht0 ht1 hm
    by_cases hn : nonAdj e f = true
    · exact Or.inl ⟨hn, hN e he f hf hn r t hr0 hr1 ht0 ht1 hm⟩
    · by_cases h21 : e.2 = f.1
      · obtain ⟨h1, h2⟩ := hA e he f hf h21 hef r t hr0 hr1 ht0 ht1 hm
        exact Or.inr (Or.inl ⟨h21, h1, h2⟩)
      · have h12 : f.2 = e.1 := by
          by_contra h
          exact hn (by unfold nonAdj; exact decide_eq_true ⟨hef, h21, h⟩)
        obtain ⟨h1, h2⟩ := hA f hf e he h12 (Ne.symm hef) t r ht0 ht1 hr0 hr1 hm.symm
        exact Or.inr (Or.inr ⟨h12, h2, h1⟩)
  have h2 : ∀ e ∈ edges L, ∀ f ∈ edges L, e ≠ f → e.2 = f.1 → f.2 = e.1 → False :=
    fun e he f hf hef h21 h12 => no_two_cycle_edges hSL he hf hef h21 h12
  have hpd : ParDistinct (D1 + ε) (D2 + k * ε) (edges L) := pd_of_noTriple hnd (hBT ε hεT)
  have hgen : Gen (D1 + ε) (D2 + k * ε) (edges L) := gen_of_gm hV hgm h2 hpd
  exact ⟨hgen, hgt_of_simple (D1 + ε) (D2 + k * ε) L hSL⟩

/-- `exists_good_slope` without a set of slopes to avoid -/
theorem exists_good_line (Ls : List (List Pt)) (hS : ∀ L ∈ Ls, Simple L) (D1 D2 : ℚ)
    (hNT : ∃ K : Set ℚ, K.Finite ∧ ∀ L ∈ Ls, ∀ k ∉ K, ∃ B : Finset ℚ,
      ∀ ε : ℚ, ε ∉ B → NoTriple (D1 + ε) (D2 + k * ε) (edges L)) :
    ∃ u v : ℚ, ∀ L ∈ Ls, ∃ B : Finset ℚ, ∀ ε : ℚ, ε ∉ B →
      Reg (D1 + ε * u) (D2 + ε * v) (edges L) := by
  obtain ⟨k, -, h⟩ := exists_good_slope Ls hS D1 D2 ∅ Set.finite_empty hNT
  refine ⟨1, k, fun L hL => ?_⟩
  obtain ⟨B, hB⟩ := h L hL
  exact ⟨B, fun ε hε => by rw [mul_one, mul_comm ε k]; exact hB ε hε⟩

end Lean42
