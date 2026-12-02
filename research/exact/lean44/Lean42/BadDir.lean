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

end Lean42
