/-
  Lean42.SideCount -- classification of a segment `(u, v)` against the sides of the drawn triangle
  (DELTA_TO_R.md, 2.3 and 2.5).

  Notation.  `cd i x` is the barycentric coordinate that vanishes on side `i` (`Side.lean`).  Along the segment,
  `cd i (lerp3 u v s)` is affine in the parameter `s` (`cd_lerp`).  A segment crosses side `i` (in the sense of
  `xing`) iff the coordinate `cd i` changes sign along it and, at its zero, the other two coordinates are positive
  (`side_iff`).

  Results.
  * `side_iff`: crossing side `i` is equivalent to a sign change of `cd i` at the ends and positivity of the other
    two coordinates at the zero of `cd i`.
  * `cross_enters`: a crossed side gives a point of the segment with all three coordinates positive.
  * `two_sides`: if both ends are outside the closed triangle and no interior point of the segment is a corner, then
    the set of crossed sides is empty or has exactly two elements.
  * `one_side`: if `v` is inside and `u` is outside, exactly one side is crossed.

  The proofs of `two_sides` and `one_side` work with the endpoint values `p k = cd k u`, `q k = cd k v`.  The key
  step is `entry_alg`: the entry point of the segment into the open triangle is the zero of the coordinate with the
  largest zero among those negative at `u`.
-/
import Lean42.Side
import Lean42.Prof

namespace Lean42

set_option autoImplicit false

/-! ## 1. Affine facts on the line of a segment (no geometry) -/

/-- an affine function with a positive value at `0` stays positive for a small step from `0` -/
theorem aff_small (A B : ℚ) (hA : 0 < A) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ δ : ℚ, 0 ≤ δ → δ ≤ ε → 0 < (1 - δ) * A + δ * B := by
  have hK : 0 < A + |B| := by have := abs_nonneg B; linarith
  have hKne : A + |B| ≠ 0 := hK.ne'
  refine ⟨A / (2 * (A + |B|)), div_pos hA (by linarith), fun δ h0 h1 => ?_⟩
  have hεK : A / (2 * (A + |B|)) * (A + |B|) = A / 2 := by
    field_simp
  have h2 : δ * (A + |B|) ≤ A / 2 := by
    rw [← hεK]; exact mul_le_mul_of_nonneg_right h1 hK.le
  have h3 : -|B| ≤ B := neg_abs_le B
  have h4 : δ * (-|B|) ≤ δ * B := mul_le_mul_of_nonneg_left h3 h0
  nlinarith

/-- a value that is nonnegative at `0`, and positive at `0` or at `1`, stays positive for a small step -/
theorem small_pos (A B : ℚ) (hA : 0 ≤ A) (hAB : 0 < A ∨ 0 < B) :
    ∃ ε : ℚ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ δ : ℚ, 0 < δ → δ ≤ ε → 0 < (1 - δ) * A + δ * B := by
  rcases hAB with h | h
  · obtain ⟨ε, hε, hε'⟩ := aff_small A B h
    exact ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_right _ _,
      fun δ hδ hδe => hε' δ hδ.le (le_trans hδe (min_le_left _ _))⟩
  · refine ⟨1 / 2, by norm_num, le_refl _, fun δ hδ hδe => ?_⟩
    have h1 : 0 ≤ (1 - δ) * A := mul_nonneg (by linarith) hA
    have h2 : 0 < δ * B := mul_pos hδ h
    linarith

/-- the same for three coordinates at once, with one common step -/
theorem three_small (A B : Fin 3 → ℚ) (hA : ∀ j, 0 ≤ A j) (hAB : ∀ j, 0 < A j ∨ 0 < B j) :
    ∃ ε : ℚ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ δ : ℚ, 0 < δ → δ ≤ ε → ∀ j : Fin 3, 0 < (1 - δ) * A j + δ * B j := by
  have key : ∀ j : Fin 3, ∃ ε : ℚ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ δ : ℚ, 0 < δ → δ ≤ ε → 0 < (1 - δ) * A j + δ * B j :=
    fun j => small_pos (A j) (B j) (hA j) (hAB j)
  choose ε hε0 hε1 hε2 using key
  have hmin : ∀ j : Fin 3, min (ε 0) (min (ε 1) (ε 2)) ≤ ε j := by
    intro j; fin_cases j <;> simp
  refine ⟨min (ε 0) (min (ε 1) (ε 2)), lt_min (hε0 0) (lt_min (hε0 1) (hε0 2)),
    le_trans (min_le_left _ _) (hε1 0), fun δ hδ hδe j => ?_⟩
  exact hε2 j δ hδ (le_trans hδe (hmin j))

/-- the zero of `p + s (q - p)` at `p / (p - q)` -/
theorem zero_at (p q : ℚ) (h : p - q ≠ 0) : p + p / (p - q) * (q - p) = 0 := by
  have e : p / (p - q) * (q - p) = -p := by
    rw [div_mul_eq_mul_div, div_eq_iff h]; ring
  rw [e]; ring

/-- Facts about an affine function `f(s) = p + s (q - p)` with `p < 0` and `f(s) > 0` at some `s > 0`:
    it increases, its zero `p / (p - q)` lies in `(0, s)` and it is a zero of `f`. -/
theorem entry_zero (p q s : ℚ) (hp : p < 0) (hs : 0 < s) (hin : 0 < p + s * (q - p)) :
    0 < q - p ∧ 0 < p / (p - q) ∧ p / (p - q) < s ∧ p + p / (p - q) * (q - p) = 0 := by
  have hqp : 0 < q - p := by
    by_contra h
    push_neg at h
    nlinarith [mul_nonneg hs.le (neg_nonneg.2 h)]
  have hpq : p - q < 0 := by linarith
  refine ⟨hqp, div_pos_of_neg_of_neg hp hpq, ?_, zero_at p q hpq.ne⟩
  rw [div_lt_iff_of_neg hpq]
  nlinarith

/-- **Entry.**  Let `f_j(s) = p j + s (q j - p j)`.  Suppose `f_j(s) > 0` for all `j` at some `0 < s ≤ 1`, and some
    `p k < 0`.  Then some `f_m` has a zero `z` in `(0, s)` at which `f_m` is negative at `0` and positive at `1`,
    and the other two `f_j` are strictly positive at `z`.  The side `m` is the one whose zero is the last one before
    `s` (largest zero among the `f_j` negative at `0`); `hcorner` makes the other zeros strict. -/
theorem entry_alg (p q : Fin 3 → ℚ) (s : ℚ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hin : ∀ j, 0 < p j + s * (q j - p j)) (hout : ∃ k, p k < 0)
    (hcorner : ∀ t : ℚ, 0 < t → t < 1 → ∀ j k : Fin 3, j ≠ k →
      p j + t * (q j - p j) = 0 → p k + t * (q k - p k) ≠ 0) :
    ∃ m : Fin 3, ∃ z : ℚ, 0 < z ∧ z < s ∧ p m < 0 ∧ 0 < q m ∧ p m + z * (q m - p m) = 0 ∧
      ∀ j : Fin 3, j ≠ m → 0 < p j + z * (q j - p j) := by
  classical
  obtain ⟨k0, hk0⟩ := hout
  have hne : (Finset.univ.filter (fun m => p m < 0)).Nonempty :=
    ⟨k0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0⟩⟩
  obtain ⟨m0, hm0, hmax⟩ := Finset.exists_max_image _ (fun m => p m / (p m - q m)) hne
  have hp0 : p m0 < 0 := (Finset.mem_filter.1 hm0).2
  obtain ⟨-, hz0, hzs, hzeq⟩ := entry_zero (p m0) (q m0) s hp0 hs0 (hin m0)
  set z := p m0 / (p m0 - q m0) with hz
  have hz1 : z < 1 := by linarith
  have hq0 : 0 < q m0 := by
    nlinarith [mul_pos (neg_pos.2 hp0) (show (0:ℚ) < 1 - z by linarith)]
  refine ⟨m0, z, hz0, hzs, hp0, hq0, hzeq, ?_⟩
  intro j hj
  by_cases hpj : p j < 0
  · have hj' : j ∈ Finset.univ.filter (fun m => p m < 0) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hpj⟩
    have hle : p j / (p j - q j) ≤ z := hmax j hj'
    obtain ⟨hqpj, -, -, hzj⟩ := entry_zero (p j) (q j) s hpj hs0 (hin j)
    -- the affine function `f_j` vanishes at its own zero `zj`, so `f_j(z) = (z - zj) (q j - p j)`
    have hid : p j + z * (q j - p j) = (z - p j / (p j - q j)) * (q j - p j) := by
      linear_combination hzj
    have hpos : 0 < z - p j / (p j - q j) := by
      rcases (show (0:ℚ) ≤ z - p j / (p j - q j) by linarith).lt_or_eq with h | h
      · exact h
      · exfalso
        have hjz : p j + z * (q j - p j) = 0 := by
          rw [hid, ← h]; ring
        exact hcorner z hz0 hz1 j m0 hj hjz hzeq
    rw [hid]
    exact mul_pos hpos hqpj
  · have hpj' : 0 ≤ p j := not_lt.1 hpj
    -- `s f_j(z) = (s - z) p j + z f_j(s)`, a sum of nonnegative and positive terms
    have key : s * (p j + z * (q j - p j)) = (s - z) * p j + z * (p j + s * (q j - p j)) := by ring
    have h1 : 0 ≤ (s - z) * p j := mul_nonneg (by linarith) hpj'
    have h2 : 0 < z * (p j + s * (q j - p j)) := mul_pos hz0 (hin j)
    have h3 : 0 < s * (p j + z * (q j - p j)) := by rw [key]; linarith
    exact pos_of_mul_pos_right h3 hs0.le

/-- **Exit.**  The mirror image of `entry_alg`: the segment leaves the region `f > 0` through a zero `z` in `(s, 1)`. -/
theorem exit_alg (p q : Fin 3 → ℚ) (s : ℚ) (hs0 : 0 < s) (hs1 : s < 1)
    (hin : ∀ j, 0 < p j + s * (q j - p j)) (hout : ∃ k, q k < 0)
    (hcorner : ∀ t : ℚ, 0 < t → t < 1 → ∀ j k : Fin 3, j ≠ k →
      p j + t * (q j - p j) = 0 → p k + t * (q k - p k) ≠ 0) :
    ∃ m : Fin 3, ∃ z : ℚ, s < z ∧ z < 1 ∧ q m < 0 ∧ 0 < p m ∧ p m + z * (q m - p m) = 0 ∧
      ∀ j : Fin 3, j ≠ m → 0 < p j + z * (q j - p j) := by
  have hin' : ∀ j, 0 < q j + (1 - s) * (p j - q j) := by
    intro j
    have e : q j + (1 - s) * (p j - q j) = p j + s * (q j - p j) := by ring
    rw [e]; exact hin j
  have hcorner' : ∀ t : ℚ, 0 < t → t < 1 → ∀ j k : Fin 3, j ≠ k →
      q j + t * (p j - q j) = 0 → q k + t * (p k - q k) ≠ 0 := by
    intro t ht0 ht1 j k hjk h0
    have e : ∀ i : Fin 3, q i + t * (p i - q i) = p i + (1 - t) * (q i - p i) :=
      fun i => by ring
    rw [e k]
    rw [e j] at h0
    exact hcorner (1 - t) (by linarith) (by linarith) j k hjk h0
  obtain ⟨m, z', hz0, hzs, hm, hpm, hzeq, hoth⟩ :=
    entry_alg q p (1 - s) (by linarith) (by linarith) hin' hout hcorner'
  refine ⟨m, 1 - z', by linarith, by linarith, hm, hpm, ?_, ?_⟩
  · linear_combination hzeq
  · intro j hj
    have e : p j + (1 - z') * (q j - p j) = q j + z' * (p j - q j) := by ring
    rw [e]; exact hoth j hj

/-- `j` is the only coordinate that vanishes at `s`: `f_j(s) = 0` and the other two are positive -/
abbrev Zp (p q : Fin 3 → ℚ) (j : Fin 3) (s : ℚ) : Prop :=
  p j + s * (q j - p j) = 0 ∧ ∀ i : Fin 3, i ≠ j → 0 < p i + s * (q i - p i)

/-- **Three sides are impossible.**  Three distinct coordinates cannot each vanish with the other two positive
    (`three_sides` of `Prof.lean`, with the indices in any order). -/
theorem three_Zp (p q : Fin 3 → ℚ) (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (sa sb sc : ℚ) (ha : Zp p q a sa) (hb : Zp p q b sb) (hc : Zp p q c sc) : False :=
  three_sides (p a) (p b) (p c) (q a) (q b) (q c) sa sb sc
    ⟨ha.1, ha.2 b (Ne.symm hab), ha.2 c (Ne.symm hac)⟩
    ⟨hb.1, hb.2 a hab, hb.2 c (Ne.symm hbc)⟩
    ⟨hc.1, hc.2 a hac, hc.2 b hbc⟩

/-! ## 2. The sides of the drawn triangle along a segment -/

section geom
variable {α β : ℚ} {a b c : Pt}

/-- **No corner.**  No interior point of the segment `(u, v)` lies on two sides of the triangle. -/
abbrev NoCorner (α β : ℚ) (a b c : Pt) (u v : Pt) : Prop :=
  ∀ t : ℚ, 0 < t → t < 1 → ∀ j k : Fin 3, j ≠ k →
    cd α β a b c j (lerp3 u v t) = 0 → cd α β a b c k (lerp3 u v t) ≠ 0

/-- **1. Side criterion.**  The segment crosses side `i` iff `cd i` has strictly opposite signs at the ends and the
    other two coordinates are strictly positive at the zero of `cd i`. -/
theorem side_iff (hO : Odet α β a b c ≠ 0) (i : Fin 3) (u v : Pt) :
    (xing α β (u, v) (sideE a b c i)).isSome ↔
      cd α β a b c i u * cd α β a b c i v < 0 ∧
      ∀ j : Fin 3, j ≠ i →
        0 < cd α β a b c j (lerp3 u v (cd α β a b c i u / (cd α β a b c i u - cd α β a b c i v))) := by
  fin_cases i
  · show (xing α β (u, v) (c, b)).isSome ↔ _
    rw [xing_R_iff hO]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun j hj => ?_⟩
      fin_cases j
      · exact absurd rfl hj
      · exact h3
      · exact h2
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2 2 (by decide), h2 1 (by decide)⟩
  · show (xing α β (u, v) (a, c)).isSome ↔ _
    rw [xing_L_iff hO]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun j hj => ?_⟩
      fin_cases j
      · exact h2
      · exact absurd rfl hj
      · exact h3
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2 0 (by decide), h2 2 (by decide)⟩
  · show (xing α β (u, v) (a, b)).isSome ↔ _
    rw [xing_B_iff hO]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun j hj => ?_⟩
      fin_cases j
      · exact h2
      · exact h3
      · exact absurd rfl hj
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2 0 (by decide), h2 1 (by decide)⟩

/-- A crossed side gives a point of the segment with all three coordinates positive. -/
theorem cross_enters (hO : Odet α β a b c ≠ 0) (i : Fin 3) (u v : Pt)
    (h : (xing α β (u, v) (sideE a b c i)).isSome) :
    ∃ s : ℚ, 0 < s ∧ s < 1 ∧ ∀ j : Fin 3, 0 < cd α β a b c j (lerp3 u v s) := by
  obtain ⟨hp, hoth⟩ := (side_iff hO i u v).1 h
  have hden : cd α β a b c i u - cd α β a b c i v ≠ 0 := by
    intro h0
    have hv : cd α β a b c i v = cd α β a b c i u := by linarith
    rw [hv] at hp; nlinarith [sq_nonneg (cd α β a b c i u)]
  set s0 := cd α β a b c i u / (cd α β a b c i u - cd α β a b c i v) with hs0def
  have hs0 : 0 < s0 ∧ s0 < 1 := by
    refine (unit_iff hden).2 ?_
    have e : cd α β a b c i u * (cd α β a b c i u - (cd α β a b c i u - cd α β a b c i v))
        = cd α β a b c i u * cd α β a b c i v := by ring
    rw [e]; exact hp
  have hz0 : cd α β a b c i (lerp3 u v s0) = 0 := by
    rw [cd_lerp]; exact zero_at _ _ hden
  -- an endpoint of the segment where `cd i` is positive
  obtain ⟨e, he0, he1, hepos⟩ : ∃ e : ℚ, 0 ≤ e ∧ e ≤ 1 ∧ 0 < cd α β a b c i (lerp3 u v e) := by
    by_cases hu : 0 < cd α β a b c i u
    · exact ⟨0, le_refl _, zero_le_one, by rw [cd_lerp]; linarith⟩
    · exact ⟨1, zero_le_one, le_refl _, by rw [cd_lerp]; nlinarith⟩
  have hA : ∀ j : Fin 3, 0 ≤ cd α β a b c j (lerp3 u v s0) := by
    intro j
    by_cases hji : j = i
    · rw [hji]; exact hz0.ge
    · exact (hoth j hji).le
  have hAB : ∀ j : Fin 3, 0 < cd α β a b c j (lerp3 u v s0) ∨ 0 < cd α β a b c j (lerp3 u v e) := by
    intro j
    by_cases hji : j = i
    · rw [hji]; exact Or.inr hepos
    · exact Or.inl (hoth j hji)
  obtain ⟨ε, hε0, hε1, hεpos⟩ := three_small (fun j => cd α β a b c j (lerp3 u v s0))
    (fun j => cd α β a b c j (lerp3 u v e)) hA hAB
  have hs1 : 0 < (1 - ε) * s0 + ε * e := by
    have h1 := mul_pos (show (0:ℚ) < 1 - ε by linarith) hs0.1
    have h2 := mul_nonneg hε0.le he0
    linarith
  have hs2 : (1 - ε) * s0 + ε * e < 1 := by
    have h1 := mul_lt_mul_of_pos_left hs0.2 (show (0:ℚ) < 1 - ε by linarith)
    have h2 := mul_le_of_le_one_right hε0.le he1
    linarith
  refine ⟨(1 - ε) * s0 + ε * e, hs1, hs2, fun j => ?_⟩
  rw [cd_comb]
  exact hεpos ε hε0 le_rfl j

/-- The zero of a coordinate with the other two positive gives a crossing of that side. -/
theorem side_of_zero (hO : Odet α β a b c ≠ 0) (i : Fin 3) (u v : Pt) (z : ℚ)
    (hp : cd α β a b c i u * cd α β a b c i v < 0)
    (h0 : cd α β a b c i (lerp3 u v z) = 0)
    (hpos : ∀ j : Fin 3, j ≠ i → 0 < cd α β a b c j (lerp3 u v z)) :
    (xing α β (u, v) (sideE a b c i)).isSome := by
  have hden : cd α β a b c i u - cd α β a b c i v ≠ 0 := by
    intro h0'
    have hv : cd α β a b c i v = cd α β a b c i u := by linarith
    rw [hv] at hp; nlinarith [sq_nonneg (cd α β a b c i u)]
  have hz : z = cd α β a b c i u / (cd α β a b c i u - cd α β a b c i v) := by
    rw [cd_lerp] at h0
    rw [eq_div_iff hden]
    linear_combination -h0
  rw [side_iff hO i u v]
  refine ⟨hp, fun j hj => ?_⟩
  rw [← hz]
  exact hpos j hj

/-- The zero data of a crossed side, in the form used by `three_Zp`. -/
theorem Zp_of_side (hO : Odet α β a b c ≠ 0) (k : Fin 3) (u v : Pt)
    (hk : (xing α β (u, v) (sideE a b c k)).isSome) :
    Zp (fun j => cd α β a b c j u) (fun j => cd α β a b c j v) k
      (cd α β a b c k u / (cd α β a b c k u - cd α β a b c k v)) := by
  obtain ⟨hp, hoth⟩ := (side_iff hO k u v).1 hk
  have hden : cd α β a b c k u - cd α β a b c k v ≠ 0 := by
    intro h0
    have hv : cd α β a b c k v = cd α β a b c k u := by linarith
    rw [hv] at hp; nlinarith [sq_nonneg (cd α β a b c k u)]
  refine ⟨zero_at _ _ hden, fun j hj => ?_⟩
  have := hoth j hj
  rw [cd_lerp] at this
  exact this

/-- A zero of `cd m` on the segment with the other two coordinates positive, in the form used by `three_Zp`. -/
theorem Zp_of_lerp (m : Fin 3) (u v : Pt) (z : ℚ) (h0 : cd α β a b c m (lerp3 u v z) = 0)
    (hpos : ∀ j : Fin 3, j ≠ m → 0 < cd α β a b c j (lerp3 u v z)) :
    Zp (fun j => cd α β a b c j u) (fun j => cd α β a b c j v) m z := by
  refine ⟨?_, fun j hj => ?_⟩
  · have := h0
    rw [cd_lerp] at this
    exact this
  · have := hpos j hj
    rw [cd_lerp] at this
    exact this

/-- **Entry point.**  A strictly inside point of the segment and an outside end give a crossed side whose
    crossing point lies between the end `u` and the inside point. -/
theorem entry_cd (u v : Pt) (s : ℚ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hin : ∀ j : Fin 3, 0 < cd α β a b c j (lerp3 u v s))
    (hout : ∃ k : Fin 3, cd α β a b c k u < 0)
    (hc : NoCorner α β a b c u v) :
    ∃ m : Fin 3, ∃ z : ℚ, 0 < z ∧ z < s ∧ cd α β a b c m u < 0 ∧ 0 < cd α β a b c m v ∧
      cd α β a b c m (lerp3 u v z) = 0 ∧
      ∀ j : Fin 3, j ≠ m → 0 < cd α β a b c j (lerp3 u v z) := by
  obtain ⟨m, z, hz0, hzs, hp, hq, hzero, hoth⟩ := entry_alg (fun j => cd α β a b c j u)
    (fun j => cd α β a b c j v) s hs0 hs1
    (fun j => by have h := hin j; rw [cd_lerp] at h; exact h) hout
    (fun t ht0 ht1 j k hjk h0 => by
      have h0' : cd α β a b c j (lerp3 u v t) = 0 := by rw [cd_lerp]; exact h0
      have := hc t ht0 ht1 j k hjk h0'
      rw [cd_lerp] at this
      exact this)
  refine ⟨m, z, hz0, hzs, hp, hq, ?_, fun j hj => ?_⟩
  · rw [cd_lerp]; exact hzero
  · rw [cd_lerp]; exact hoth j hj

/-- **Exit point.**  The mirror image of `entry_cd`. -/
theorem exit_cd (u v : Pt) (s : ℚ) (hs0 : 0 < s) (hs1 : s < 1)
    (hin : ∀ j : Fin 3, 0 < cd α β a b c j (lerp3 u v s))
    (hout : ∃ k : Fin 3, cd α β a b c k v < 0)
    (hc : NoCorner α β a b c u v) :
    ∃ m : Fin 3, ∃ z : ℚ, s < z ∧ z < 1 ∧ cd α β a b c m v < 0 ∧ 0 < cd α β a b c m u ∧
      cd α β a b c m (lerp3 u v z) = 0 ∧
      ∀ j : Fin 3, j ≠ m → 0 < cd α β a b c j (lerp3 u v z) := by
  obtain ⟨m, z, hzs, hz1, hq, hp, hzero, hoth⟩ := exit_alg (fun j => cd α β a b c j u)
    (fun j => cd α β a b c j v) s hs0 hs1
    (fun j => by have h := hin j; rw [cd_lerp] at h; exact h) hout
    (fun t ht0 ht1 j k hjk h0 => by
      have h0' : cd α β a b c j (lerp3 u v t) = 0 := by rw [cd_lerp]; exact h0
      have := hc t ht0 ht1 j k hjk h0'
      rw [cd_lerp] at this
      exact this)
  refine ⟨m, z, hzs, hz1, hq, hp, ?_, fun j hj => ?_⟩
  · rw [cd_lerp]; exact hzero
  · rw [cd_lerp]; exact hoth j hj

/-- A strictly inside point of the segment forces a crossing (the entry point). -/
theorem inside_cross (hO : Odet α β a b c ≠ 0) (u v : Pt) (s : ℚ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hin : ∀ j : Fin 3, 0 < cd α β a b c j (lerp3 u v s))
    (hout : ∃ k : Fin 3, cd α β a b c k u < 0) (hc : NoCorner α β a b c u v) :
    ∃ i : Fin 3, (xing α β (u, v) (sideE a b c i)).isSome := by
  obtain ⟨m, z, -, -, hp, hq, hzero, hoth⟩ := entry_cd u v s hs0 hs1 hin hout hc
  exact ⟨m, side_of_zero hO m u v z (mul_neg_of_neg_of_pos hp hq) hzero hoth⟩

/-- **3. Two sides.**  Both ends outside the closed triangle, no interior corner: the crossed sides are none, or
    exactly two. -/
theorem two_sides (hO : Odet α β a b c ≠ 0) (u v : Pt)
    (hu : ∃ k : Fin 3, cd α β a b c k u < 0) (hv : ∃ k : Fin 3, cd α β a b c k v < 0)
    (hc : NoCorner α β a b c u v) :
    (∀ i : Fin 3, ¬ (xing α β (u, v) (sideE a b c i)).isSome) ∨
    ∃ i j : Fin 3, i ≠ j ∧ (xing α β (u, v) (sideE a b c i)).isSome ∧
      (xing α β (u, v) (sideE a b c j)).isSome ∧
      ∀ k : Fin 3, (xing α β (u, v) (sideE a b c k)).isSome → k = i ∨ k = j := by
  by_cases hex : ∃ i : Fin 3, (xing α β (u, v) (sideE a b c i)).isSome
  · right
    obtain ⟨i0, hi0⟩ := hex
    obtain ⟨s, hs0, hs1, hin⟩ := cross_enters hO i0 u v hi0
    obtain ⟨m1, z1, hz1, hz1s, hp1, hq1, hzero1, hoth1⟩ := entry_cd u v s hs0 hs1.le hin hu hc
    obtain ⟨m2, z2, hz2s, hz2, hq2, hp2, hzero2, hoth2⟩ := exit_cd u v s hs0 hs1 hin hv hc
    -- the entry and the exit side are different: a single affine coordinate has one zero
    have hne : m1 ≠ m2 := by
      intro h
      rw [← h] at hzero2
      rw [cd_lerp] at hzero1 hzero2
      have h3 : (z2 - z1) * (cd α β a b c m1 v - cd α β a b c m1 u) = 0 := by
        linear_combination hzero2 - hzero1
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · have h5 : cd α β a b c m1 u = 0 := by
          rw [h4, mul_zero, add_zero] at hzero1
          exact hzero1
        linarith
    have hc1 := side_of_zero hO m1 u v z1 (mul_neg_of_neg_of_pos hp1 hq1) hzero1 hoth1
    have hc2 := side_of_zero hO m2 u v z2 (mul_neg_of_pos_of_neg hp2 hq2) hzero2 hoth2
    refine ⟨m1, m2, hne, hc1, hc2, fun k hk => ?_⟩
    by_contra hk'
    push_neg at hk'
    obtain ⟨hk1, hk2⟩ := hk'
    exact three_Zp _ _ k m1 m2 hk1 hk2 hne _ z1 z2 (Zp_of_side hO k u v hk)
      (Zp_of_lerp m1 u v z1 hzero1 hoth1) (Zp_of_lerp m2 u v z2 hzero2 hoth2)
  · left
    intro i hi
    exact hex ⟨i, hi⟩

/-- **4. One side.**  `v` strictly inside, `u` strictly outside, no interior corner: exactly one side is crossed. -/
theorem one_side (hO : Odet α β a b c ≠ 0) (u v : Pt)
    (hu : ∃ k : Fin 3, cd α β a b c k u < 0) (hv : ∀ k : Fin 3, 0 < cd α β a b c k v)
    (hc : NoCorner α β a b c u v) :
    ∃ i : Fin 3, (xing α β (u, v) (sideE a b c i)).isSome ∧
      ∀ k : Fin 3, (xing α β (u, v) (sideE a b c k)).isSome → k = i := by
  have hin : ∀ j : Fin 3, 0 < cd α β a b c j (lerp3 u v 1) := by
    intro j
    rw [cd_lerp]
    have := hv j
    linarith
  obtain ⟨m, z, -, -, hp, hq, hzero, hoth⟩ := entry_cd u v 1 one_pos le_rfl hin hu hc
  have hm := side_of_zero hO m u v z (mul_neg_of_neg_of_pos hp hq) hzero hoth
  refine ⟨m, hm, fun k hk => ?_⟩
  by_contra hkm
  have hk' := (side_iff hO k u v).1 hk
  have hm' := (side_iff hO m u v).1 hm
  have hz_k : cd α β a b c k (lerp3 u v (cd α β a b c k u / (cd α β a b c k u - cd α β a b c k v))) = 0 := by
    rw [cd_lerp]; exact (Zp_of_side hO k u v hk).1
  have hz_m : cd α β a b c m (lerp3 u v (cd α β a b c m u / (cd α β a b c m u - cd α β a b c m v))) = 0 := by
    rw [cd_lerp]; exact (Zp_of_side hO m u v hm).1
  have hf := two_feet_slope u v k m hkm _ _ hz_k hk'.2 hz_m hm'.2
  have hku : cd α β a b c k u < 0 := by nlinarith [hv k, hk'.1]
  have hfk : cd α β a b c k u - cd α β a b c k v < 0 := by linarith [hv k]
  have hfm : cd α β a b c m u - cd α β a b c m v < 0 := by linarith [hv m]
  have := mul_pos_of_neg_of_neg hfk hfm
  linarith

end geom

end Lean42
