/- The sense of a crossing. A crossing of two pieces of levels at least 1 apart can be in the wrong order only in
the structure whose sign is that of the angle from the upper piece to the lower one. In a chain whose strands have
to change sides, the directions at both ends turn the same way (`Chain.Crosses`), so one of the two structures has
no wrong crossing in either end cell, and none in an inner cell once equal directions are separated in that sense.

`Chain.Crosses` is the criterion of the planar picture; that it is the right criterion is checked only when the
curve is built. -/
import Lattice.Chain

namespace Lattice

/-- **One structure never sees a wrong order.** `δ = φs - φt - k` is the angle from the upper piece to the lower
one. If `σ δ` lies in `[-1/2, 0)`, the lower piece is below. -/
theorem below_of_sense (σ ms mt φs φt c : ℝ) (hσ : σ = 1 ∨ σ = -1) (g : 1 ≤ mt - ms) (k : ℤ)
    (lo : -(1/2) ≤ σ * (φs - φt - k)) (hi : σ * (φs - φt - k) < 0) :
    height σ ms φs c < height σ mt φt c := by
  by_contra w
  push_neg at w
  have s := (height_mem σ ms φs c).2
  have t := (height_mem σ mt φt c).1
  obtain ⟨i, hi'⟩ := height_congr σ ms φs c
  obtain ⟨j, hj'⟩ := height_congr σ mt φt c
  obtain ⟨u, hu⟩ : ∃ u : ℤ, (u:ℝ) = σ * k := by
    rcases hσ with h | h
    · exact ⟨k, by rw [h, one_mul]⟩
    · exact ⟨-k, by rw [h]; push_cast; ring⟩
  -- the difference of the heights is `σ δ` plus an integer, and lies in `[0, 1/2]`
  set z : ℤ := i - j + u with hz
  have e : height σ ms φs c - height σ mt φt c = σ * (φs - φt - k) + z := by
    rw [hi', hj', hz]; push_cast; rw [hu]; ring
  have z0 : (0:ℝ) < z := by linarith
  have z1 : (z:ℝ) < 1 := by linarith
  have a : 0 < z := by exact_mod_cast z0
  have b : z < 1 := by exact_mod_cast z1
  omega

/-- perpendicular pieces are never in the wrong order, in either structure -/
theorem below_of_perp (σ ms mt φs φt c : ℝ) (hσ : σ = 1 ∨ σ = -1) (g : 1 ≤ mt - ms) (k : ℤ)
    (perp : φs - φt = 1/2 + k) : height σ ms φs c < height σ mt φt c := by
  rcases hσ with h | h
  · refine below_of_sense σ ms mt φs φt c (Or.inl h) g (k+1) ?_ ?_ <;> rw [h] <;> push_cast <;> linarith
  · refine below_of_sense σ ms mt φs φt c (Or.inr h) g k ?_ ?_ <;> rw [h] <;> linarith

/-- a small change of the direction changes the height by the same amount, away from the ends of the window -/
theorem height_perturb (σ m φ c ε : ℝ) (hσ : σ = 1 ∨ σ = -1) (N : ℤ) (a : (N:ℝ) - 1 + |ε| < c + m / 2 - σ * φ)
    (b : c + m / 2 - σ * φ ≤ N - |ε|) : height σ m (φ + ε) c = height σ m φ c + σ * ε := by
  have e : |σ * ε| = |ε| := by rcases hσ with h | h <;> simp [h]
  have l := neg_abs_le (σ * ε)
  have u := le_abs_self (σ * ε)
  rw [e] at l u
  have p := abs_nonneg ε
  have c1 : ⌈c + m / 2 - σ * φ⌉ = N := by
    rw [Int.ceil_eq_iff]; constructor <;> linarith
  have c2 : ⌈c + m / 2 - σ * (φ + ε)⌉ = N := by
    rw [Int.ceil_eq_iff, mul_add]; constructor <;> linarith
  unfold height
  rw [c1, c2]; ring

/-! ### The sense of a chain -/

/-- the direction from the side `p` to the side `h` against that from `p'` to `h'`: `1` if it is turned to the
left, `-1` if to the right -/
def senseOf (q q' : ℕ) : ℤ := if ((q:ℤ) - q') % 8 < 4 then 1 else -1

theorem senseOf_cases (q q' : ℕ) : senseOf q q' = 1 ∨ senseOf q q' = -1 := by
  unfold senseOf; split <;> simp

/-- the structure opposite to the sense of two pieces sees them in the right order -/
theorem not_wrong_of_dirs (c : ℝ) (ks kt : ℤ) (ds dt : ℤ) (qs qt : ℕ) (g : (1:ℝ) ≤ (kt + dt / 2) - (ks + ds / 2))
    (r : ((qs:ℤ) - qt) % 8 = 1 ∨ ((qs:ℤ) - qt) % 8 = 2 ∨ ((qs:ℤ) - qt) % 8 = 6 ∨ ((qs:ℤ) - qt) % 8 = 7) :
    height (-senseOf qs qt : ℤ) (ks + ds / 2) (qs / 4) c < height (-senseOf qs qt : ℤ) (kt + dt / 2) (qt / 4) c := by
  have hσ : ((-senseOf qs qt : ℤ) : ℝ) = 1 ∨ ((-senseOf qs qt : ℤ) : ℝ) = -1 := by
    rcases senseOf_cases qs qt with h | h <;> rw [h] <;> simp
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (qs:ℤ) - qt = ((qs:ℤ) - qt) % 8 + 8 * j :=
    ⟨((qs:ℤ) - qt) / 8, (Int.emod_add_mul_ediv _ _).symm⟩
  have key : ∀ (r : ℤ), ((qs:ℤ) - qt) % 8 = r → (qs:ℝ) / 4 - qt / 4 = r / 4 + 2 * j := fun r h => by
    rw [h] at hj
    have : (qs:ℝ) - qt = r + 8 * j := by exact_mod_cast hj
    linarith
  rcases r with h | h | h | h
  all_goals have d := key _ h
  all_goals have s : senseOf qs qt = (if ((qs:ℤ) - qt) % 8 < 4 then 1 else -1) := rfl
  all_goals rw [h] at s
  · rw [if_pos (by omega)] at s
    refine below_of_sense _ _ _ _ _ c hσ g (2 * j) ?_ ?_ <;> rw [s, d] <;> push_cast <;> linarith
  · rw [if_pos (by omega)] at s
    refine below_of_sense _ _ _ _ _ c hσ g (2 * j) ?_ ?_ <;> rw [s, d] <;> push_cast <;> linarith
  · rw [if_neg (by omega)] at s
    refine below_of_sense _ _ _ _ _ c hσ g (2 * j + 2) ?_ ?_ <;> rw [s, d] <;> push_cast <;> linarith
  · rw [if_neg (by omega)] at s
    refine below_of_sense _ _ _ _ _ c hσ g (2 * j + 2) ?_ ?_ <;> rw [s, d] <;> push_cast <;> linarith

/-- two pieces with a common side, the other sides different: their directions differ by 1/4 or 1/2 -/
theorem dirs_end : ∀ ps pt h : Step, ps.val < 4 → pt.val < 4 → h.val < 4 → ps ≠ pt → h ≠ ps.opp → h ≠ pt.opp →
    ((qdir ps h : ℤ) - qdir pt h) % 8 = 1 ∨ ((qdir ps h : ℤ) - qdir pt h) % 8 = 2 ∨
    ((qdir ps h : ℤ) - qdir pt h) % 8 = 6 ∨ ((qdir ps h : ℤ) - qdir pt h) % 8 = 7 := by decide +kernel

theorem dirs_exit : ∀ p hs ht : Step, p.val < 4 → hs.val < 4 → ht.val < 4 → hs ≠ ht → hs ≠ p.opp → ht ≠ p.opp →
    ((qdir p hs : ℤ) - qdir p ht) % 8 = 1 ∨ ((qdir p hs : ℤ) - qdir p ht) % 8 = 2 ∨
    ((qdir p hs : ℤ) - qdir p ht) % 8 = 6 ∨ ((qdir p hs : ℤ) - qdir p ht) % 8 = 7 := by decide +kernel

/-- columns are disjoint: the levels of the two strands differ by at least 1 -/
theorem gap_one {ks kt ds dt : ℤ} (h : max ks (ks + ds) < min kt (kt + dt)) :
    (1:ℝ) ≤ (kt + dt / 2) - (ks + ds / 2) := by
  simp only [max_lt_iff, lt_min_iff] at h
  have : (2:ℤ) ≤ 2 * kt + dt - (2 * ks + ds) := by omega
  have : (2:ℝ) ≤ 2 * kt + dt - (2 * ks + ds) := by exact_mod_cast this
  linarith

/-- the last cell of the list, with its levels and the sides by which the strands enter it -/
def lastData : ℤ → ℤ → Step → Step → Cell → List Cell → ℤ × ℤ × Step × Step × Cell
  | ks, kt, ps, pt, c, [] => (ks, kt, ps, pt, c)
  | ks, kt, _, _, c, d :: rest => lastData (ks + c.ds) (kt + c.dt) c.hs c.ht d rest

theorem columns_last : ∀ (rest : List Cell) (ks kt : ℤ) (ps pt : Step) (c : Cell), Columns ks kt (c :: rest) →
    let L := lastData ks kt ps pt c rest
    max L.1 (L.1 + L.2.2.2.2.ds) < min L.2.1 (L.2.1 + L.2.2.2.2.dt) := by
  intro rest
  induction rest with
  | nil => intro ks kt ps pt c col; exact col.1
  | cons d rest ih =>
    intro ks kt ps pt c col
    exact ih (ks + c.ds) (kt + c.dt) c.hs c.ht d col.2

/-- the exits of the last cell differ, and the two strands enter it by the same side -/
theorem shape_last : ∀ (rest : List Cell) (ks kt : ℤ) (ps pt : Step) (c : Cell), Shape (c :: rest) →
    let L := lastData ks kt ps pt c rest
    L.2.2.2.2.hs ≠ L.2.2.2.2.ht ∧ L.2.2.2.2 ∈ c :: rest ∧
      (rest ≠ [] → L.2.2.1 = L.2.2.2.1 ∧ ∃ d ∈ c :: rest, L.2.2.1 = d.hs) := by
  intro rest
  induction rest with
  | nil => intro ks kt ps pt c sh; exact ⟨sh, List.mem_cons_self .., fun h => absurd rfl h⟩
  | cons d rest ih =>
    intro ks kt ps pt c sh
    have r := ih (ks + c.ds) (kt + c.dt) c.hs c.ht d sh.2
    refine ⟨r.1, List.mem_cons_of_mem _ r.2.1, fun _ => ?_⟩
    cases rest with
    | nil => exact ⟨sh.1, c, List.mem_cons_self .., rfl⟩
    | cons e rest =>
      obtain ⟨a, f, m, q⟩ := r.2.2 (by simp)
      exact ⟨a, f, List.mem_cons_of_mem _ m, q⟩

namespace Chain
variable (X : Chain)

/-- **The strands have to change sides:** the two directions in the first cell and in the last cell are turned the
same way. `c, rest` are the cells. -/
def Crosses (c : Cell) (rest : List Cell) : Prop :=
  let L := lastData X.ks X.kt X.ps X.pt c rest
  senseOf (qdir X.ps c.hs) (qdir X.pt c.ht)
    = senseOf (qdir L.2.2.1 L.2.2.2.2.hs) (qdir L.2.2.2.1 L.2.2.2.2.ht)

/-- **The same-sense claim.** In a chain whose strands have to change sides, one of the two structures sees neither
end cell in the wrong order, for any `x`. (Neither end cell is a reversal: a reversal has no piece.) -/
theorem same_sense (v : X.Valid) (c : Cell) (rest : List Cell) (cells : X.cells = c :: rest)
    (cr : X.Crosses c rest) (firstS : c.hs ≠ X.ps.opp) (firstT : c.ht ≠ X.pt.opp)
    (lastS : let L := lastData X.ks X.kt X.ps X.pt c rest; L.2.2.2.2.hs ≠ L.2.2.1.opp)
    (lastT : let L := lastData X.ks X.kt X.ps X.pt c rest; L.2.2.2.2.ht ≠ L.2.2.2.1.opp) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ x : ℝ, ¬Wrong σ x X.ks X.kt X.ps X.pt c ∧
      (let L := lastData X.ks X.kt X.ps X.pt c rest; ¬Wrong σ x L.1 L.2.1 L.2.2.1 L.2.2.2.1 L.2.2.2.2) ∧
      ¬WrongAll σ x X.ks X.kt X.ps X.pt X.cells := by
  have long := v.long
  have col := v.columns
  have sh := v.shape
  rw [cells] at long col sh
  have ne : rest ≠ [] := by
    rintro rfl; simp at long
  have h0 : c.hs = c.ht := by
    cases rest with
    | nil => exact absurd rfl ne
    | cons d r => exact sh.1
  have hc := v.horS.2 c (by rw [cells]; exact List.mem_cons_self ..)
  set σ := -senseOf (qdir X.ps c.hs) (qdir X.pt c.ht) with hσ
  have s1 : σ = 1 ∨ σ = -1 := by
    rcases senseOf_cases (qdir X.ps c.hs) (qdir X.pt c.ht) with h | h <;> rw [hσ, h] <;> simp
  refine ⟨σ, s1, fun x => ?_⟩
  have first : ¬Wrong σ x X.ks X.kt X.ps X.pt c := by
    refine not_le.2 (not_wrong_of_dirs x X.ks X.kt c.ds c.dt _ _ (gap_one col.1) ?_)
    rw [← h0]
    exact dirs_end _ _ _ v.horS.1 v.horT.1 hc v.diverge firstS (h0 ▸ firstT)
  refine ⟨first, ?_, fun w => first ?_⟩
  swap
  · rw [cells] at w; exact w.1
  obtain ⟨hne, mem, com⟩ := shape_last rest X.ks X.kt X.ps X.pt c sh
  obtain ⟨p, d, dm, q⟩ := com ne
  have e : σ = -senseOf (qdir (lastData X.ks X.kt X.ps X.pt c rest).2.2.1
      (lastData X.ks X.kt X.ps X.pt c rest).2.2.2.2.hs)
      (qdir (lastData X.ks X.kt X.ps X.pt c rest).2.2.2.1 (lastData X.ks X.kt X.ps X.pt c rest).2.2.2.2.ht) := by
    rw [hσ]; exact congrArg _ cr
  rw [e]
  refine not_le.2 (not_wrong_of_dirs x _ _ _ _ _ _ (gap_one (columns_last rest X.ks X.kt X.ps X.pt c col)) ?_)
  change (lastData X.ks X.kt X.ps X.pt c rest).2.2.2.2.ht
    ≠ (lastData X.ks X.kt X.ps X.pt c rest).2.2.2.1.opp at lastT
  rw [← p] at lastT ⊢
  refine dirs_exit _ _ _ ?_ ?_ ?_ hne lastS lastT
  · rw [q]; exact v.horS.2 d (by rw [cells]; exact dm)
  · exact v.horS.2 _ (by rw [cells]; exact mem)
  · exact v.horT.2 _ (by rw [cells]; exact mem)

end Chain
end Lattice
