/- Section 3 and Lemmas 3, 4 of `lattice_conjecture/10_CORRIDORS_AND_117_32.md`.
Directions `φ` and turns `t` are in half-turns, `m` is the level of a piece. `σ = 1` is the structure `ξ_R`,
`σ = -1` is `ξ_L`. -/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Lattice
open MeasureTheory intervalIntegral Set

/-- the height of a piece: the number congruent to `σ φ` mod 1 in the window `[c + m/2, c + m/2 + 1)` -/
noncomputable def height (σ m φ c : ℝ) : ℝ := σ * φ + ⌈c + m / 2 - σ * φ⌉

theorem height_mem (σ m φ c : ℝ) : height σ m φ c ∈ Ico (c + m / 2) (c + m / 2 + 1) := by
  have a := Int.le_ceil (c + m / 2 - σ * φ)
  have b := Int.ceil_lt_add_one (c + m / 2 - σ * φ)
  unfold height; constructor <;> linarith

theorem height_congr (σ m φ c : ℝ) : ∃ k : ℤ, height σ m φ c = σ * φ + k := ⟨_, rfl⟩

/-- there is only one such number, so `height` is the height of the text -/
theorem height_unique {σ m φ c h : ℝ} (hm : h ∈ Ico (c + m / 2) (c + m / 2 + 1)) (hk : ∃ k : ℤ, h = σ * φ + k) :
    h = height σ m φ c := by
  obtain ⟨k, rfl⟩ := hk
  have : ⌈c + m / 2 - σ * φ⌉ = k := by
    rw [Int.ceil_eq_iff]; constructor <;> linarith [hm.1, hm.2]
  simp [height, this]

/-! ### Lemma 3 -/

theorem intervalIntegrable_ceil (x a b : ℝ) : IntervalIntegrable (fun c => (⌈c + x⌉ : ℝ)) volume a b :=
  Monotone.intervalIntegrable fun u v h => by
    exact_mod_cast Int.ceil_mono (by linarith : u + x ≤ v + x)

/-- the mean of `⌈c + x⌉` over `c` in `[0,1]` -/
theorem integral_ceil (x : ℝ) : ∫ c in (0:ℝ)..1, (⌈c + x⌉ : ℝ) = x + 1 := by
  set g : ℝ → ℝ := fun u => (⌈u⌉ : ℝ) - u with hg
  have per : Function.Periodic g 1 := fun u => by
    simp only [hg, Int.ceil_add_one]; push_cast; ring
  have one : ∫ u in (0:ℝ)..1, g u = 1 / 2 := by
    have e : ∫ u in (0:ℝ)..1, g u = ∫ u in (0:ℝ)..1, (1 - u) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
      rw [uIoc_of_le zero_le_one] at hu
      have : ⌈u⌉ = 1 := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [hu.1, hu.2]
      simp [hg, this]
    rw [e, integral_sub _root_.intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
    simp; norm_num
  have shifted : ∫ c in (0:ℝ)..1, g (c + x) = 1 / 2 := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1:ℝ) x, per.intervalIntegral_add_eq x 0,
      zero_add, one]
  have split : ∫ c in (0:ℝ)..1, (⌈c + x⌉ : ℝ) = ∫ c in (0:ℝ)..1, (g (c + x) + (c + x)) := by
    congr 1; ext c; simp [hg]
  have i1 : IntervalIntegrable (fun c : ℝ => c + x) volume 0 1 :=
    intervalIntegral.intervalIntegrable_id.add _root_.intervalIntegrable_const
  have i2 : IntervalIntegrable (fun c : ℝ => g (c + x)) volume 0 1 :=
    (intervalIntegrable_ceil x 0 1).sub i1
  rw [split, integral_add i2 i1, shifted, integral_add intervalIntegral.intervalIntegrable_id _root_.intervalIntegrable_const]
  simp; ring

theorem intervalIntegrable_diff (k x y : ℝ) :
    IntervalIntegrable (fun c => k + ((⌈c + x⌉ : ℝ) - ⌈c + y⌉)) volume 0 1 :=
  (_root_.intervalIntegrable_const).add ((intervalIntegrable_ceil x 0 1).sub (intervalIntegrable_ceil y 0 1))

/-- If `k` is an integer, `k + ⌈c+x⌉ - ⌈c+y⌉` has one sign for all `c`, so the mean of its absolute value is
the absolute value of its mean. -/
theorem integral_abs_ceil (k : ℤ) (x y : ℝ) :
    ∫ c in (0:ℝ)..1, |(k:ℝ) + ((⌈c + x⌉ : ℝ) - ⌈c + y⌉)| = |(k:ℝ) + (x - y)| := by
  have mean : ∫ c in (0:ℝ)..1, ((k:ℝ) + ((⌈c + x⌉ : ℝ) - ⌈c + y⌉)) = (k:ℝ) + (x - y) := by
    rw [integral_add _root_.intervalIntegrable_const ((intervalIntegrable_ceil x 0 1).sub (intervalIntegrable_ceil y 0 1)),
      integral_sub (intervalIntegrable_ceil x 0 1) (intervalIntegrable_ceil y 0 1), integral_ceil, integral_ceil]
    simp
  have near : ∀ c : ℝ, ((k:ℝ) + (x - y)) - 1 < (k:ℝ) + ((⌈c + x⌉ : ℝ) - ⌈c + y⌉) ∧
      (k:ℝ) + ((⌈c + x⌉ : ℝ) - ⌈c + y⌉) < ((k:ℝ) + (x - y)) + 1 := fun c => by
    have a := Int.le_ceil (c + x); have b := Int.ceil_lt_add_one (c + x)
    have d := Int.le_ceil (c + y); have e := Int.ceil_lt_add_one (c + y)
    constructor <;> linarith
  rcases le_total 0 ((k:ℝ) + (x - y)) with h | h
  · have pos : ∀ c : ℝ, 0 ≤ (k:ℝ) + ((⌈c + x⌉ : ℝ) - ⌈c + y⌉) := fun c => by
      have : (-1:ℝ) < ((k + (⌈c + x⌉ - ⌈c + y⌉) : ℤ) : ℝ) := by push_cast; linarith [(near c).1]
      have : (-1:ℤ) < k + (⌈c + x⌉ - ⌈c + y⌉) := by exact_mod_cast this
      have : (0:ℤ) ≤ k + (⌈c + x⌉ - ⌈c + y⌉) := by omega
      exact_mod_cast this
    simp only [abs_of_nonneg (pos _)]
    rw [mean, abs_of_nonneg h]
  · have neg : ∀ c : ℝ, (k:ℝ) + ((⌈c + x⌉ : ℝ) - ⌈c + y⌉) ≤ 0 := fun c => by
      have : ((k + (⌈c + x⌉ - ⌈c + y⌉) : ℤ) : ℝ) < 1 := by push_cast; linarith [(near c).2]
      have : k + (⌈c + x⌉ - ⌈c + y⌉) < 1 := by exact_mod_cast this
      have : k + (⌈c + x⌉ - ⌈c + y⌉) ≤ 0 := by omega
      exact_mod_cast this
    simp only [abs_of_nonpos (neg _)]
    rw [intervalIntegral.integral_neg, mean, abs_of_nonpos h]

theorem half_sum_abs (D t : ℝ) : (|D / 2 - t| + |D / 2 + t|) / 2 = max (|D| / 2) |t| := by
  rcases abs_cases (D / 2 - t) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (D / 2 + t) with ⟨b, _⟩ | ⟨b, _⟩ <;>
    rcases abs_cases D with ⟨d, _⟩ | ⟨d, _⟩ <;> rcases abs_cases t with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rw [a, b, d, e, max_def] <;> split_ifs <;> linarith

/-- **Lemma 3.** A joint from a piece of level `m` and direction `φ` to a piece of level `m'` and direction `φ'`,
with turn `t`. The mean cost over `c` is `max (|D|/2) |t|`, where `D = m' - m`. -/
theorem lemma3 (m m' φ φ' t : ℝ) (ht : ∃ k : ℤ, t = φ' - φ + k) :
    ∫ c in (0:ℝ)..1, (|height 1 m' φ' c - height 1 m φ c - t| +
        |height (-1) m' φ' c - height (-1) m φ c + t|) / 2 = max (|m' - m| / 2) |t| := by
  obtain ⟨k, rfl⟩ := ht
  have R : ∀ c, height 1 m' φ' c - height 1 m φ c - (φ' - φ + k)
      = ((-k : ℤ) : ℝ) + ((⌈c + (m' / 2 - φ')⌉ : ℝ) - ⌈c + (m / 2 - φ)⌉) := fun c => by
    simp only [height, one_mul, add_sub_assoc]; push_cast; ring
  have L : ∀ c, height (-1) m' φ' c - height (-1) m φ c + (φ' - φ + k)
      = (k : ℝ) + ((⌈c + (m' / 2 + φ')⌉ : ℝ) - ⌈c + (m / 2 + φ)⌉) := fun c => by
    simp only [height, neg_one_mul, sub_neg_eq_add, add_sub_assoc]; ring
  simp only [R, L]
  rw [intervalIntegral.integral_div, integral_add (intervalIntegrable_diff _ _ _).abs (intervalIntegrable_diff _ _ _).abs,
    integral_abs_ceil, integral_abs_ceil, ← half_sum_abs]
  congr 3
  · push_cast; ring_nf
  · ring_nf

/-! ### Lemma 4 -/

/-- **Lemma 4 (a).** Levels that differ by 2 or more are never in the wrong order. -/
theorem lemma4a (σ m m' φs φt c : ℝ) (g : 2 ≤ m' - m) : height σ m φs c < height σ m' φt c := by
  linarith [(height_mem σ m φs c).2, (height_mem σ m' φt c).1]

/-- **Lemma 4 (b).** The lower piece has level `m`, the upper one `m' = m + g`. The order is wrong exactly if the
two directions have representatives in the wrong order in the interval `I = [c + m'/2, c + m/2 + 1)`. -/
theorem lemma4b (σ m m' φs φt c : ℝ) (g : m ≤ m') :
    height σ m' φt c < height σ m φs c ↔
      ∃ a b : ℝ, (∃ k : ℤ, a = σ * φs + k) ∧ (∃ k : ℤ, b = σ * φt + k) ∧
        a ∈ Ico (c + m' / 2) (c + m / 2 + 1) ∧ b ∈ Ico (c + m' / 2) (c + m / 2 + 1) ∧ b < a := by
  constructor
  · intro w
    have hs := height_mem σ m φs c
    have ht := height_mem σ m' φt c
    exact ⟨_, _, height_congr σ m φs c, height_congr σ m' φt c, ⟨by linarith [ht.1], hs.2⟩,
      ⟨ht.1, by linarith [hs.2]⟩, w⟩
  · rintro ⟨a, b, ka, kb, ia, ib, ab⟩
    have ea : a = height σ m φs c := height_unique ⟨by linarith [ia.1], ia.2⟩ ka
    have eb : b = height σ m' φt c := height_unique ⟨ib.1, by linarith [ib.2]⟩ kb
    rw [← ea, ← eb]; exact ab

/-- the interval of Lemma 4 has length `1 - g/2` -/
theorem lemma4_length (m m' c : ℝ) : (c + m / 2 + 1) - (c + m' / 2) = 1 - (m' - m) / 2 := by ring

/-- **Lemma 4 (c).** If the angle between the lines is at least `1 - g/2`, the order is not wrong.
`σ` is `1` or `-1`. -/
theorem lemma4c (σ m m' φs φt c : ℝ) (hσ : σ = 1 ∨ σ = -1) (g : m ≤ m')
    (angle : ∀ k : ℤ, 1 - (m' - m) / 2 ≤ |φs - φt - k|) : ¬height σ m' φt c < height σ m φs c := by
  intro w
  obtain ⟨a, b, ⟨i, rfl⟩, ⟨j, rfl⟩, ia, ib, ab⟩ := (lemma4b σ m m' φs φt c g).1 w
  have lt : |(σ * φs + i) - (σ * φt + j)| < 1 - (m' - m) / 2 := by
    rw [abs_lt]; constructor <;> linarith [ia.2, ib.1, ia.1, ib.2]
  rcases hσ with rfl | rfl
  · have := angle (j - i)
    have e : φs - φt - ((j - i : ℤ) : ℝ) = (1 * φs + i) - (1 * φt + j) := by push_cast; ring
    rw [e] at this; linarith
  · have := angle (i - j)
    have e : φs - φt - ((i - j : ℤ) : ℝ) = -((-1 * φs + i) - (-1 * φt + j)) := by push_cast; ring
    rw [e, abs_neg] at this; linarith

end Lattice
