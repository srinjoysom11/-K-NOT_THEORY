/- The payments are unchanged by the eight symmetries of the horizontal plane and by reversing the direction of
travel. The search of Lemma 5' does not use this; it is needed when a strand of a polygon is brought into the
form of `Chain.lean`, in which both strands are read in the same direction. -/
import Lattice.CellPay

namespace Lattice.Cells

theorem planar4 : ∀ a b c d : Step, ∀ m ∈ planar, fast4 (m a) (m b) (m c) (m d) = fast4 a b c d := by decide +kernel

theorem reverse4 : ∀ a b c d : Step, fast4 d.opp c.opp b.opp a.opp = fast4 a b c d := by decide +kernel

theorem planar5_0 : ∀ b c d e : Step, ∀ m ∈ planar, fast5 (m 0) (m b) (m c) (m d) (m e) = fast5 0 b c d e := by
  decide +kernel
theorem reverse5_0 : ∀ b c d e : Step, fast5 e.opp d.opp c.opp b.opp (Step.opp 0) = fast5 0 b c d e := by decide +kernel
theorem planar5_1 : ∀ b c d e : Step, ∀ m ∈ planar, fast5 (m 1) (m b) (m c) (m d) (m e) = fast5 1 b c d e := by
  decide +kernel
theorem reverse5_1 : ∀ b c d e : Step, fast5 e.opp d.opp c.opp b.opp (Step.opp 1) = fast5 1 b c d e := by decide +kernel
theorem planar5_2 : ∀ b c d e : Step, ∀ m ∈ planar, fast5 (m 2) (m b) (m c) (m d) (m e) = fast5 2 b c d e := by
  decide +kernel
theorem reverse5_2 : ∀ b c d e : Step, fast5 e.opp d.opp c.opp b.opp (Step.opp 2) = fast5 2 b c d e := by decide +kernel
theorem planar5_3 : ∀ b c d e : Step, ∀ m ∈ planar, fast5 (m 3) (m b) (m c) (m d) (m e) = fast5 3 b c d e := by
  decide +kernel
theorem reverse5_3 : ∀ b c d e : Step, fast5 e.opp d.opp c.opp b.opp (Step.opp 3) = fast5 3 b c d e := by decide +kernel
theorem planar5_4 : ∀ b c d e : Step, ∀ m ∈ planar, fast5 (m 4) (m b) (m c) (m d) (m e) = fast5 4 b c d e := by
  decide +kernel
theorem reverse5_4 : ∀ b c d e : Step, fast5 e.opp d.opp c.opp b.opp (Step.opp 4) = fast5 4 b c d e := by decide +kernel
theorem planar5_5 : ∀ b c d e : Step, ∀ m ∈ planar, fast5 (m 5) (m b) (m c) (m d) (m e) = fast5 5 b c d e := by
  decide +kernel
theorem reverse5_5 : ∀ b c d e : Step, fast5 e.opp d.opp c.opp b.opp (Step.opp 5) = fast5 5 b c d e := by decide +kernel

theorem planar5 (a b c d e : Step) (m : Step → Step) (hm : m ∈ planar) :
    fast5 (m a) (m b) (m c) (m d) (m e) = fast5 a b c d e := by
  match a with
  | 0 => exact planar5_0 b c d e m hm
  | 1 => exact planar5_1 b c d e m hm
  | 2 => exact planar5_2 b c d e m hm
  | 3 => exact planar5_3 b c d e m hm
  | 4 => exact planar5_4 b c d e m hm
  | 5 => exact planar5_5 b c d e m hm

theorem reverse5 (a b c d e : Step) : fast5 e.opp d.opp c.opp b.opp a.opp = fast5 a b c d e := by
  match a with
  | 0 => exact reverse5_0 b c d e
  | 1 => exact reverse5_1 b c d e
  | 2 => exact reverse5_2 b c d e
  | 3 => exact reverse5_3 b c d e
  | 4 => exact reverse5_4 b c d e
  | 5 => exact reverse5_5 b c d e

/-- a symmetry of the horizontal plane does not change the payment of a cell -/
theorem payAbove_planar (w : List Step) (hw : w.length = 4 ∨ w.length = 5) (m : Step → Step) (hm : m ∈ planar) :
    payAbove (w.map m) = payAbove w := by
  match w, hw with
  | [a, b, c, d], _ => simp only [List.map_cons, List.map_nil, ← fast4_eq]; exact planar4 a b c d m hm
  | [a, b, c, d, e], _ => simp only [List.map_cons, List.map_nil, ← fast5_eq]; exact planar5 a b c d e m hm

/-- reading a word backwards does not change the payment of a cell -/
theorem payAbove_reverse (w : List Step) (hw : w.length = 4 ∨ w.length = 5) :
    payAbove (reverseWord w) = payAbove w := by
  match w, hw with
  | [a, b, c, d], _ =>
    simp only [reverseWord, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, ← fast4_eq]
    exact reverse4 a b c d
  | [a, b, c, d, e], _ =>
    simp only [reverseWord, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, ← fast5_eq]
    exact reverse5 a b c d e

theorem mir_opp : ∀ c : Step, mir c.opp = (mir c).opp := by decide

/-- the same for the payment to below -/
theorem payBelow_reverse (w : List Step) (hw : w.length = 4 ∨ w.length = 5) :
    payBelow (reverseWord w) = payBelow w := by
  unfold payBelow
  have : (reverseWord w).map mir = reverseWord (w.map mir) := by
    unfold reverseWord
    rw [List.map_map, ← List.map_reverse, List.map_map]
    exact List.map_congr_left fun c _ => mir_opp c
  rw [this, payAbove_reverse _ (by simpa using hw)]

end Lattice.Cells
