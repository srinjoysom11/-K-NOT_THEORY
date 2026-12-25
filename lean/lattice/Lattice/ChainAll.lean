/- the kernel evaluations of the search of Lemma 5' -/
import Lattice.Chain0
import Lattice.Chain1
import Lattice.Chain2
import Lattice.Chain3
import Lattice.Chain4
import Lattice.Chain5
import Lattice.Chain6
import Lattice.Chain7

namespace Lattice.Search

theorem check_all (σ : Bool) (r G : Nat) (ps pt : Step) (hr : r < 4) (hG : G = 1 ∨ G = 2) (hs : ps.val < 4)
    (ht : pt.val < 4) (ne : ps ≠ pt) : check σ r G ps pt = true := by
  match σ, r, hr with
  | true, 0, _ => exact all_true_0 G ps pt hG hs ht ne
  | true, 1, _ => exact all_true_1 G ps pt hG hs ht ne
  | true, 2, _ => exact all_true_2 G ps pt hG hs ht ne
  | true, 3, _ => exact all_true_3 G ps pt hG hs ht ne
  | false, 0, _ => exact all_false_0 G ps pt hG hs ht ne
  | false, 1, _ => exact all_false_1 G ps pt hG hs ht ne
  | false, 2, _ => exact all_false_2 G ps pt hG hs ht ne
  | false, 3, _ => exact all_false_3 G ps pt hG hs ht ne

end Lattice.Search
