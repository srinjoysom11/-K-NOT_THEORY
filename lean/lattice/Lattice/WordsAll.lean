/- the 6 kernel evaluations for `check_words.py` -/
import Lattice.WordsCheck

namespace Lattice.Words

theorem check_0 : check 0 = true := by decide +kernel
theorem check_1 : check 1 = true := by decide +kernel
theorem check_2 : check 2 = true := by decide +kernel
theorem check_3 : check 3 = true := by decide +kernel
theorem check_4 : check 4 = true := by decide +kernel
theorem check_5 : check 5 = true := by decide +kernel

theorem check_all (a : Step) : check a = true := by
  match a with
  | 0 => exact check_0
  | 1 => exact check_1
  | 2 => exact check_2
  | 3 => exact check_3
  | 4 => exact check_4
  | 5 => exact check_5

end Lattice.Words
