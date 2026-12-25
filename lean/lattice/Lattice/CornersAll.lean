/- the 36 kernel evaluations together -/
import Lattice.Corners0
import Lattice.Corners1
import Lattice.Corners2
import Lattice.Corners3
import Lattice.Corners4
import Lattice.Corners5

namespace Lattice.Corners

theorem check_all (a b : Step) : check a b = true := by
  match a, b with
  | 0, 0 => exact check_00
  | 0, 1 => exact check_01
  | 0, 2 => exact check_02
  | 0, 3 => exact check_03
  | 0, 4 => exact check_04
  | 0, 5 => exact check_05
  | 1, 0 => exact check_10
  | 1, 1 => exact check_11
  | 1, 2 => exact check_12
  | 1, 3 => exact check_13
  | 1, 4 => exact check_14
  | 1, 5 => exact check_15
  | 2, 0 => exact check_20
  | 2, 1 => exact check_21
  | 2, 2 => exact check_22
  | 2, 3 => exact check_23
  | 2, 4 => exact check_24
  | 2, 5 => exact check_25
  | 3, 0 => exact check_30
  | 3, 1 => exact check_31
  | 3, 2 => exact check_32
  | 3, 3 => exact check_33
  | 3, 4 => exact check_34
  | 3, 5 => exact check_35
  | 4, 0 => exact check_40
  | 4, 1 => exact check_41
  | 4, 2 => exact check_42
  | 4, 3 => exact check_43
  | 4, 4 => exact check_44
  | 4, 5 => exact check_45
  | 5, 0 => exact check_50
  | 5, 1 => exact check_51
  | 5, 2 => exact check_52
  | 5, 3 => exact check_53
  | 5, 4 => exact check_54
  | 5, 5 => exact check_55

end Lattice.Corners
