import Lattice.CornersCheck

namespace Lattice.Corners

theorem check_00 : check 0 0 = true := by decide +kernel
theorem check_01 : check 0 1 = true := by decide +kernel
theorem check_02 : check 0 2 = true := by decide +kernel
theorem check_03 : check 0 3 = true := by decide +kernel
theorem check_04 : check 0 4 = true := by decide +kernel
theorem check_05 : check 0 5 = true := by decide +kernel

end Lattice.Corners
