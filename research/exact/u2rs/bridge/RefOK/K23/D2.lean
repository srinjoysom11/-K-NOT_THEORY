import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_23_2_0 : cell 23 2 0 = true := by decide +kernel
theorem c_23_2_1 : cell 23 2 8 = true := by decide +kernel
theorem c_23_2_2 : cell 23 2 16 = true := by decide +kernel
theorem c_23_2_3 : cell 23 2 24 = true := by decide +kernel
theorem c_23_2_4 : cell 23 2 32 = true := by decide +kernel
theorem c_23_2_5 : cell 23 2 40 = true := by decide +kernel

end RefOK
