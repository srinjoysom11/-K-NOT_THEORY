import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_2_1_0 : cell 2 1 0 = true := by decide +kernel
theorem c_2_1_1 : cell 2 1 8 = true := by decide +kernel
theorem c_2_1_2 : cell 2 1 16 = true := by decide +kernel
theorem c_2_1_3 : cell 2 1 24 = true := by decide +kernel
theorem c_2_1_4 : cell 2 1 32 = true := by decide +kernel
theorem c_2_1_5 : cell 2 1 40 = true := by decide +kernel

end RefOK
