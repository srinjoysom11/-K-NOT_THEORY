import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_40_1_0 : cell 40 1 0 = true := by decide +kernel
theorem c_40_1_1 : cell 40 1 8 = true := by decide +kernel
theorem c_40_1_2 : cell 40 1 16 = true := by decide +kernel
theorem c_40_1_3 : cell 40 1 24 = true := by decide +kernel
theorem c_40_1_4 : cell 40 1 32 = true := by decide +kernel
theorem c_40_1_5 : cell 40 1 40 = true := by decide +kernel

end RefOK
