import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_40_2_0 : cell 40 2 0 = true := by decide +kernel
theorem c_40_2_1 : cell 40 2 8 = true := by decide +kernel
theorem c_40_2_2 : cell 40 2 16 = true := by decide +kernel
theorem c_40_2_3 : cell 40 2 24 = true := by decide +kernel
theorem c_40_2_4 : cell 40 2 32 = true := by decide +kernel
theorem c_40_2_5 : cell 40 2 40 = true := by decide +kernel

end RefOK
