import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_35_1_0 : cell 35 1 0 = true := by decide +kernel
theorem c_35_1_1 : cell 35 1 8 = true := by decide +kernel
theorem c_35_1_2 : cell 35 1 16 = true := by decide +kernel
theorem c_35_1_3 : cell 35 1 24 = true := by decide +kernel
theorem c_35_1_4 : cell 35 1 32 = true := by decide +kernel
theorem c_35_1_5 : cell 35 1 40 = true := by decide +kernel

end RefOK
