import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_35_4_0 : cell 35 4 0 = true := by decide +kernel
theorem c_35_4_1 : cell 35 4 8 = true := by decide +kernel
theorem c_35_4_2 : cell 35 4 16 = true := by decide +kernel
theorem c_35_4_3 : cell 35 4 24 = true := by decide +kernel
theorem c_35_4_4 : cell 35 4 32 = true := by decide +kernel
theorem c_35_4_5 : cell 35 4 40 = true := by decide +kernel

end RefOK
