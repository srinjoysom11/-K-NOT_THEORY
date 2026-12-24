import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_4_3_0 : cell 4 3 0 = true := by decide +kernel
theorem c_4_3_1 : cell 4 3 8 = true := by decide +kernel
theorem c_4_3_2 : cell 4 3 16 = true := by decide +kernel
theorem c_4_3_3 : cell 4 3 24 = true := by decide +kernel
theorem c_4_3_4 : cell 4 3 32 = true := by decide +kernel
theorem c_4_3_5 : cell 4 3 40 = true := by decide +kernel

end RefOK
