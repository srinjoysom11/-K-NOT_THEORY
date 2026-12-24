import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_26_5_0 : cell 26 5 0 = true := by decide +kernel
theorem c_26_5_1 : cell 26 5 8 = true := by decide +kernel
theorem c_26_5_2 : cell 26 5 16 = true := by decide +kernel
theorem c_26_5_3 : cell 26 5 24 = true := by decide +kernel
theorem c_26_5_4 : cell 26 5 32 = true := by decide +kernel
theorem c_26_5_5 : cell 26 5 40 = true := by decide +kernel

end RefOK
