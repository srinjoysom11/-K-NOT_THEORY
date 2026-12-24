import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_9_3_0 : cell 9 3 0 = true := by decide +kernel
theorem c_9_3_1 : cell 9 3 8 = true := by decide +kernel
theorem c_9_3_2 : cell 9 3 16 = true := by decide +kernel
theorem c_9_3_3 : cell 9 3 24 = true := by decide +kernel
theorem c_9_3_4 : cell 9 3 32 = true := by decide +kernel
theorem c_9_3_5 : cell 9 3 40 = true := by decide +kernel

end RefOK
