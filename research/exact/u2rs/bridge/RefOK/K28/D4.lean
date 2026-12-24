import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_28_4_0 : cell 28 4 0 = true := by decide +kernel
theorem c_28_4_1 : cell 28 4 8 = true := by decide +kernel
theorem c_28_4_2 : cell 28 4 16 = true := by decide +kernel
theorem c_28_4_3 : cell 28 4 24 = true := by decide +kernel
theorem c_28_4_4 : cell 28 4 32 = true := by decide +kernel
theorem c_28_4_5 : cell 28 4 40 = true := by decide +kernel

end RefOK
