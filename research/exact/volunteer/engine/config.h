/* config.h for the WebAssembly build: Lean small allocator instead of mimalloc, not stage 0. */
#pragma once
#include <lean/version.h>
#define LEAN_SMALL_ALLOCATOR
#define LEAN_IS_STAGE0 0
