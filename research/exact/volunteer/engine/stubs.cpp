// Stubs for the WebAssembly build of check42 (single-threaded, no libuv).
// check42 uses none of these features; each stub either does nothing (mutex init)
// or reports failure, so a call can never silently succeed.
#include <stddef.h>
namespace lean { void initialize_mutex() {} void finalize_mutex() {} }
extern "C" {
typedef struct uv_fs_s uv_fs_t;
const char * uv_strerror(int) { return "operation not supported in the WebAssembly build"; }
int uv_os_tmpdir(char *, size_t *) { return -38; /* ENOSYS */ }
int uv_fs_mkdtemp(void *, uv_fs_t *, const char *, void *) { return -38; }
int uv_fs_mkstemp(void *, uv_fs_t *, const char *, void *) { return -38; }
void uv_fs_req_cleanup(uv_fs_t *) {}
}
