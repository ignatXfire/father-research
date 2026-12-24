/* The pure synchronous worker never uses Std.Async/libuv. Stock Lean 4.35
 * eagerly starts libuv (and Winsock) even for stdin/stdout-only programs.
 * --wrap replaces ONLY that unused bootstrap, not evaluation or Lean checks.
 * Do not link this object into a worker using asynchronous IO. The host/broker
 * own all file/network capabilities and communicate over inherited pipes.
 */
void __wrap_initialize_libuv(void) {}
