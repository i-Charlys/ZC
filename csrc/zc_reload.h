/* zc_reload.h — replace the running program's code and keep its tables. POSIX.
 * `cimport "zc_reload.h"` in ZC; the compiler writes the two functions. */
#ifndef ZC_RELOAD_H
#define ZC_RELOAD_H

#include <stdbool.h>
#include <stdint.h>

/* Become the program at `path`, with every table as it is now. Open files and
 * sockets stay open. Returns only when it did not happen, and then nothing has
 * changed: 1 the file cannot be read, 2 its tables differ (or it does not use
 * zc_reload.h), 3 the tables could not be handed over. */
int32_t zc_reload(const char *path);

/* True in a program started by zc_reload, once its tables hold the old ones.
 * Call it first in `main`, and set the tables up only when it is false. */
bool zc_reloaded(void);

#endif /* ZC_RELOAD_H */
