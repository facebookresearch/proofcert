# `VerifierWF` user guide: what `Wf` rejects and how to rewrite it

`Wf` is the condition a C program must meet for the SafeCompCert safety
theorem to apply to it.  `VerifierWF.checkProgram` returns a list of
diagnostics, and `Wf` holds when the list is empty.  For each diagnostic code,
this guide says what is rejected, shows typical patterns, and gives rewrites.
Every rewrite shown is accepted by `Wf` and compiles with `ccomp -c`.

How to run the check on your program: section "Checking a program" at the end.


## Reading a diagnostic

A diagnostic has a `code`, a `path` into the syntax tree (for example
`defs.body.first.second.result.left.type`) and a `message`.  `unorderedEffect`
is reported once per function, with the path `defs.body` and a message
`function N: ...` that names only the first failing place.  The `(names ...)`
table of the export maps `N` to the C name.  One construct can give several diagnostics: a volatile
local gives one for each expression with a volatile type.

## Summary of the codes

| code | rejected | usual fix |
|---|---|---|
| `unorderedEffect` | an effect next to another effect or a read, where C leaves the order unspecified | make the order explicit: separate statements, temporaries |
| `noInitialState` | no `main` defined, or no initial memory | define `int main(void)` |
| `mainType` | `main` is not of type `int (void)` | wrap the real `main` |
| `volatileType`, `volatileGlobal` | a volatile type, a volatile global | remove `volatile` |
| `inlineAssembly` | `asm` in a function body | move it into an external function |
| `compositeLayout` | an empty struct or union aligned to 2 or more | drop the attribute, or add a member |
| `printfDeclaration`, `builtinCompositeArg` | a call written `printf(...)` that the front end compiles as a call to the library's `printf` while the program does not declare `int printf(const char *, ...)`, or a call to a compiler built-in function (such as `printf`) with a struct or union argument | see the section of these codes |
| other codes | never produced from C source | see "Codes not produced from C" |

## Evaluation order and behaviour

C leaves unspecified the order in which it evaluates:

- the two operands of a binary operator: `+`, `<`, `==`, ..., and `a[i]`;
- the two sides of `=`, `+=`, `-=`, ...;
- the function and the arguments of a call.

If one operand has an effect (an assignment, `++`, `--`, a call) and another
reads what the effect may change, or has an effect too, the orders that C allows
need not give the same result.  `Wf` requires the program to make the order
explicit: each such place may keep at most one operand whose value can depend
on the order ("The rule" below).

**You choose the order.**  Any order that C allows for the original expression
is legitimate.  If your program relies on one (for instance, it was tested with
a compiler that uses it), keep it.  In practice, move each effect into its own
statement or temporary, in the order you want.

**Keep C's own sequencing.**  `&&`, `||`, `?:` and the comma operator already
order their operands.  The right operand of `&&` and `||`, and the branches of
`?:`, run only under a condition, so never move code out of them:

```c
if (p != NULL && p->len == size(q)) ...                   /* rejected */
t = size(q); if (p != NULL && p->len == t) ...            /* wrong: calls size even when p is NULL */
if (p != NULL && (t = size(q), p->len == t)) ...          /* accepted, same behaviour */
```

A loop condition runs before every iteration: keep the moved part inside it,
with a comma: `while (c = next(s), c != s->end)`.

**Wf does not check that your rewrite preserves behaviour.**  It checks the
shape of the program, not which order you chose:

```c
int b = 1;
int f(void) { b = 10; return 0; }
int main(void) { return b + f(); }                         /* rejected: 1 or 10 */
int main(void) { int t, u; t = b; u = f(); return t + u; } /* accepted: 1 */
int main(void) { int u; u = f(); return b + u; }           /* accepted: 10 */
```

Both are orders that C allows, and both are accepted: pick the one your
program means.  An expression with no meaning in C, such as `i = i++`, has no
order to keep: write what the program is meant to do.

## unorderedEffect

### The rule

At each place where C leaves the order unspecified (see above), `Wf` accepts
the operands if

- none of them has an effect, or
- at most one of them is not *inert*.

An *effect* is an assignment (`=`, `+=`, ...), `++`, `--`, or a call to any
function, including `printf`, `malloc` and other library functions.  An
operand is *inert* when it is:

- a constant with no cast and no sign: `3`, `'a'`, an enumerator.  `NULL`,
  which is `(void *)0`, is not inert, and neither are `-1` or `EOF`.  A `0`
  used as a null pointer (compared with or assigned to a pointer, passed for
  a pointer parameter) is converted to a pointer like `NULL`: not inert;
- `sizeof` or `_Alignof`;
- `&x` for a variable `x`, or the name of an array or of a function;
- a variable that is the target of an assignment (`x = ...`, `x += ...`);
- a structure or union variable used as a whole (`p` in `a[i] = p`, `f(s)`):
  its value is the object itself, which the assignment or call copies.

Reading a variable of scalar or pointer type (`x`) or memory (`*p`, `a[i]`, `p->f`, `s.f`) is not inert,
nor is any operand with an effect.  The operand of `++`/`--` must have no
effect: `(*(a + i++))++` is rejected, `a[i]++; i++;` is accepted.  `&&`, `||`,
`?:` and `,` impose nothing between their operands; each operand is checked on
its own.  Accepted as they are (`arr` is a local array):

```c
x = f(y);   s += g(i);   a[i] = b[j] + 1;   x = z = 0;   return h(&y, arr, f(s));
```

### p->f = call()

A store to memory (`p->f`, `*p`, `a[i]`, `s.f`) next to a value with an effect.

```c
p->len = count(p);                    /* -> */  n = count(p); p->len = n;
a[i] = f(x);                          /* -> */  t = f(x); a[i] = t;
if (v < n->v) n->l = ins(n->l, v);    /* -> */  if (v < n->v) { t = ins(n->l, v); n->l = t; }
```

A temporary is a local variable of the type of the value it holds.

### a[i++] = e

An effect in the target, often in the index, next to a value that reads.

```c
out[k++] = c;                         /* -> */  out[k] = c; k++;
tok = &tokens[parser->n++];           /* -> */  tok = &tokens[parser->n]; parser->n++;
```

### *p++ = *q++

Effects on both sides of the assignment.

```c
while (n--) *dst++ = *src++;          /* -> */  while (n--) { *dst = *src; dst++; src++; }
```

### NULL == (x = f())

An assignment used as an operand, next to an operand that is not inert.
`NULL`, `EOF` and fields are not inert.

```c
if (NULL == (p = malloc(n))) return -1;     /* -> */  p = malloc(n); if (NULL == p) return -1;
if ((len = f(x)) <= b->max) ...             /* -> */  len = f(x); if (len <= b->max) ...
while ((c = next(s)) != s->end) k++;        /* -> */  while (c = next(s), c != s->end) k++;
```

Against an inert operand it is accepted: `if ((n = next(s)) < 0)`.

### f(x) != NULL

A call compared with `NULL`, or with `0` used as a null pointer (which is
`NULL` too).  Use the result as a truth value, or store it first:

```c
if (strchr(s, c) != NULL) ...        /* -> */  if (strchr(s, c)) ...
if (find(t, k) == 0) return -1;      /* -> */  if (!find(t, k)) return -1;
ok = lookup(t, k) != NULL;           /* -> */  p = lookup(t, k); ok = p != NULL;
#define HAS(s, c) (strchr((s), (c)) != NULL)
                                     /* -> */  #define HAS(s, c) (strchr((s), (c)) ? 1 : 0)
```

A pointer used as a truth value is true exactly when it is not `NULL`, so
these rewrites keep the behaviour.

### two calls side by side

Two calls in one expression, or as two arguments of one call.

```c
return f(1) + g(2);              /* -> */  t1 = f(1); t2 = g(2); return t1 + t2;
printf("%d %d\n", f0(), g0());   /* -> */  a = f0(); b = g0(); printf("%d %d\n", a, b);
if (lower(a) == lower(b)) ...    /* -> */  ca = lower(a); cb = lower(b); if (ca == cb) ...
```

C allows either call to run first.  If they interact (a global, output, a
shared object), write them in the order your program relies on.

### an effect next to a read

A call, assignment or increment next to a read of a variable or of memory.
This includes the arguments of a call.

```c
x = get(h) + offset;                    /* -> */  t = get(h); x = t + offset;
w = get(h) + h->size;                   /* -> */  t = get(h); w = t + h->size;
hold += (unsigned long)(*in++) << bits; /* -> */  c = *in; in++; hold += (unsigned long)c << bits;
rc = parse(&p, in[i], len(in[i]), NULL, 0);
                                        /* -> */  n = len(in[i]); rc = parse(&p, in[i], n, NULL, 0);
```

`t = get(h); x = t + offset;` reads `offset` after the call.  If `get` can
change `offset` and your program needs the old value, read it first:
`o = offset; t = get(h); x = t + o;`.

### chained assignment

`a = b = e` where `a` is not a plain variable.  (`x = y = 0` with plain
variables is accepted.)

```c
tok->start = tok->end = -1;     /* -> */  tok->end = -1; tok->start = -1;
s->a = s->b = f(x);             /* -> */  t = f(x); s->b = t; s->a = s->b;
```

`a = b = e` gives `a` the value of `b` after conversion to `b`'s type; when
the types differ, write `s->a = s->b;` as in the second line.

### an effect inside an expression macro

The effect can be in the macro's definition, and then every use is rejected.
Rewrite the macro as a
`static inline` function whose body uses separate statements:

```c
#define put_byte(s, c) ((s)->buf[(s)->n++] = (c))
/* -> */
static inline void put_byte(struct buf *s, unsigned char c) { s->buf[s->n] = c; s->n++; }
```

Calls are then checked like any call: `put_byte(s, b >> 8)` is accepted (no
argument has an effect), `put_byte(s, next(s))` is not (`s` is read next to a
call).  A function evaluates each argument exactly once; if the macro used an
argument twice or not at all, check that this is what the program needs.

A macro used only as a statement can keep its form, with separate statements
in a `do { ... } while (0)` body:

```c
#define PUSH(s, c) ((s)->buf[(s)->n++] = (c))      /* used as: PUSH(s, c); */
/* -> */
#define PUSH(s, c) do { (s)->buf[(s)->n] = (c); (s)->n++; } while (0)
```

When the effect is in an argument of one use (`MD_CHECK(f(a[k++]))`), the
macro is not the problem: rewrite that use.

### initializers

`Wf` checks an initializer element by element, as assignments.  `int a[2] =
{ f0(), x };` is checked as `a[0] = f0()` and `a[1] = x`.  The target `a[0]` is
not a plain variable, so a call in any element of an array or struct
initializer is rejected.  Compute it first:

```c
int a[2] = { f0(), x };               /* -> */  int t = f0(); int a[2] = { t, x };
struct point p = { 1, g0() + 3 };     /* -> */  int t = g0(); struct point p = { 1, t + 3 };
```

A scalar initializer is checked like `y = e`.  `int y = f(x);` is accepted, and
`int y = f0() + x;` is rejected (write `int t = f0(); int y = t + x;`).

## noInitialState

The program has no initial state: no `main` is defined (a library alone is
rejected), `main` is declared but not defined or is not a function, or the
initial memory cannot be built (an initialized global with an under-aligned
member).

```c
int add(int a, int b) { return a + b; }          /* no main: add one that calls the code */
int main(void) { return add(2, 3) == 5 ? 0 : 1; }
struct P { char c; int x __attribute__((aligned(1))); } gp = { 1, 2 };   /* -> */
struct P { char c; int x; } gp = { 1, 2 };
```

The theorem covers what `main` can reach: a trivial `main` is accepted but says
nothing about the other functions, so write a harness `main` that calls them.

## mainType

`main` must have type `int (void)`.  `int main(int argc, char **argv)` and
`void main(void)` are rejected.  Rename the original and wrap it:

```c
int real_main(int argc, char **argv) { return argc > 1; }
int main(void) { char *argv[1] = { 0 }; return real_main(0, argv); }
```

For `void main(void)`, write `int main(void)` with `return 0;`.  A renamed
`main` loses its implicit `return 0;`: add it if the original can reach its end.

## volatileType, volatileGlobal

`volatileType`: an expression or a parameter has a volatile-qualified type
(one diagnostic each).  `volatileGlobal`: a global variable is volatile; from C
it comes with `volatileType` on its uses.

```c
volatile int ticks;                 /* -> */  int ticks;
int get(volatile int *p);           /* -> */  int get(int *p);
volatile int x; x = 1;              /* -> */  int x; x = 1;
```

Removing `volatile` changes the meaning when the object really is volatile (a
device register, a signal flag): such programs are outside what `Wf` accepts.

## inlineAssembly

An `asm` statement in a function body.  Move it into an external function,
declared but not defined; its behaviour then comes from the specification of
external functions that the theorem assumes.

```c
int main(void) { asm("nop"); return 0; }
/* -> */  extern void do_nop(void);  int main(void) { do_nop(); return 0; }
```

## compositeLayout

A struct or union whose layout is not supported.  From C, this happens only for
an empty struct or union aligned to 2 bytes or more:

```c
struct __attribute__((aligned(8))) E {};                 /* rejected when used */
struct E {};                                             /* -> drop the attribute, or */
struct __attribute__((aligned(8))) E { char unused; };   /* -> add a member */
```

An empty aligned struct that the program never uses is not rejected.

## printfDeclaration, builtinCompositeArg

The front end compiles every call written `printf(...)` as a call to the
library's `printf`, whatever the program declares or defines under that
name.  `Wf` accepts such a call only when the program declares the global
`printf` as `<stdio.h>` does, `int printf(const char *, ...)`, and does not
define it (`printfDeclaration`):

- A program that defines its own `printf` (with a body, `static` or not),
  declares it with other parameter or result types (`int printf(const char
  *, int)`, `void printf(const char *, ...)`), has a global variable named
  `printf` (`int (*printf)(const char *, ...) = pr;`), or calls it with no
  declaration in scope (an implicit declaration `int printf()`) is rejected.
- A call written `printf(...)` through a parameter or a local variable
  named `printf` is rejected when no other part of the program uses the
  global `printf`: it is not accepted as a call through the variable.  For
  example, with `<stdio.h>` included,
  `static int g(int (*printf)(const char *, ...)) { return printf("hello\n"); }`
  is rejected when no other function calls `printf`.  When another function
  calls the global `printf`, the call through the variable is an ordinary
  call through a pointer (next item).
- A call to `printf` through a function pointer
  (`int (*f)(const char *, ...) = printf; f("%d\n", 1);`) is accepted by
  `Wf`, but it is stuck when it passes arguments after the format: the
  specification of `printf` covers the arguments for `...` only in calls
  written `printf(...)`, and a call through a pointer of variadic function
  type that passes arguments for `...` has no step, whatever the function
  (section "Calls that do not match the called function").  `f("hello\n")`, with the format alone,
  runs.
- `int printf(char *, ...)` and `int printf(const signed char *, ...)` are
  accepted: in the exported types they are the same declaration as `int
  printf(const char *, ...)` (`Wf` cannot see `const`, and plain `char` is
  `signed char` on this target), and their calls are taken as calls to the
  specified `printf`.  C makes them undefined: a declaration of a library
  function must have a type compatible with the library's (C11 7.1.4p2,
  6.2.7p2), and `char *` is not compatible with `const char *`, nor `signed
  char` with `char`.  So neither `Wf` nor a safety theorem shows that the
  declarations of `printf` are the one of `<stdio.h>`.
- `static int printf(const char *, ...);` declared and never defined is
  accepted by `Wf` (the exported program does not record the storage
  class), and its calls are taken as calls to the specified `printf`.  C
  requires a definition of a used identifier with internal linkage (a
  constraint, C11 6.9p3), and declaring this library name with internal
  linkage is undefined (C11 7.1.3p2).

An argument of struct or union type in a call to a compiler built-in
function is rejected too (`builtinCompositeArg`): a call to `printf` as
above, or a call to another built-in function such as `__builtin_annot("x
%1", v)` (whose text is not an argument).  Both codes are reported once per
function, with the path `defs.body` and a message `function N: ...`.

These checks rely on the front end's passes that rename and remove globals
(Rename and Cleanup), which are not verified.

## Codes not produced from C

`volatileBuiltin`, `jumpInForIncrement`, `illKinded`, `zeroIdentifier` and
`nonPositiveFirstUnused` cannot be produced by a program exported from C
source.  They appear only on hand-built syntax trees, or when `checkProgram` is
called with a `firstUnused` other than the export's `first-unused-ident`.  Pass
the exported value; for a hand-built tree, use the forms that the C front end
produces.

## External functions

`Wf` does not look at external functions: functions declared but not
defined in this file.  The pipeline judges one file as one whole program, so
a function defined in another file is external too; a program of several
files is judged once its files are amalgamated into one.  The safety theorem
is stated for a specification of external functions, and the one provided,
the libc specification, covers:

| function | specified prototype |
|---|---|
| `strlen` | `size_t strlen(const char *)` |
| `memcpy` | `void *memcpy(void *, const void *, size_t)` |
| `realloc` | `void *realloc(void *, size_t)` |
| `memset` | `void *memset(void *, int, size_t)` |
| `memmove` | `void *memmove(void *, const void *, size_t)` |
| `memcmp` | `int memcmp(const void *, const void *, size_t)` |
| `calloc` | `void *calloc(size_t, size_t)` |
| `strchr` | `char *strchr(const char *, int)` |
| `strncmp` | `int strncmp(const char *, const char *, size_t)` |
| `memchr` | `void *memchr(const void *, int, size_t)` |
| `strcspn` | `size_t strcspn(const char *, const char *)` |
| `strcmp` | `int strcmp(const char *, const char *)` |
| `tolower` | `int tolower(int)` |
| `toupper` | `int toupper(int)` |
| `ntohl` | `uint32_t ntohl(uint32_t)` |
| `ntohs` | `uint16_t ntohs(uint16_t)` |
| `htonl` | `uint32_t htonl(uint32_t)` |
| `htons` | `uint16_t htons(uint16_t)` |
| `puts` | `int puts(const char *)` |
| `putchar` | `int putchar(int)` |
| `printf` | `int printf(const char *, ...)`, a subset of formats (below) |
| `getchar` | `int getchar(void)` |

Details of the specification: `memcmp` reads all `n` bytes of both regions,
even past the first difference, and every byte must be initialized and not
part of a stored pointer: a comparison over struct padding, over memory
returned by `malloc` and not yet written, or over an object that holds a
pointer is stuck, although C allows it. `memcmp` returns the difference of
the first two differing bytes, read as `unsigned char` (`0` when none
differ); C fixes only the sign, and other C libraries may return other
magnitudes. `calloc` returns `NULL` only when the product of its two
arguments is at least 2^64, and otherwise never fails. The pointer arguments
of `memset`, `memmove`, `memcpy` and `memcmp` must point into a live object
or just past its end even when the size is `0` (a null pointer is stuck);
`memset`, `memmove` and `memcpy` accept any such destination, including
read-only storage when the size is `0`. `free` or `realloc` on a pointer
that is not the start of an allocated block is undefined in C but may not
be detected.

The string functions read their arguments one character at a time, and every
character they read must be initialized and not part of a stored pointer
(stricter than C, as for `memcmp`).  The argument of `strchr` and both
arguments of `strcmp` and `strcspn` must be strings: every character up to
and including the terminating `0` must be readable, initialized and not part
of a stored pointer, as for `strlen`, even when the result is decided
earlier (for example `strchr` on an array that holds `c` but no `0` is
stuck).  `strncmp` reads up to the first difference or the common
terminator, and at most `n` characters, and no further; `memchr` reads up
to the located byte, or all `n` bytes when it is absent; the characters
after those are not required to exist.
`strcmp` and `strncmp` return the difference of the first two
differing characters, read as `unsigned char` (`0` when none differ), as
`memcmp` does; C fixes only the sign.  The pointer arguments of `strncmp`
and `memchr` must point into a live object or just past its end even when
`n` is `0` (a null pointer is stuck).  `tolower` and `toupper` follow the
"C" locale (only `A`-`Z` and `a`-`z` change).  Their argument must be `EOF`
or a value representable as `unsigned char` (`0` to `255`), as C requires;
any other argument is stuck.  For example, with `s` a `char *` (`char` is
signed on x86-64), `toupper(s[i])` is stuck when `s[i]` holds a byte of
`0x80` or more, since the argument is then negative.
`ntohl`, `htonl`, `ntohs` and `htons` reverse the byte order of their
argument (x86-64 is little-endian) and are stuck only on an argument that
is not an integer.

**Output.**  `puts`, `putchar` and `printf` write to standard output, and
what they write is the observable behaviour of the run: the semantics
records the bytes written by each call, in order, and these bytes are the
standard output of the run.  Output always succeeds (no `EOF`, no error on a closed
or full output); more than `INT_MAX` bytes in one call is stuck.  `puts(s)`
writes the string and a newline and returns the number of bytes written;
`putchar(c)` writes `(unsigned char) c` and returns it (`0` to `255`).  A
string argument (`puts`, the format of `printf`, `%s`) must be a pointer to
a NUL-terminated string whose bytes are initialized and not part of a
stored pointer; otherwise the call is stuck.  `fprintf`, `fwrite`, `fputs`,
`fputc` and the other functions on `FILE *` streams are not specified.

**Input.**  `getchar()` returns the next byte of the standard input, as an
`unsigned char` converted to `int` (`0` to `255`), or `EOF` (`-1`) at the
end of the input; read errors are not distinguished from the end of the
input.  It never fails otherwise and leaves memory unchanged.  The input is
not part of the program: the semantics records the value returned by each
call, in order, in the observable behaviour of the run, so the safety
theorem speaks of every input, each run with its own (the specification is
determinate given the values read, not exactly determinate).  `EOF` is not
sticky in the specification: a call after one that returned `EOF` may again
return a byte, while C11 7.21.7.1p3 (and glibc ≥ 2.28) keep returning `EOF`
until `clearerr`.  This over-approximation only adds runs, so the safety
theorem is stronger, not weaker; but a run that goes wrong only after
reading a byte past `EOF` makes the program unsafe for the semantics
although no glibc run follows it.  `getc`, `fgetc`, `fgets`, `scanf`,
`getchar_unlocked` and the other input functions are not specified.  With
the glibc headers a call to `getchar` stays a call to the external function
(its inline definition in `<bits/stdio.h>` is used only when optimizing).

**`printf` formats.**  Only this subset is specified:

- conversions `%d %i %u %x %X %o %c %s` and `%%`;
- length modifiers `hh h l ll z j t`, on `d i u x X o` only;
- flags `-` and `0` (`0` not on `c` and `s`);
- a width, as decimal digits or `*`.

Anything else in a format is stuck.  Among these stuck calls, some are
undefined in C; the others are outside the specification, and C defines
them only under conditions, some of which are about facts that the
semantics does not record (below):

- undefined in C (C11 7.21.6.1): an invalid conversion specification (a
  `%` at the end of the format, an unknown conversion, `%5%`, positional
  arguments `%1$d`, which are POSIX, not C), a flag, width, precision or
  length modifier on a conversion it does not apply to (`%#d`, `%0s`,
  `%.2c`, `%hs`, `%Ld`, `%Lf` with a `double`, `%5n`), too few arguments, an
  argument of the wrong type for its conversion (`%d` with a `long` or a
  `double`, `%ld` with an `int`, `%s` with an `int`, `%p` with a pointer
  other than `void *` or a pointer to a character type, for example an
  `int *` or a function pointer, `%n` with a pointer to anything but the
  integer type it stores, `%ls` with a pointer to anything but a `wchar_t`
  array), a null pointer for `%s`, `%ls` or `%n`, an array without a
  terminator in its block for `%s` or `%ls`, a `%n` target that is not
  writable (a string literal, a freed object), a pointer to a freed block
  (even with `%.0s`);
- outside the specification, with conditions: a precision (`%.2d`, `%.*s`),
  the flags `+`, space and `#`, `%p`, the floating-point conversions (`%f
  %e %g %a`) with a `double` and any `double` argument that no conversion
  consumes, `%lc` with an `int`, `%n` and `%ls`, `%ld`, `%lld`, `%zu`, ...
  with a 64-bit argument (the exported program does not tell `long`, `long
  long` and their typedefs apart), a pointer converted to an integer type
  (`%ld` on `(long)p`), an uninitialized argument, a width written with
  digits whose value is above `INT_MAX`, a `*` width equal to `INT_MIN`, an
  output of more than `INT_MAX` bytes (C11 does not say what `printf`
  returns then; POSIX makes it fail with `EOVERFLOW`).  C defines such a
  call only if `printf` is declared compatibly with `int printf(const char
  * restrict, ...)`, every argument is initialized and has the type its
  conversion expects, and every pointer argument points into, or one past,
  a live object; and, depending on the conversions, a `%s` argument points
  into a live character array (an array member of a struct ends with the
  member) with a null character before its end or the precision, a `%p`
  argument is a `void *` (a character pointer is converted to `void *`)
  that is null or points to an object, a `%n` argument points to a live,
  writable object of the type its length modifier names, and a format
  with bytes above 127 is a multibyte character sequence of the current
  locale (7.21.6.1p3).

Not all these conditions can be read from the exported program and the
semantics, so "outside the specification" does not say that the call is
defined.  They do not show: whether a block
of a block-scope variable or compound literal has ended (the semantics
keeps it until the function returns); whether a `%s` array is a struct
member that ends before the terminator (strings are scanned to the end of
the whole object); `const` in a declaration of `printf`, or plain `char`
against `signed char` (section "printfDeclaration, builtinCompositeArg");
whether an uninitialized argument comes from an automatic variable whose
address is never taken (then the use is undefined, C11 6.3.2.1p2) or not
(then the value is only unspecified); the effective type of a `%n` or
`%ls` target; the locale.

The arguments after the format are taken in order, one for each conversion
other than `%%` and one for each `*` width, and each must hold a value of
the size the conversion reads: a 32-bit integer for `d i u x X o` without a
length modifier or with `hh`/`h`, for `c` and for a `*` width (`int`,
`unsigned int`, or a narrower integer type, promoted); a 64-bit integer for
`l ll z j t` (`long`, `long long`, `size_t`, `intmax_t`, `ptrdiff_t`,
signed or unsigned); a pointer to a string for `s`.  A floating-point argument, a missing argument, an argument
of the other size (`%d` with a `long`, `%ld` with an `int`), a null pointer
for `%s` and a `*` width equal to `INT_MIN` are stuck; a negative `*` width
means flag `-`.  The check is on the value the argument holds at run time,
not on its C type.  When the argument's type differs from the one C
requires for the conversion but has the same size and representation, C
may leave the call undefined (for a signedness difference, only when the
value is not representable in both types), and the specification follows
glibc x86-64: the value is read as the type the conversion names.  For
example `%u`, `%x` and
`%o` on a negative `int`, `%d` on an `unsigned int` above `INT_MAX`, `%lld`
with a `long`, `%zu` with an `unsigned long long`, `%s` with an `int *` that
points to a string, and a `*` width of type `unsigned int` are not stuck.
A pointer converted to an integer type (`(long)p`,
`(uintptr_t)p`) still holds a pointer, which has no integer value in this
semantics, so `%ld` or `%lx` on it is stuck; an uninitialized argument is
stuck too.  Arguments left over after the format are ignored.  On a test corpus
of about 1300 format/argument cases, the output within the subset is the
same as glibc's (the formats outside the subset in the corpus are accepted
by glibc and stuck here).

`malloc` and `free` are built in when declared with a prototype and one
parameter: of a 64-bit integer type or a pointer type for `malloc`, of a
pointer type or type `long` for `free` (the result type does not matter).
Otherwise (for example `malloc` with an `int` parameter, no declaration in
scope, or a declaration without a prototype) every call to them is stuck.
The `__builtin_*` functions with a fixed behaviour (`__builtin_bswap32`,
`__builtin_fabs`, `__builtin_fsqrt`, ...) are built in too;
`__builtin_annot` is stuck when one of its arguments is a pointer other than
the address of a non-static global variable.

Any other external function has no behaviour: a call to it is stuck, and a
run that reaches such a call is counted unsafe, even when `Wf` passes.  The
same holds for a function of the table above when the program declares it
differently from its specified prototype: a declaration whose parameter or
result types differ from it in kind (pointer, integer, `_Bool` or floating
type), in size, or in signedness for `char` and `short` types, or that is
variadic or has no prototype (which includes no header in scope: an
implicit declaration `int strlen()`).  For `printf`, a declaration other
than `int printf(const char *, ...)` is not stuck but rejected by `Wf`, except
`int printf(char *, ...)` and `int printf(const signed char *, ...)`, which
are accepted (section "printfDeclaration, builtinCompositeArg").  For example `int strlen(const char
*)` and `long strchr(const char *, int)` are not accepted.  The pointed-to
type and the signedness of `int` and `long` types do not matter:
`long strcspn(const char *, const char *)` and `int ntohl(int)` are
accepted.  Taking the address of such a function is
allowed, but a call through the pointer is stuck too.
`__builtin_unreachable` has no behaviour, and neither have `va_start` and
`va_arg`: the variable arguments (`...`) of a function cannot be read
(section "Outside the fragment").  The functions that end the run
(`abort`, `exit`, a failing `assert`, ...) have no specification either
(section "Ending a run: abort, exit, assert").  A
call to a specified function outside its specified behaviour is also stuck,
for example `memcpy` on overlapping regions, `strlen` or `strchr` on an
unterminated array, `memcmp` on uninitialized bytes or `tolower(256)`.

The specification of `printf` follows glibc x86-64 when an argument's C
type differs from the one its conversion requires but has the same size
and representation (`%u` on a negative `int`, `%d` on an `unsigned int`
above `INT_MAX`, `%lld` on a `long`, `%zu` on an `unsigned long long`, `%s`
on an `int *`): the type alone does not make the call stuck, but its values
still can (an unterminated string, an invalid pointer or an uninitialized
argument is stuck), and C may leave such a call undefined (for a
signedness difference, only when the value is not representable in both
types).

## Ending a run: abort, exit, assert

A run ends only when `main` returns.  `abort`, `exit`, `_Exit`,
`quick_exit` and `_exit` have no entry in the libc specification, and the
semantics has no other way to end a run, so a call to one of them has no
step: it is stuck, and a run that reaches one is counted unsafe, even when
`Wf` passes.  This holds whatever the argument (`exit(0)` and
`exit(EXIT_SUCCESS)` too) and whichever function makes the call, `main`
included.  A program is counted safe only if none of its runs reaches such
a call: a run that takes an error path ending in `exit(1)` or `abort()` is
counted unsafe.

`assert` (<assert.h>) depends on `NDEBUG` where <assert.h> is included:

- `NDEBUG` not defined: `assert(e)` evaluates `e` and, when it compares
  equal to `0`, calls a library function, `__assert_fail` with the glibc
  headers (`__assert_perror_fail` for glibc's `assert_perror`), which has
  no entry in the libc specification.  A run in which an assertion fails
  is counted unsafe; a run in which every assertion it evaluates holds does
  not reach the call.  The expression `e` is part of the program like any
  other expression: `Wf` checks it, and its evaluation must not be stuck.
- `NDEBUG` defined: `assert(e)` expands to `((void)0)` (C11 7.2p1); it
  makes no call and does not evaluate `e`.

`NDEBUG` changes only the expansion of `assert` (and `assert_perror`): it
does not remove a call to `__assert_fail` written in the program, directly
or in the body of a macro of the program.  The program judged is the one preprocessed with the options
given to the exporter (`tools/csem-extract.sh --cflags "-D… -U… -I…"`): whether `NDEBUG`
is defined there decides which case applies.

## Outside the fragment

The constructs below are not accepted: a run that reaches one of them is
stuck, and it is counted unsafe.  Each evaluation of `errno` and each use
of `setjmp`, of `signal` or of a <ctype.h> classification macro is, with
the glibc headers, a call to a library function, so the rules of calls apply to it like to
any other call: `Wf` checks it (section "unorderedEffect"; for example
`x = errno + x;` and `x = errno + errno;` are rejected, and every
expansion of a classification macro is rejected by the same rule, below),
and a run that reaches the call is stuck, since the function has no entry
in the libc specification.

- `errno`.  With the glibc headers, `errno` is `(*__errno_location ())`:
  each evaluation of `errno` (a read or a write; not the operand of
  `sizeof`) calls `__errno_location`, which has no specification.  The
  specified functions do not set `errno`.
- Non-local jumps: `setjmp`, `longjmp`, `sigsetjmp`, `siglongjmp`,
  `_setjmp` and `_longjmp` have no specification.  With the glibc headers,
  `setjmp(b)` calls `_setjmp` and `sigsetjmp(b, m)` calls `__sigsetjmp`.
- Signals: `signal` has no specification, nor has any other function of
  <signal.h> (`raise`, `sigaction`, ...).  CompCert preprocesses in strict
  ISO C mode (`-std=c99`, so `__STRICT_ANSI__` is defined): with the glibc
  headers, `signal` then calls `__sysv_signal`, unless `_DEFAULT_SOURCE` or
  `_GNU_SOURCE` is defined, in which case it calls `signal`.
- Variable arguments.  A variadic function can be defined, and a run that
  calls it with its fixed arguments only is not stuck by that (section
  "Calls that do not match the called function").  `va_start` and `va_arg`
  have no behaviour, so the arguments for `...` cannot be read.  `va_end`
  and `va_copy` are not stuck by themselves, but the `va_list` that
  `va_copy` copies must have been initialized, directly or through other
  copies, by `va_start`.  The functions that take a `va_list` (`vprintf`,
  `vfprintf`, `vsprintf`, `vsnprintf`, `vdprintf`, `vasprintf`) have no
  specification.
- Formatted output other than `printf`: `fprintf`, `sprintf`, `snprintf`,
  `dprintf` and `asprintf` have no specification (section "External
  functions" for `printf`, `puts` and `putchar`).
- The classification macros of <ctype.h>: `isalnum`, `isalpha`, `isblank`,
  `iscntrl`, `isdigit`, `isgraph`, `islower`, `isprint`, `ispunct`,
  `isspace`, `isupper` and `isxdigit`.  With the glibc headers, `isspace(c)`
  expands to `((*__ctype_b_loc ())[(int) (c)] & (unsigned short int)
  _ISspace)`, and the others likewise: the call to `__ctype_b_loc` has no
  specification, and every such expansion is also rejected by `Wf`
  (unorderedEffect: the operand that calls `__ctype_b_loc` is next to a
  constant converted by a cast).  The functions of the same names, called
  when the macro is not expanded (`(isspace)(c)`, or after `#undef`), have
  no specification either.  Of <ctype.h>, only `tolower` and `toupper` are
  specified.

## Calls that do not match the called function

A call is stuck when the function type at the call differs from the type of
the called function, or when it passes another number of arguments than that
type has parameters.  A function defined in this file has a type with a
prototype, whatever the form of its definition (`int f(int a)`, `int
f(void)`, `int f()`, or old-style `int f(a) int a;`), while a call made where
the only declaration of the function in scope has no prototype (`int f();`,
or no declaration at all: the call then has the type `int ()`) has a type
without prototype: such a call is stuck.  A call made after the definition is
checked against the definition.  A call is also stuck through a conversion
to another function type (`((long (*)(int))f)(1)`), and for a call to a
variadic function that
passes arguments for `...`: a variadic function can be called only with its
fixed arguments, also through a function pointer (for example a pointer
holding `printf`).  `Wf` passes on such programs.  A call through
a function pointer variable that holds a function converted to another type
is stuck too.

## Pointers that are not numbers

`Wf` checks the evaluation order and the shape of the program, not the
values that operators receive.  In the semantics, a pointer is not a
number: some operations that C defines, or leaves implementation-defined,
have no step when they receive a pointer, and a run that reaches one is
stuck (counted unsafe), even when `Wf` passes.  Four such forms:

**An integer converted from a pointer.**
Converting a pointer to a 64-bit integer type (`(uintptr_t)p`,
`(size_t)p`, `(long)p`) gives an integer that still holds the pointer.  A
run is stuck, unless the pointer is null or was converted from an integer
that holds no pointer, when such an integer receives an arithmetic, bitwise or shift
operator, unary `-` or `~`, `++` or `--`, a compound assignment, a
comparison with an operand that does not have a pointer type (another
such integer included), or a `switch`; and at a conversion of a pointer,
directly or through such an integer, to an integer type narrower than 64
bits or to a floating type, whether by a cast (`(int)(long)p`,
`(unsigned)p`), an assignment, argument passing (an argument of type
`int`) or a `return` (a function returning `int`).  Converting it to a
pointer type or to another 64-bit integer type, in any of these ways, is
not stuck; converting it to `_Bool` and testing it for truth (`if (k)`,
`!k`) are not stuck while the pointer points into (or one past the end of)
a live object, and are stuck after the object is freed.  A comparison with
an operand of pointer type follows the rules of pointer comparisons below.
C makes the result of converting a pointer to an integer
implementation-defined (C11 6.3.2.3p6).  Converting an integer to a
pointer gives what the integer holds: a pointer converted to an integer
and back (through casts, a 64-bit integer variable, a parameter, a
global, a field or a conditional expression) is still that pointer, and
the rules of this paragraph apply to it.  Only an integer that holds no pointer, converted to a pointer,
gives a number (`(char *)16`, `(void *)-1`): the rules of this paragraph
do not concern it.

**Two pointers into different objects.**
A subtraction of two pointers (`p - q`) is stuck unless both point into the
same object (pointers converted from integers that hold no pointer, and
null pointers, point into no object); C defines it only if both point
into or one past the last element of the same array object (C11 6.5.6p9).
An ordering comparison of two pointers (`<`, `<=`, `>`, `>=`) is stuck
unless both point into (or one past the end of) the same live object, or
both are null or converted from integers that hold no pointer; C defines
it only if both point into the same object or one past the last element
of the same array object (C11 6.5.8p5).  In particular, ordering a pointer
into an object against a pointer converted from a number
(`p < (char *)0x1000`) is stuck.  An integer that holds a pointer, ordered against a pointer
(`(uintptr_t)a < b`), is compared as a pointer and follows the same rule.
Distinct variables, distinct string literals and distinct allocations are
distinct objects: a test such as `table <= p && p < table + n`, written to
find whether `p` points into `table`, is stuck when it does not.  A
pointer that has gone out of its object (`p + 10 > end` with `p` and `end`
into one 4-byte array) makes the comparison stuck too, even though both
derive from the same object.  An equality comparison (`==`, `!=`) of two pointers
is stuck when a pointer is neither null nor in (or one past the end of) a
live object (out of bounds beyond one past the end, or dangling after
`free`), when a number other than 0 is compared with a pointer into an
object (`p == (void *)-1` with `p` pointing into an object), and when the
two pointers point into two different objects and one of them is one past
the end of its object (`dict + size == dest`, with `dest` in another
buffer); it is not stuck otherwise (both null included), whether or not
the objects differ.  C defines it when each pointer is null or points
into, or one past the end of, an object (an object that is not an
array element counts as an array of one element, C11 6.5.9p7), and
neither is dangling (C11 6.2.4p2);
a pointer one past the end of one object may then compare equal to a
pointer to another (C11 6.5.9p6).  Comparing a number other than 0 with a
pointer into an object is not undefined in C: converting an integer to a
pointer is implementation-defined (C11 6.3.2.3p5), and this semantics
represents the result as a number, which it does not compare with a
pointer into an object.

**A backward scan below the start.**  In a
loop such as `for (p = a + n - 1; p >= a; p--)`, the condition is false
only when `p` is one before `a`, which is not a position in the object:
the last comparison is stuck, not false (C does not define computing a
pointer before the first element of an array, C11 6.5.6p8).  Which comparisons are
stuck: `p >= a` once `p` is below `a`; `p > a` and `p != a` are not
stuck while `p` is at or above `a`, so a loop that stops on them at `a`
never makes a comparison stuck.  A loop that leaves through a `break`
when `p` reaches `a`, or a limit `a` that is not the start of the object
(`p >= buf + 1`), keeps `p` inside the object.

**A typed access through a character pointer.**  An access (read, write, structure copy) of a type
whose alignment is larger than 1, through a pointer converted from a
pointer to a character type, is stuck unless the address is a multiple of
that alignment; C defines it only if the address is suitably aligned for
the type (C11 6.3.2.3p7) and the effective type of the object allows the
access (C11 6.5p7).  A structure copy (`struct S s = *(struct S *)c;`, or
such a structure passed as an argument, also through `?:` or the comma
operator: `s = k ? *(struct S *)c : t;`) is an access of the structure;
reading a member, or a member of a member (`((struct S *)c)->x`,
`((struct O *)c)->i.a`), is an access of the member's type at the
member's address; a member array (`((struct S *)c)->arr[i]`) is a pointer
converted from the character pointer, and an access through it is checked
the same way.  In the semantics every variable, string literal
and allocation starts at an address that is suitably aligned for any type,
so such an access has a step when the character pointer is the start of a
character array variable or of an allocated object, possibly plus a
multiple of the alignment.  In C, a character array
has alignment 1 (unless declared with `_Alignas`), and accessing it as an
`int` is undefined (C11 6.5p7) even when the address is aligned.

## Values that were never written

In the semantics, storage that was never written holds no value, and an
operation that needs its value has no step: a run that reaches one is
stuck (counted unsafe), even when `Wf` passes.  C makes most of these reads
unspecified rather than undefined; C leaves the read undefined for a
variable (or a member of one) whose address the function never takes (C11 6.3.2.1p2; for a member of
a union, the function must also not write the union through another
member, 6.5.2.3p3) and for the value of a call (below).  The forms that runs of real code reach:

- A copy written in the program byte by byte (a loop over `char` or
  `unsigned char`) must not read a byte that was never written: a padding
  byte of a structure, a byte of a member never assigned, the unwritten
  part of a buffer.  Nor may it read a byte of a stored pointer: one byte
  of a pointer is not a value.  Structure assignment and the library
  functions `memcpy` and `memmove` copy such bytes.
- A compound assignment or an increment (`|=`, `&=`, `+=`, `++`, ...) reads
  the old value first.  Its operand must have been written before: not a
  byte of an object returned by `malloc`, nor a byte of an object returned
  by `realloc` beyond the old size, nor a local variable or member never
  assigned.  `calloc` writes 0 into every byte of its object.
- A member that was never assigned must not be read (`s.b` after only
  `s.a = 1`, directly or through a pointer in another function), whether
  the value is stored, passed, returned, compared or computed with.  Copying the whole
  structure (assignment, argument, return value) is not such a read.
- A store into a bit-field reads the storage unit that holds it: every
  byte of that unit (the bytes of the bit-fields declared next to it) must
  have been written before.  An initializer of a local structure
  (`struct B s = {0};`, `= {1, 2, 3}`) does not write that unit first: it
  stores the members one at a time, and the store into its first
  bit-field is such a store, so a local structure with a bit-field and an
  initializer has no step at its declaration.  The initializer of a
  global or `static` structure writes every byte.
- The value of a call to a function that reached the `}` that ends it
  (without `return`) must not be used; this is undefined in C
  (C11 6.9.1p12).

## Alignment of allocated objects

`malloc`, `calloc` and `realloc` return a pointer to the start of a new
object (`realloc` too, when it succeeds: the contents are copied into a
new object).  The semantics checks alignment as an offset within an
object: an access to a scalar or a pointer, or a copy of a structure or
union, at byte offset k of an object has a step only if k is a multiple of
the alignment that the semantics requires for it:

| Access | Alignment required |
|---|---|
| `char`, `short`, `int`, `float` (1, 2, 4 bytes) | its size |
| `long`, `long long`, a pointer | 8 |
| `double` | 4 |
| copy of a structure or union | its alignment, at most 8 |

So a `double` at byte offset 4 of an object has a step, although C
requires the alignment of `double` (8) there, and a structure copy at
byte offset 4 has a step only when the structure's alignment is at most
4.  No alignment above 8 is required, so the start of an allocated
object is aligned for every access.

No larger alignment exists in the semantics: an address is not a number
(section "Pointers that are not numbers").  Converting the pointer to an
integer and computing with the result (`(uintptr_t)p & 63`,
`(uintptr_t)p % 64`, `(uintptr_t)p + 63`) has no step, so code that aligns an
allocated pointer by integer arithmetic on its address is stuck.

## Checking a program

`VerifierWF.checkProgram` is the check itself, and the only verdict that counts.  Extract the
program (`tools/csem-extract.sh`, [PROVE_A_FUNCTION.md](PROVE_A_FUNCTION.md#4-extraction)), then
evaluate the check in a scratch file outside the repository, from `verifier/`
(`lake env lean /tmp/wf.lean`):

```lean
import SafeCompCert.VerifierWF
import SafeCompCert.Testing.FooProg
open SafeCompCert in
#eval VerifierWF.checkProgram Testing.FooSrc.firstUnused Testing.Foo.p   -- [] when Wf
```

Each diagnostic has the `code`, `path` and `message` of section "Reading a diagnostic"; the identifier
table `names` of `Testing/FooSrc.lean` gives the C name of an identifier `N`.  Rewrite, extract again, and
rerun until the list is empty.  The proofs then need `VerifierWF.Wf` by `decide +kernel`.

`Wf` does not check behaviour: check each rewrite with your own tests, for example by comparing the
outputs of the original and the rewritten program.  Code under `#if` or `#ifdef` is checked only in the
branch that the options given to the exporter (`--cflags`) select, so test with that same configuration.
`Wf` says nothing about the values that operations receive either: a program that passes it can still
reach a state with no step (the sections from "External functions" on); only the safety theorems rule
that out.
