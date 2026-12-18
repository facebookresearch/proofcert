# T. Trusted base

What a reader must read to know what a C-level result says, and what the result assumes without proof.
Entry: [TOOLCHAIN.md](../TOOLCHAIN.md).
Paths are relative to `verifier/SafeCompCert/` unless stated otherwise.


**Rule.** A per-program C-level result is stated, and only stated, in Csem terms. The trusted files contain
definitions and statements only and mention no internal notion of the toolchain (the WP judgement, `SpecOK`, memory
injections, …). What is trusted is the **module** that declares a constant, not its namespace.

### <a id="t1"></a>T1. General vocabulary (every project)

| § | module | lines | defines | matters for |
|---|---|---|---|---|
| <a id="t1-1"></a>T1.1 | `CsemTCB.lean` | 513 | `CSem_eval_call`, `CSem_call_returns`, `CSem_call_stops`, `CSem_spec_holds`, `CSem_fun_spec_holds`, `CSem_call_safe`, `CSem_fun_safe`, `CSem_safe`; any client: `CFunDef`, `CGlobDef`, `CLib`, `compsOf`, `varsOf`, `Isolated`, `ContainsC` (the any-client heads used by the statements of record are in `CsemTCBAnyWF.lean`, T1.9) | soundness |
| <a id="t1-2"></a>T1.2 | `CallRun.lean` | 64 | `RunUntil`: runs up to the first state satisfying a stop predicate (its few lemmas need not be read) | soundness |
| <a id="t1-3"></a>T1.3 | `NameIdent.lean` | 70 | `NameIdent.ofString`: the identifier of a C name under CompCert's `-canonical-idents` | soundness |
| <a id="t1-4"></a>T1.4 | `CsemTCBNonVacuity.lean` | 50 | `CSem_fun_pre_reached` | vacuity only |
| <a id="t1-5"></a>T1.5 | `CsemTCBReturns.lean` | 73 | `CSem_fun_returns`, `CSem_fun_returns_any` (over the premise `CsemTCBAnyWF.SafeCAcceptedWF`) | vacuity only |
| <a id="t1-6"></a>T1.6 | `CsemTCBLibState.lean` | 230 | `libView`, `LawFamily`, `libStateLaws`, `FunContract`, `CSem_lib_contract[_reached]` (`CSem_lib_contract_any`: in `CsemTCBAnyWF.lean`), `ViewOK`, `AllocStoreP`, `PreCoversLib` | soundness (contracts), coverage |
| <a id="t1-7"></a>T1.7 | `CsemTCBPreCover.lean` | 179 | `ValIn`, `AllocStore`, `ValCasted`, `ValuesCasted`, `ArgsTyped`, `PreCovers` | coverage only |
| <a id="t1-8"></a>T1.8 | `CsemTCBMem.lean` | 53 | re-exports `ArrayAt`, `ArrayRO`, `locRange`, `Modifies` (defined in `CsemTCBMemDefs.lean`), `Sorted`; defines `WritableAt` | soundness |
| <a id="t1-9"></a>T1.9 | `CsemTCBAnyWF.lean` | 83 | any-client forms (namespace `CsemTCBAnyWF`): `clientFirstUnused`, the scope premise `SafeCAcceptedWF p := VerifierWF.checkProgram clientFirstUnused p = [] ∧ LocalStore.checkProgram p = true`, `CSem_fun_spec_holds_any`, `CSem_fun_safe_any`, `CSem_lib_contract_any` | soundness (which clients are covered: premise position only) |

Line counts measured 2026-11-20. All except `CsemTCB` and `CallRun` are definitions only.


**T1.9 `CsemTCBAnyWF`**: the any-client forms of every statement of record, `CSem_fun_spec_holds_any`, `CSem_fun_safe_any`,
`CSem_lib_contract_any`, over the scope premise `SafeCAcceptedWF`. The premise only decides which clients are covered
(premise position). The `Decidable` instance of the premise and its projections
`SafeCAcceptedWF.wf`, `SafeCAcceptedWF.check` are declared in the namespace `SafeCompCert.CsemTCBAnyWF` by the
non-trusted module `CsemDirect/AnyClient/TCBAny.lean`: trust is per module, so a reader of T1.9 reads only the file
`CsemTCBAnyWF.lean`. The provenance checker
trusts it as the any-client part of `CsemTCB` (`ProvenanceCheck.anyParts`).


#### T1.1 `CsemTCB`

- `CSem_eval_call S p fd args m t v m'`: big-step evaluation of one call without a continuation, defined as
  `CSem_call_returns S p fd args Kstop m t v m'`.
- `CSem_spec_holds S p fd Pre Post`: partial correctness of the definition `fd` at every call reachable from an initial
  state of `p`; `CSem_fun_spec_holds S p f Pre Post`: the same for the global with identifier `NameIdent.ofString f`.
- `CSem_safe S p`: no reachable stuck Csem state (absence of undefined behaviour relative to `S`, every evaluation order).
- `CSem_call_safe S p fd Pre`: no stuck state in any reachable call of `fd` satisfying `Pre`, before its own return,
  through `CSem_call_stops` (a run of the call up to its return or a state without a step); `CSem_fun_safe` by name.
- "Undefined behaviour" is relative to the CompCert C semantics (signed overflow wraps in Csem; see
  [TOOLCHAIN.md](../TOOLCHAIN.md#what-the-guarantee-means-for-a-binary)).
- Any-client vocabulary (`CLib`, `ContainsC`) and the scope premise `SafeCAcceptedWF` ([T1.9](#t1-9)).


#### T1.3 `NameIdent`

- Encoding (`Camlcoq.pos_of_string`): starting from `1`, the bytes of the name from the last to the first are appended
  in the low bits, `0-9a-zA-Z_` as 6-bit codes, any other byte as the 6-bit escape `63` and its 8 bits.
- The by-name definitions of `CsemTCB` designate functions and composite tags through it.
- Its properties are proved, not trusted (`NameIdentFacts`): injective on ASCII names, never `0`, never in
  `[65536, 131071]` where the toolchain's temporaries are numbered.
- Every program extracted with `--name-ids` checks that the exporter's identifiers are exactly this encoding
  (`<Mod>Names.names_canonical`, [T3.3](#t3-3)).

#### T1.4–T1.5 Non-vacuity and termination vocabulary

- `CSem_fun_pre_reached S p f Pre`: some call of the function named `f`, reachable from an initial state of `p`,
  satisfies `Pre` and returns (a `Callstate fd args k m` with `Pre m args x` and a `CSem_call_returns` run of it).
  The statement of the enforced non-vacuity witnesses.
- `CSem_fun_returns[_any]`: may-termination statements of the `<Proj>Returns` files, never premises;
  trusted whenever imported.


#### T1.6 `CsemTCBLibState`

Library contracts for APIs with internal state.

- `libView p F`: the blocks of the library's globals by C name.
- `LawFamily R σ` (`laws p V r`, `cov V r`, `holds r m s`, `prot V r m s`): `prot` gives the locations of old blocks a
  coverage set-up for a call in state `s` must not write.
- `libStateLaws st σ₀`: library-global state; a representation `Rep : Mem → σ → Prop` depending only on the state
  variables `st`, `RepFrame`, representing `σ₀` in `Genv.initMem p` (`LibRepLaws`); every location of an old block protected.
- `FunContract R`: name, logical variables, pre/postcondition reading the view and the representation.
- `AllocStoreP prot m0 m`: `AllocStore`'s steps plus stores of `ValIn` values at non-negative offsets into old blocks,
  outside `prot`. With `libStateLaws`' protection it is exactly `AllocStore` (`CsemLibStateFacts.allocStoreP_iff`).
- `PreCoversLib`: coverage over every view and every representation allowed by `L.cov`, with set-ups `AllocStoreP (L.prot V r m0 s)`.
- Checked by `Testing/LibContractCheck`.


#### T1.7 `CsemTCBPreCover`

- `ValIn m v`: a pointer into a block of `m`.
- `AllocStore m0 m`: `m` is set up from `m0` by allocations `Mem.alloc m 0 hi` with `0 ≤ hi ≤ 2^64`; by `malloc` calls
  (the port's `ExtcallMallocSem`, the semantics of `EF_malloc`: a block `[-8, sz)` with the size header at `-8`);
  and by stores of `ValIn` values at non-negative offsets into fresh blocks. A C store writes at
  `Ptrofs.unsigned o ≥ 0`, so a set-up cannot rewrite a `malloc` header, which no C execution does.
- `ValCasted v ty`: CompCert's `val_casted` (`cfrontend/Cop.v`, LGPL), one constructor per case; `ValuesCasted vs tys`:
  same length and `ValCasted` position by position.
- `ArgsTyped p f args`: the arguments are cast to the parameter types of `f` (`typeOfFundef` and `ValuesCasted`).
- `PreCovers p f Pre D abs`: `covers` (from every `Mem.Wf` memory, every `d ∈ D` is accepted by `Pre` at a set-up memory
  with typed, non-`Vundef`, `ValIn` arguments and `abs x = d`), `exact` (`Pre m args x → D (abs x)`), `determined`
  (`abs x` is fixed by the memory and the arguments). Statement of the enforced coverage witnesses.
- Per program, `Testing/CD<Alg>Dom.lean` (definitions only): the domains `D` and abstractions `abs`, memory-free.
  A reader reads `D` and `abs` instead of the memory-level clauses of a precondition. Meaning: coverage, not soundness.


#### T1.8 `CsemTCBMem`

- Re-exports under `CsemTCB` the memory predicates of the specifications (`ArrayAt`, `ArrayRO`, `locRange`, `Modifies`,
  `Sorted`). They are defined in `CsemTCBMemDefs.lean` (see T1) and `ListSegments.lean`, about `Mem` and lists only.
- `ArrayAt` and `ArrayRO` also use `IsInt z` (`-2^31 ≤ z ≤ 2^31 - 1`, same file, not re-exported).
- Defines `WritableAt m b o n` (the `n` `int` cells at `b`, `o` are writable, contents arbitrary): the single trusted
  definition for write-only and work buffers. The graph family keeps two equivalent wrappers over it, `CDGraph2.WBuf`
  and `CDMstSupport.WrOk`, with the no-wrap and valid-block conditions.

### <a id="t2"></a>T2. Per-project trusted files

| § | pattern | content | example |
|---|---|---|---|
| <a id="t2-1"></a>T2.1 | `Testing/CD<Family>Spec.lean`, other `*Spec.lean` | mathematical predicates, definitions only | `CDSortsSpec`, `CDBigNumSpec`, `CDStringSpec`, `CDRangeSpec`, `CDGraphSpec`, `CDGraphMemSpec` (graph layouts in memory, block records), `CDMstSpec` |
| <a id="t2-2"></a>T2.2 | `Testing/CD<Alg>Csem.lean`, other `*Csem.lean` | `<Alg>VarsC`, `<Alg>PreC`, `<Alg>PostC`, theorems `_spec`, `_fun_safe`, `_safe` | `CDInsertionSortCsem` |
| <a id="t2-3"></a>T2.3 | `Testing/CD<Alg>AnyClient.lean`, other `*AnyClient.lean` | `<Fn>Lib : CLib`, `_spec_any`, `_fun_safe_any` | `CDInsertionSortAnyClient` |
| T2.3a | `Testing/CD<Alg>Dom.lean`, other `*DomSpec.lean` | input domains `D`, abstractions `abs`, memory-free | `CDInsertionSortDom` |
| T2.3b | `Testing/<Proj>Returns.lean` | `CSem_fun_returns[_any]` statements | `CDInsertionSortReturns` |
| <a id="t2-4"></a>T2.4 | the provenance instance's `config` | the full trusted-module list of a library project | `Testing/XXHProvenance.lean` (`xxhTrusted`) |

#### T2.1 Family spec files

- The spec files import only `CsemTCBMem` (hence Csem) and, for `CDGraphMemSpec` and `CDMstSpec`, `CDGraphSpec`.
- Some definitions keep the namespace where they were first written, to leave the proofs unchanged: `CDKahnInv.GraphOkN`,
  `CDKahnInv.HasCycle` (in `CDGraphSpec`); `CDSupport.GraphAt`, `CDGraph2.WBuf`, `CDKruskalWP.KRanges`, `CDDijkstraWP2.DjRanges`,
  `CDComponentsWP.CRanges`, `CDPrimWP3.PrimRanges` over `CDSupport.RangesDisjoint`/`CDSupport.StructDisjoint` (in `CDGraphMemSpec`).
  Proof modules use them as `abbrev`s or `rfl`-equal copies. The provenance check works by module; moving them would break
  the dot notation of the proofs for no gain in assurance.

#### T2.2 Statement files `CD<Alg>Csem`

- `<Alg>PreC` is a structure with documented, tagged fields: arguments, memory, (spec pre), (contract), (C realism),
  (no overflow). `<Alg>PostC` is a self-contained formula over the trusted vocabulary.
- `<alg>_spec` also for the secondary functions (`insert_at`, `find_min`, `swap`); every function with a `_spec` has
  `<alg>_fun_safe` with the same `PreC`. Each is proved by a short term (the record theorem).
- `p := getOK (makeProgram types defs pub mainId) mk_ok` in `CD<Alg>Prog.lean` (`getOK`/`isOK` in namespace
  `FinalNonVacuity`, defined in `Testing/ResOK.lean`; `Ctypes.makeProgram` of the port on the exporter's data of
  `CD<Alg>Src`). `mk_ok : isOK (makeProgram …) = true` is a kernel `decide`; `p` does not depend on its proof.
- The exporter's table `CD<Alg>Src.names` is not part of the statements (checked by `CD<Alg>Names.names_canonical`).
- Proof namespaces are not opened globally (only `open CD<Alg> (p)`; proofs use `open … in` or qualified names), so a
  name in `PreC`/`PostC` cannot resolve to a proof-side definition.


#### T2.3 Any-client files `CD<Alg>AnyClient`

- The libraries `<Fn>Lib : CLib` (entries from `CD<Alg>Src`) and `<fn>_spec_any`, `<fn>_fun_safe_any`, reusing the
  trusted `PreC`/`PostC` of `CD<Alg>Csem`, each proved by a short term (`open … in`).
- The proof modules (`CsemDirect/Record/CD<Alg>Any`, the client-generic bodies) are not opened globally.
- A library may list global variables (`vars := varsOf CD<Alg>.p ["<name>", …]`).


### <a id="t3"></a>T3. What the trusted definitions rely on (assumed, not proved)

| § | assumption | what could go wrong |
|---|---|---|
| <a id="t3-1"></a>T3.1 | **Csem of the port**: `CompCert/Cfrontend/CsemRel` (`Step`, `InitialState`, `FinalState`); `Csem.globalenvC`; `Ctypes.makeProgram` (computes the composite layout); `Globalenvs.initMem`, `Genv.findSymbol`, `Genv.findFunctPtr`; the memory model; the x86-64 parameters `Archi` | Csem departs from ISO C (see [TOOLCHAIN.md](../TOOLCHAIN.md#what-the-guarantee-means-for-a-binary)) |
| <a id="t3-2"></a>T3.2 | **`LibcSpec.libc`** (`Libc*.lean`), and its may-fail variant `LibcSpecMay.libcMay` / `withMayFail S` ([T3.6](#t3-6)): what an external call may do; a call outside its domain is stuck | a domain **too large** (a call steps where C leaves it undefined) or results **too few** (outcomes the real libc can produce are omitted) weaken `CSem_safe`; extra results (e.g. `getchar` reading a byte after `EOF`) only strengthen it |
| <a id="t3-3"></a>T3.3 | **The C → Lean front end** | `p` may not be the C you wrote |
| <a id="t3-4"></a>T3.4 | **The Lean kernel**, all theorems, including the `decide +kernel` computations of `p`, the passes, tables and runs | — |
| <a id="t3-5"></a>T3.5 | **Your own specifications** `PreC`/`PostC` and the definitions they use | a weak `PostC` or an unsatisfiable `PreC` gives a true but useless theorem (hence the non-vacuity and coverage checks in [T1.4](#t1-4)–[T1.7](#t1-7)) |

#### T3.2 libc and input

- `LibcSpec.libc` has `getchar` (any byte or `EOF` at each call, recorded in the trace), so `CSem_safe LibcSpec.libc p`
  covers every standard input.
- The statements of record are over `LibcSpecMay.libcMay` (T3.6), which extends `LibcSpec.libc`.
  `LibcSpec.libcNoInput` (the libc without inputs) is defined in the same module.

#### <a id="t3-6"></a>T3.6 Allocation that may fail

Every program extracted with `tools/csem-extract.sh` uses `-malloc-may-fail` by default, and every statement of record
is over a may-fail specification (`LibcSpecMay.libcMay` or `LibcSpecMay.withMayFail S`).


The specification: `LibcSpecMay.libcMay` (`SafeCompCert/LibcSpecMay.lean`,
`SafeCompCert/LibcMallocMay.lean`, definitions only) is `LibcSpec.libc` with
three entries in front: `malloc` at `(sig (xlong) xptr (cc none f f))`,
`calloc` and `realloc` (replacing their `libc` entries); the same three
entries in front of an extension of `libc`
give `LibcSpecMay.withMayFail S` (`libcMay = withMayFail LibcSpec.libc`).  Each is
`MayFail name sizes sem`: every transition of the never-fail semantics `sem`
(`ExtcallMallocSem`, the semantics of the builtin `EF_malloc`; `CallocSem`;
`ReallocSem`), unchanged, plus, wherever `sem` returns a pointer, an
out-of-memory outcome: the null pointer, the memory unchanged (for `realloc`:
the old object intact, C11 7.22.3.5p4), and one event
`Event_syscall name [EVlong n, ...] (EVint 0)` (`oomEvent`, the `size_t`
arguments).  So every call may fail, independently of the others and of the
size (an over-approximation of real out-of-memory conditions, except for
`realloc(p, 0)`: caveat below), a success
remains possible for every size (`malloc(SIZE_MAX)` may succeed: the memory
model has no bound), a successful call allocates exactly as `EF_malloc` does
(same size header, so `EF_free`, `realloc` and the `EF_malloc` lemmas apply),
the domain is unchanged (a call stuck in the never-fail model, e.g. `realloc`
of a pointer it does not accept, is still stuck: no failure outcome there),
`calloc` keeps its overflow rule (deterministic `NULL`, no event), and the
failure is in the trace, so `libcMay` is determinate given the trace
(`ExtSpecTraceDeterminate`), the hypothesis of the transfer theorems; a run
without failure event has exactly the transitions and the trace of the
never-fail model.  The stack is still unbounded.  `malloc` reaches this entry
in every program extracted by `tools/csem-extract.sh`:
the exporter option `-malloc-may-fail`, passed by the pipeline, prints the declaration of `malloc`, which
CompCert's elaborator maps by name to `EF_malloc` (fixed by the port, never
failing whatever the specification), as the ordinary external
`EF_external "malloc" sg`, `sg` being the signature the elaborator gives every
other external declaration (`Ctypes.signature_of_type`); nothing else in the
program changes (`free` stays `EF_free`).  Under `LibcSpec.libc` that
external has no transition; under `libcMay` a program extracted without the
option keeps a never-failing `malloc`.  A statement over `libcMay` is about
the program `p` of its `<Mod>Src` (read: `EF_external "malloc"` in the
declaration of `malloc`).  `ProvenanceCheck.checkMallocMayOf` rejects both
mismatches: a trusted statement over a may-fail specification whose program (or
library) contains `EF_malloc`, and a may-fail program under a specification
without the may-fail entries (`ProvenanceCheck.mallocMayErrors`).

**Caveat, `realloc(p, 0)`**: the may-fail `realloc` keeps the never-fail
model's choice for size `0` (`LibcRealloc.lean`, "Choices": `p` freed, a
fresh block of size `0`) and adds the failure with `p` intact; glibc frees
`p` and returns `NULL`, an outcome in neither branch (C17: implementation-
defined whether the old object is freed; C23: undefined).  So
`q = realloc(p, n); if (!q) free(p);` is proved safe at `n = 0` but frees
`p` twice on glibc; the statements do not cover glibc's `realloc(p, 0)`
(caveat in `LibcMallocMay.lean`).


#### T3.3 Front end

- The C file goes through `gcc -m64 -E` (preprocessing), a C → s-expression exporter selected by
  `tools/csem-extract.sh --exporter rust|ocaml` (default `rust`), and the printer `tests/csyntax2lean.lean`, which
  writes `<Mod>Src.lean` (program and `names`). Options: `-fall`, with `--name-ids` `-canonical-idents`, and
  `-malloc-may-fail` (the declaration of `malloc` printed as `EF_external "malloc"`, [T3.6](#t3-6)). Driver:
  `tools/csem-extract.sh` ([PROVE_A_FUNCTION.md](../PROVE_A_FUNCTION.md#4-extraction)).
- **What is trusted in each exporter mode:**
  - `--exporter rust` (default): trusts `compcert-port/tools/csyntax2sexp-rs/`, the std-only Rust implementation of
    CompCert's parser, elaborator, `C2C.ml`, and initializer translator for `x86_64-linux` (no opam/OCaml/Coq
    needed).
  - `--exporter ocaml`: trusts `csyntax2sexp-lgpl`, built from CompCert 3.17's own LGPL-dual OCaml/Coq front end
    (`cparser/`, `cfrontend/C2C.ml` patched, and our initializer translator and driver; built via
    `exporter/build.sh` with a link gate that rejects any non-LGPL unit, see `exporter/README.md` and
    [PROVE_A_FUNCTION.md](../PROVE_A_FUNCTION.md#2-setup)).
  - In both modes, `gcc -m64 -E` and `tests/csyntax2lean.lean` are trusted. Users who want extra assurance against
    parser/elaborator bugs in the Rust implementation can build the OCaml/Coq exporter and either extract directly
    with `--exporter ocaml` or run `tools/check-exporters.sh` to verify that both exporters produce byte-identical
    s-expressions on their C files.
- The theorem is about the Lean term `p`; that `p` is the C file you wrote is trusted (read `<Mod>Src.lean` if in
  doubt). `<Mod>Prog` (`mk_ok`, `p := getOK (makeProgram types defs pub mainId) mk_ok`) and `<Mod>Names`
  (`names_canonical`), printed by `csem-extract.sh --prog-module`, add nothing to trust: fixed texts over `<Mod>Src`
  whose facts the kernel checks.
- Identifiers: the trusted claim is that CompCert's elaborator, in `-canonical-idents` mode (its own upstream mode,
  `Camlcoq.use_canonical_atoms`, printed in arbitrary precision by the exporter), gives every global of `p` (function,
  variable, composite tag) the identifier `NameIdent.ofString` of its C name, after renaming clashing non-public names.
  This lets a by-name statement designate `<fn>` by `NameIdent.ofString "<fn>"`. It is cross-checked:
  `<Mod>Names.names_canonical` (kernel) checks every identifier of the exporter's table, so a mistake in the Lean model
  of the encoding, or a program extracted without `--name-ids`, fails the build or the provenance instance. Csem never
  depends on identifier values, only on their equality.
- Two exporter options shape `p` and are part of this trusted front end: `csem-extract.sh` always maps the checkout
  path out of `__FILE__` (`-Wp,-fmacro-prefix-map=…`), so `assert`'s file-name string is relative to `verifier/` and no
  program depends on the checkout; and `--cflags` may add a front-end rewrite. miniz's units containing
  `tinfl_decompress` are elaborated with `-funstructured-switch` (also enabled by `-fall`), which rewrites the
  Duff's-device coroutine `switch` into a `switch` of `goto`s before the Csyntax program is produced. The theorems are
  about that program; the rewrite is unverified, like the rest of the elaboration.
- GCC's `vector_size` and `mode` attributes replace a type and have no `Csyntax` counterpart. CompCert 3.17's front
  end drops them, so the OCaml/Coq exporter exports the scalar base type (`unsigned int
  __attribute__((vector_size(16)))` becomes one `unsigned int`). The Rust exporter (the default) rejects them; fixing
  the OCaml/Coq exporter needs a patched `cparser/Elab.ml` and is not done.
- CompCert 3.17's `cparser/Ceval.ml` casts both operands of `&&` and `||` to `int` before testing truthiness (fixed
  upstream in `AbsInt/CompCert#625`), so the OCaml/Coq exporter folds integer constant expressions like
  `(1ULL << 32) && 1` and `0 || (1ULL << 32)` to `0`. The Rust exporter (the default) tests the uncast operands and
  folds them to `1`; fixing the OCaml/Coq exporter needs a patched `cparser/Ceval.ml` and is not done.


### <a id="t4"></a>T4. Not trusted (kernel-checked)

| category | modules |
|---|---|
| generated facts | `<Mod>Prog`, `<Mod>Names` (kernel-checked facts over `<Mod>Src`) |
| scope code | `VerifierWF.checkProgram` and `CsemDirect.LocalStore.checkProgram` as code (trusted only as the scope premise `SafeCAcceptedWF`, [T1.9](#t1-9)) |
| proof library | the WP calculus `CsemDirect/WP/`, the transport `CsemDirect/Transport/`, the any-client layer `CsemDirect/AnyClient/`, the libc rules `CsemDirect/Libc/` |
| per program | the proof modules under `CsemDirect/`, the record modules `CsemDirect/Record/`, witnesses |
| tactics | the `csp_*` tactics (they build proofs) |
| interpreters | the executable `Cstrategy` of `CsemDirect/Exec/` used for non-vacuity (proved against the semantics) |

Axioms of every statement of record: `propext`, `Classical.choice`, `Quot.sound` only (check
with `#print axioms`). A `CSem_fun_pre_reached` witness may add the one configured
`native_decide` axiom of its Boolean execution check (authorised and recommended for that check
only: the exact generated axiom in `nativePreReachedAxioms`, default `[]`, of
`SafeCompCert.Testing.PreReachedCheck`, and the witness module with its exact number of uses in the
allowlist of `verifier/tests/check_native_decide.py` — `verifier/tests/native_decide_allow.txt` in
this tree, `--allow FILE` for a standalone project; configuration and example in
[PROVE_A_FUNCTION.md](../PROVE_A_FUNCTION.md#8-non-vacuity)); for that Boolean alone the Lean
compiler and runtime, the C compiler, the shared libraries and the `@[implemented_by]` / `@[csimp]` of the evaluated
closure are trusted, the kernel replay does not rerun it, and no statement of record,
trusted module, `PreCovers`, `Returns`, covered-client or `names_canonical` witness may
depend on it. Precompiling the evaluated closure is optional and affects speed only.

