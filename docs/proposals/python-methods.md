# One file per method in Python

Status: in progress (steps 1 and 2 done).

## Aim

The [Mathlib migration](mathlib-migration.md) made a Lean-proved method one Lean file
and one registry entry. On the Python side the same method still touched about a dozen
files: its typed object, builder, constructor, canonical form, printer, fields, runner,
report, contract derivation and checker, catalogue entry and studio label. Here the
Python side follows: adding a method is one Python file and its name in the registry,
and no shared file names a method.

## Design

- `statclaim/proved/<method>.py` declares the method once. `METHOD` is its entry,
  data only: its canonical key, its Lean registration, its contracts, its family of
  shared premises, its own premises, what the compiler says about early stopping, and
  its catalogue lines. The rest of the file is its code: reports, studio wording and
  Lean data, and later its typed object and constructors.
- `statclaim/proved/__init__.py` lists the files in the Lean registry's order.
  `scripts/update_lean_methods.py` writes `StatClaim/Methods/Registry.lean` from the
  entries.
- Shared code finds a value's method with `of` (by its class) or `by_key` (by its
  canonical key) and calls the method's code through `hook`. It names no method.
- The checker stays independent: it reads the entries, never the code. A method's own
  premises, such as a cutoff's range, are conditions on the canonical record, which
  the checker evaluates with its own code.
- Optional features keep their own registries: power planning (`plan_kinds.py`),
  observed results and intervals, and combinations. A method without them needs no
  edit there, as in Lean, where they are optional fields of `Method`.

## Steps

1. Entries: the sixteen methods' entries; derivations, checker, catalogue, compiler
   and the Lean writer read them.
2. Code: reports, studio readings, Lean data, Lean hints and counterexamples move into
   the method files, and shared modules call them.
3. Language: constructors, canonical form, printing and fields come from each method's
   file, with its typed object and builder.
4. Demonstrate: rebuild the two-sided exact binomial test as one file, count the files,
   and add a test that no shared module names a method.
