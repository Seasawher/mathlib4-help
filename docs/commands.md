# Commands

Mathlib version: `5114430d31361098c595a776c4ee455de8373e09`

## \#adaptation_note
Defined in: `adaptationNoteCmd`

`#adaptation_note /-- comment -/` adds an adaptation note to the current file.
Adaptation notes are comments that are used to indicate that a piece of code
has been changed to accommodate a change in Lean core.
They typically require further action/maintenance to be taken in the future.

This syntax works as a command, or inline in tactic or term mode.

## \#aesop_rules
Defined in: `Aesop.Frontend.Parser.showRules`


## \#aesop_stats
Defined in: `Aesop.Frontend.Parser.showStats`


## \#allow_unused_tactic
Defined in: `Mathlib.Linter.UnusedTactic.hashStx`

`#allow_unused_tactic` is deprecated in favour of `allow_unused_tactic`

## \#check
Defined in: `Lean.Parser.Command.check`


## \#check'
Defined in: `Mathlib.Tactic.«command#check'_»`

The `#check'` command is like `#check`, but only prints explicit arguments in the signature
\(i.e., omitting implicit and typeclass arguments\).

## \#check_assertions
Defined in: `Lean.Parser.Command.checkAssertions`

`#check_assertions` reports whether all `assert_not_exists` and `assert_not_imported`
assertions in the current file and its imports have been satisfied.
Use `#check_assertions!` to only show unsatisfied assertions.

## \#check_failure
Defined in: `Lean.Parser.Command.check_failure`


## \#check_simp
Defined in: `Lean.Parser.checkSimp`

`#check_simp t ~> r` checks `simp` reduces `t` to `r`.

## \#check_simp
Defined in: `Lean.Parser.checkSimpFailure`

`#check_simp t !~>` checks `simp` fails on reducing `t`.

## \#check_tactic
Defined in: `Lean.Parser.checkTactic`

`#check_tactic t ~> r by commands` runs the tactic sequence `commands`
on a goal with `t` and sees if the resulting expression has reduced it
to `r`.

## \#check_tactic_failure
Defined in: `Lean.Parser.checkTacticFailure`

`#check_tactic_failure t by tac` runs the tactic `tac`
on a goal with `t` and verifies it fails.

## \#clear_deprecations
Defined in: `Mathlib.Tactic.«command#clear_deprecations___Really»`

`#clear_deprecations "YYYY₁-MM₁-DD₁" "YYYY₂-MM₂-DD₂" really` computes the declarations that have
the `@[deprecated]` attribute and the `since` field satisfies
`YYYY₁-MM₁-DD₁ ≤ since ≤ YYYY₂-MM₂-DD₂`.
For each one of them, it retrieves the command that generated it and removes it.
It also verbosely logs various steps of the computation.

Running `#clear_deprecations "YYYY₁-MM₁-DD₁" "YYYY₂-MM₂-DD₂"`, without the trailing `really` skips
the removal, but still emits the same verbose output.

This function is intended for automated use by the `remove_deprecations` automation.

## \#clear_do
Defined in: `Batteries.Tactic.DoCommand.«command#clear_do»`

Clears all variables from the current `#do` context.

## \#click_suggestions
Defined in: `Mathlib.Tactic.ClickSuggestions.«command#click_suggestions»`

`#click_suggestions` enables a widget in the infoview that gives tactic suggestions for
the \(most recently\) selected expression in the tactic state.
To select an expression, use `shift`+click in VS Code, and `ctrl`+click or `gK` in Neovim.
Each suggestion starts with a button for pasting the tactic into the editor
at the position of the cursor.

Theorems are searched for the `apply`, `apply at`, `rw` and `grw` tactics.
These suggestions are grouped and sorted by the pattern that the lemmas match with.
Rewrites that don't change the goal and rewrites that create the same goal as another rewrite
are filtered out, as well as suggestions that create new goal\(s\) with metavariables in them.
To see all suggestions, click on the filter button \(▼\) in the top right.

## \#conv
Defined in: `Mathlib.Tactic.Conv.convCmd`

The command `#conv tac => e` will run a conv tactic `tac` on `e`, and display the resulting
expression \(discarding the proof\).
For example, `#conv rw [true_and] => True ∧ False` displays `False`.
There are also shorthand commands for several common conv tactics:

* `#whnf e` is short for `#conv whnf => e`

* `#simp e` is short for `#conv simp => e`

* `#norm_num e` is short for `#conv norm_num => e`

* `#push c => e` is short for `#conv push c => e`

## \#count_heartbeats
Defined in: `Mathlib.CountHeartbeats.«command#count_heartbeatsApproximatelyIn__»`

`#count_heartbeats in cmd` counts the heartbeats used in the enclosed command `cmd`.
Use `#count_heartbeats` to count the heartbeats in *all* the following declarations.

This is most useful for setting sufficient but reasonable limits via `set_option maxHeartbeats`
for long-running declarations.

If you do so, please resist the temptation to set the limit as low as possible.
As the `simp` set and other features of the library evolve,
other contributors will find that their \(likely unrelated\) changes
have pushed the declaration over the limit.
`count_heartbeats in` will automatically suggest a `set_option maxHeartbeats` via "Try this:"
using the least number of the form `2^k * 200000` that suffices.
No suggestion is made under `set_option maxHeartbeats 0`, which means there is no limit.

Note that the internal heartbeat counter accessible via `IO.getNumHeartbeats`
has granularity 1000 times finer than the limits set by `set_option maxHeartbeats`.
As this is intended as a user command, we divide by 1000.

The optional `approximately` keyword rounds down the heartbeats to the nearest thousand.
This helps make the tests more stable to small changes in heartbeats.
To use this functionality, use `#count_heartbeats approximately in cmd`.

`cmd` is elaborated with `Elab.async` disabled: with async elaboration, theorem bodies are
elaborated in a separate task, whose heartbeats would otherwise not be counted.

## \#count_heartbeats
Defined in: `Mathlib.Linter.CountHeartbeats.countHeartbeats`

The "countHeartbeats" linter counts the heartbeats of every declaration.

The effect of the linter is similar to `#count_heartbeats in xxx`, except that it applies
to all declarations.

Note that the linter only counts heartbeats in "top-level" declarations:
it looks inside `set_option ... in`, but not, for instance, inside `mutual` blocks.

There is a convenience notation `#count_heartbeats` that simply sets the linter option to true.

## \#count_heartbeats!
Defined in: `Mathlib.CountHeartbeats.«command#count_heartbeats!_In__»`

`#count_heartbeats! in cmd` runs a command `10` times, reporting the range in heartbeats, and the
standard deviation. The command `#count_heartbeats! n in cmd` runs it `n` times instead.

Example usage:

```
#count_heartbeats! in
def f := 37
```

displays the info message `Min: 7 Max: 8 StdDev: 14%`.

## \#defeq_abuse
Defined in: `Mathlib.Tactic.DefEqAbuse.defeqAbuseCmd`

> **WARNING:** `#defeq_abuse` is an experimental tool intended to assist with breaking
> changes to transparency handling. Its syntax may change at any time, and it may not behave as
> expected. Please report unexpected behavior [on Zulip](https://leanprover.zulipchat.com/#narrow/channel/113488-general/topic/backward.2EisDefEq.2ErespectTransparency/with/575685551).

`#defeq_abuse in cmd` runs `cmd` with `backward.isDefEq.respectTransparency` both `true` and
`false`. If the command succeeds with `false` but fails with `true`, it identifies the specific
synthesis applications and `isDefEq` checks that fail with the stricter setting.

This is useful for diagnosing `instance` declarations or other commands where type class synthesis
failures occur during elaboration rather than within a tactic.

The command is re-executed with the permissive setting so that it actually takes effect.

## \#deprecate
Defined in: `Mathlib.Tactic.DeprecateTo.deprecateTo`

Writing

```
#deprecate to new_name new_name₂ ... new_nameₙ
theorem old_name : True := .intro
```

where `new_name new_name₂ ... new_nameₙ` is a sequence of identifiers produces the
`Try this` suggestion:

```
theorem new_name : True := .intro

@[deprecated (since := "YYYY-MM-DD")] alias old_name := new_name

@[deprecated (since := "YYYY-MM-DD")] alias old_name₂ := new_name₂
...

@[deprecated (since := "YYYY-MM-DD")] alias old_nameₙ := new_nameₙ
```

where `old_name old_name₂ ... old_nameₙ` are the non-blacklisted declarations
\(auto\)generated by the initial command.

The "YYYY-MM-DD" entry is today's date and it is automatically filled in.

`#deprecate to` makes an effort to match `old_name`, the "visible" name, with
`new_name`, the first identifier produced by the user.
The "old", autogenerated declarations `old_name₂ ... old_nameₙ` are retrieved in alphabetical order.
In the case in which the initial declaration produces at most 1 non-blacklisted
declarations besides itself, the alphabetical sorting is irrelevant.

Technically, the command also take an optional `String` argument to fill in the date in `since`.
However, its use is mostly intended for debugging purposes, where having a variable date would
make tests time-dependent.

## \#discr_tree_key
Defined in: `Lean.Parser.discrTreeKeyCmd`

`#discr_tree_key  t` prints the discrimination tree keys for a term `t` (or, if it is a single identifier, the type of that constant).
It uses the default configuration for generating keys.

For example,
```
#discr_tree_key (∀ {a n : Nat}, bar a (OfNat.ofNat n))
-- bar _ (@OfNat.ofNat Nat _ _)

#discr_tree_simp_key Nat.add_assoc
-- @HAdd.hAdd Nat Nat Nat _ (@HAdd.hAdd Nat Nat Nat _ _ _) _
```

`#discr_tree_simp_key` is similar to `#discr_tree_key`, but treats the underlying type
as one of a simp lemma, i.e. transforms it into an equality and produces the key of the
left-hand side.

## \#discr_tree_simp_key
Defined in: `Lean.Parser.discrTreeSimpKeyCmd`

`#discr_tree_key  t` prints the discrimination tree keys for a term `t` (or, if it is a single identifier, the type of that constant).
It uses the default configuration for generating keys.

For example,
```
#discr_tree_key (∀ {a n : Nat}, bar a (OfNat.ofNat n))
-- bar _ (@OfNat.ofNat Nat _ _)

#discr_tree_simp_key Nat.add_assoc
-- @HAdd.hAdd Nat Nat Nat _ (@HAdd.hAdd Nat Nat Nat _ _ _) _
```

`#discr_tree_simp_key` is similar to `#discr_tree_key`, but treats the underlying type
as one of a simp lemma, i.e. transforms it into an equality and produces the key of the
left-hand side.

## \#dlmf_tags
Defined in: `Mathlib.CrossRef.dlmfTags`

The `#dlmf_tags` command retrieves all declarations that have the `dlmf` attribute.

For each found declaration, it prints a line

```
'declaration_name' corresponds to tag 'declaration_tag'.
```

The variant `#dlmf_tags!` also adds the theorem statement \(for theorems\)
or declaration type \(for definitions, structures, instances, etc.\) after each summary line.

## \#do
Defined in: `Batteries.Tactic.DoCommand.doCommand`

`#do code` runs `code` with access to all variables from previous `#do` \(and `#do_meta`\)
invocations. Example:

```
#do let x ← IO.rand 0 100
-- these will both print the same number
#do IO.println x
#do IO.println x
```

This command can be used to run expensive computations once and refer to them later.

For `#do`, the body is run in the `CommandElabM` monad. For an alternative where computations run
in `MetaM`, use `#do_meta`.

## \#do!
Defined in: `Batteries.Tactic.DoCommand.doBangCommand`

An alternative to `#do` that doesn't check for `sorry`s

## \#do_meta
Defined in: `Batteries.Tactic.DoCommand.doMetaCommand`

`#do_meta code` runs `code` with access to all variables from previous `#do` and `#do_meta`
invocations in the `MetaM` monad. Example:

```
#do_meta let x ← IO.rand 0 100
-- these will both print the same number
#do_meta IO.println x
#do_meta IO.println x
```

This command can be used to run expensive computations once and refer to them later.

For an alternative where computations run in `CommandElabM`, use `#do`.

## \#do_meta!
Defined in: `Batteries.Tactic.DoCommand.doMetaBangCommand`

An alternative to `#do_meta` that doesn't check for `sorry`s

## \#dump_async_env_state
Defined in: `Lean.Parser.Command.dumpAsyncEnvState`

Debugging command: Prints the result of `Environment.dumpAsyncEnvState`.

## \#eval
Defined in: `Lean.Parser.Command.eval`

`#eval e` evaluates the expression `e` by compiling it and running the compiled code. It then
prints the resulting value.

* The command attempts to use `ToExpr`, `Repr`, or `ToString` instances to print the result.
* If `e` is a monadic value of type `m ty`, then the command tries to adapt the monad `m`
  to one of the monads that `#eval` supports, which include `IO`, `CoreM`, `MetaM`, `TermElabM`, and `CommandElabM`.
  Users can define `MonadEval` instances to extend the list of supported monads.

The `#eval` command gracefully degrades in capability depending on what is imported.
Importing the `Lean.Elab.Command` module provides full capabilities.

Due to unsoundness, `#eval` refuses to evaluate expressions that depend on `sorry`, even indirectly,
since the presence of `sorry` can lead to runtime instability and crashes.
This check can be overridden with the `#eval! e` command.
The check covers the declarations of the current module and the compiled code of imported
declarations, but not the proofs of imported declarations.

Options:
* If `eval.pp` is true (default: true) then tries to use `ToExpr` instances to make use of the
  usual pretty printer. Otherwise, only tries using `Repr` and `ToString` instances.
* If `eval.type` is true (default: false) then pretty prints the type of the evaluated value.
* If `eval.derive.repr` is true (default: true) then attempts to auto-derive a `Repr` instance
  when there is no other way to print the result.

See also: `#reduce e` for evaluation by term reduction.

## \#eval!
Defined in: `Lean.Parser.Command.evalBang`

`#eval e` evaluates the expression `e` by compiling it and running the compiled code. It then
prints the resulting value.

* The command attempts to use `ToExpr`, `Repr`, or `ToString` instances to print the result.
* If `e` is a monadic value of type `m ty`, then the command tries to adapt the monad `m`
  to one of the monads that `#eval` supports, which include `IO`, `CoreM`, `MetaM`, `TermElabM`, and `CommandElabM`.
  Users can define `MonadEval` instances to extend the list of supported monads.

The `#eval` command gracefully degrades in capability depending on what is imported.
Importing the `Lean.Elab.Command` module provides full capabilities.

Due to unsoundness, `#eval` refuses to evaluate expressions that depend on `sorry`, even indirectly,
since the presence of `sorry` can lead to runtime instability and crashes.
This check can be overridden with the `#eval! e` command.
The check covers the declarations of the current module and the compiled code of imported
declarations, but not the proofs of imported declarations.

Options:
* If `eval.pp` is true (default: true) then tries to use `ToExpr` instances to make use of the
  usual pretty printer. Otherwise, only tries using `Repr` and `ToString` instances.
* If `eval.type` is true (default: false) then pretty prints the type of the evaluated value.
* If `eval.derive.repr` is true (default: true) then attempts to auto-derive a `Repr` instance
  when there is no other way to print the result.

See also: `#reduce e` for evaluation by term reduction.

## \#exit
Defined in: `Lean.Parser.Command.exit`


## \#explode
Defined in: `Mathlib.Explode.«command#explode_»`

`#explode expr` displays a proof term in a line-by-line format somewhat akin to a Fitch-style
proof or the Metamath proof style.

For example, exploding the following theorem:

```
#explode iff_of_true
```

produces:

```
iff_of_true : ∀ {a b : Prop}, a → b → (a ↔ b)

0│         │ a         ├ Prop
1│         │ b         ├ Prop
2│         │ ha        ├ a
3│         │ hb        ├ b
4│         │ x✝        │ ┌ a
5│4,3      │ ∀I        │ a → b
6│         │ x✝        │ ┌ b
7│6,2      │ ∀I        │ b → a
8│5,7      │ Iff.intro │ a ↔ b
9│0,1,2,3,8│ ∀I        │ ∀ {a b : Prop}, a → b → (a ↔ b)
```

# Overview

The `#explode` command takes the body of the theorem and decomposes it into its parts,
displaying each expression constructor one at a time. The constructor is indicated
in some way in column 3, and its dependencies are recorded in column 2.

These are the main constructor types:

* Lambda expressions \(`Expr.lam`\). The expression `fun (h : p) => s` is displayed as

  ```
   0│    │ h   │ ┌ p
   1│**  │ **  │ │ q
   2│1,2 │ ∀I  │ ∀ (h : p), q
  ```

  with `**` a wildcard, and there can be intervening steps between 0 and 1.
  Nested lambda expressions can be merged, and `∀I` can depend on a whole list of arguments.

* Applications \(`Expr.app`\). The expression `f a b c` is displayed as

  ```
  0│**      │ f  │ A → B → C → D
  1│**      │ a  │ A
  2│**      │ b  │ B
  3│**      │ c  │ C
  1│0,1,2,3 │ ∀E │ D
  ```

  There can be intervening steps between each of these.
  As a special case, if `f` is a constant it can be omitted and the display instead looks like

  ```
  0│**    │ a │ A
  1│**    │ b │ B
  2│**    │ c │ C
  3│1,2,3 │ f │ D
  ```

* Let expressions \(`Expr.letE`\) do not display in any special way, but they do
  ensure that in `let x := v; b` that `v` is processed first and then `b`, rather
  than first doing zeta reduction. This keeps lambda merging and application merging
  from making proofs with `let` confusing to interpret.

* Everything else \(constants, fvars, etc.\) display `x : X` as

  ```
  0│  │ x │ X
  ```

# In more detail

The output of `#explode` is a Fitch-style proof in a four-column diagram modeled after Metamath
proof displays like [this](http://us.metamath.org/mpeuni/ru.html). The headers of the columns are
"Step", "Hyp", "Ref", "Type" \(or "Expression" in the case of Metamath\):

* **Step**: An increasing sequence of numbers for each row in the proof, used in the Hyp fields.

* **Hyp**: The direct children of the current step. These are step numbers for the subexpressions
  for this step's expression. For theorem applications, it's the theorem arguments, and for
  foralls it is all the bound variables and the conclusion.

* **Ref**: The name of the theorem being applied. This is well-defined in Metamath, but in Lean
  there are some special steps that may have long names because the structure of proof terms doesn't
  exactly match this mold.

  * If the theorem is `foo (x y : Z) : A x -> B y -> C x y`:

    * the Ref field will contain `foo`,

    * `x` and `y` will be suppressed, because term construction is not interesting, and

    * the Hyp field will reference steps proving `A x` and `B y`. This corresponds to a proof term
      like `@foo x y pA pB` where `pA` and `pB` are subproofs.

    * In the Hyp column, suppressed terms are omitted, including terms that ought to be
      suppressed but are not \(in particular lambda arguments\).
      TODO: implement a configuration option to enable representing suppressed terms using
      an `_` rather than a step number.

  * If the head of the proof term is a local constant or lambda, then in this case the Ref will
    say `∀E` for forall-elimination. This happens when you have for example `h : A -> B` and
    `ha : A` and prove `b` by `h ha`; we reinterpret this as if it said `∀E h ha` where `∀E` is
    \(n-ary\) modus ponens.

  * If the proof term is a lambda, we will also use `∀I` for forall-introduction, referencing the
    body of the lambda. The indentation level will increase, and a bracket will surround the proof
    of the body of the lambda, starting at a proof step labeled with the name of the lambda variable
    and its type, and ending with the `∀I` step. Metamath doesn't have steps like this, but the
    style is based on Fitch proofs in first-order logic.

* **Type**: This contains the type of the proof term, the theorem being proven at the current step.

Also, it is common for a Lean theorem to begin with a sequence of lambdas introducing local
constants of the theorem. In order to minimize the indentation level, the `∀I` steps at the end of
the proof will be introduced in a group and the indentation will stay fixed. \(The indentation
brackets are only needed in order to delimit the scope of assumptions, and these assumptions
have global scope anyway so detailed tracking is not necessary.\)

## \#find
Defined in: `Mathlib.Tactic.Find.«command#find_»`

`#find t` finds definitions and theorems whose result type matches the term `t`, and prints them as
info lines. Use holes in `t` to indicate arbitrary subexpressions, for example `#find _ ∧ _` will
match any conjunction.

`#find` is also available as a tactic, and there is also the `find` tactic which looks for lemmas
which are `apply`able against the current goal.

Examples:

```
#find _ + _ = _ + _
#find ?n + _ = _ + ?n
#find (_ : Nat) + _ = _ + _
#find Nat → Nat
```

## \#find_home
Defined in: `ImportGraph.Shake.findHomeStx`

⚠️ `#find_home` is currently experimental. Please report any wish-list features, possible ergonomic
improvements, or errors on GitHub or Zulip.

---

`#find_home for <cmd>` finds the highest modules in the import hierarchy in which `<cmd>` (and the
declarations produced during it) can live. This accounts for the syntax, constants, and executable
code produced during `<cmd>`, and respects the module system.

This includes any declarations which are dependencies of `<cmd>` from the current file, which
should be moved along with it. (Currently, `#find_home` does not account for the syntax of those
dependencies, nor does it suggest moving such dependencies individually.)

Note that `#find_home` may take a long time on its first run. It caches data about the module
hierarchy both in the `.lake` folder and interactively to make subsequent runs faster.

### Known limitations

- `#find_home` does not yet handle `meta` definitions.
- `#find_home` does not yet account for the syntax of dependent definitions.
- `#find_home` may not function correctly outside of the module system.
- For smaller miscellaneous limitations, see the module docstring.

## \#find_home
Defined in: `oldFindHomeStx`

`#find_home <ident>` is in the process of being deprecated. Instead, use
```
#find_home for
<command>
```
where `<command>` declares `<ident>`. This ensures that the imports necessary for the syntax and
tactics used in the declaration are present too.

The following describes the functionality outside of the module system, which may not work:

Find locations as high as possible in the import hierarchy
where the named declaration could live.
Using `#find_home!` will forcefully remove the current file.
Note that this works best if used in a file with `import Mathlib`.

The current file could still be the only suggestion, even using `#find_home! lemma`.
The reason is that `#find_home!` scans the import graph below the current file,
selects all the files containing declarations appearing in `lemma`, excluding
the current file itself and looks for all least upper bounds of such files.

For a simple example, if `lemma` is in a file importing only `A.lean` and `B.lean` and
uses one lemma from each, then `#find_home! lemma` returns the current file.

## \#find_syntax
Defined in: `Mathlib.FindSyntax.«command#find_syntax_Approx»`

The `#find_syntax` command takes as input a string `str` and retrieves from the environment
all the candidates for `syntax` terms that contain the string `str`.

It also makes a very crude effort at regenerating what the syntax looks like:
this is supposed to be just indicative of what the syntax may look like, but there is no
guarantee or expectation of correctness.

The optional trailing `approx`, as in `#find_syntax "∘" approx`, is only intended to make tests
more stable: rather than outputting the exact count of the overall number of existing syntax
declarations, it returns its round-down to the previous multiple of 100.

## \#grind_lint
Defined in: `Lean.Grind.grindLintSkip`

`#grind_lint skip thm₁ …` marks the given theorem(s) to be skipped entirely by `#grind_lint check`.
Skipped theorems are neither analyzed nor reported, but may still be used for
instantiation when analyzing other theorems.

`#grind_lint skip suffix name₁ …` marks all theorems with the given suffix(es) to be skipped.
For example, `#grind_lint skip suffix foo` will skip `bar.foo`, `qux.foo`, etc.

Examples:
```lean
#grind_lint skip Array.range_succ
#grind_lint skip suffix append
```

## \#grind_lint
Defined in: `Lean.Grind.grindLintMute`

`#grind_lint mute thm₁ …` marks the given theorem(s) as *muted* during linting.

Muted theorems remain in the environment but are not instantiated when running
`#grind_lint check` or `#grind_lint inspect`.
This is useful for suppressing noisy or recursive lemmas that cause excessive
E-matching without removing their annotations.

Example:
```lean
#grind_lint mute Array.zip_map Int.zero_shiftRight
```

## \#grind_lint
Defined in: `Lean.Grind.grindLintInspect`

`#grind_lint inspect thm₁ …` analyzes the specified theorem(s) individually.

It always prints detailed statistics regardless of thresholds and is useful
for investigating specific `grind` lemmas that may generate excessive
instantiations.
Examples:
```lean
#grind_lint inspect Array.zip_map
```
You can use `set_option trace.grind.ematch.instance true` to instruct `grind` to display the
actual instances it produces.

## \#grind_lint
Defined in: `Lean.Grind.grindLintCheck`

`#grind_lint check` analyzes all theorems annotated for theorem instantiation using E-matching.

It creates artificial goals and reports the number of instances each theorem produces.
The command helps detect long or unbounded theorem instantiation chains.

Usage examples:
```lean
#grind_lint check
#grind_lint check (min:=10) (detailed:=50)
#grind_lint check in Foo Bar -- restrict analysis to these namespaces
#grind_lint check in module Foo -- restrict analysis to theorems defined in module `Foo` or any of its submodules
```

Options can include any valid `grind` configuration option, and `min` and `detailed`.
- `min`:      minimum number of instantiations to print a summary (default: 10)
- `detailed`: minimum number of instantiations to print detailed breakdown (default: 50)
If the option `trace.grind.*` is enabled, additional details are printed.

By default, `#grind_lint` uses the following `grind` configuration:
```lean
  branches     := 0
  lookahead    := false
  mbtc         := false
  ematch       := 20
  instances    := 100
  gen          := 10
```
Consider using `#grind_lint inspect <thm>` to focus on specific theorems.

## \#guard
Defined in: `Lean.Parser.Command.guardCmd`

Command to check that an expression evaluates to `true`.

`#guard e` elaborates `e` ensuring its type is `Bool` then evaluates `e` and checks that
the result is `true`. The term is elaborated *without* variables declared using `variable`, since
these cannot be evaluated.

Since this makes use of coercions, so long as a proposition `p` is decidable, one can write
`#guard p` rather than `#guard decide p`. A consequence to this is that if there is decidable
equality one can write `#guard a = b`. Note that this is not exactly the same as checking
if `a` and `b` evaluate to the same thing since it uses the `DecidableEq` instance to do
the evaluation.

Note: this uses the untrusted evaluator, so `#guard` passing is *not* a proof that the
expression equals `true`.

## \#guard_expr
Defined in: `Lean.Parser.Command.guardExprCmd`

Command to check equality of two expressions.
* `#guard_expr e = e'` checks that `e` and `e'` are defeq at reducible transparency.
* `#guard_expr e =~ e'` checks that `e` and `e'` are defeq at default transparency.
* `#guard_expr e =ₛ e'` checks that `e` and `e'` are syntactically equal.
* `#guard_expr e =ₐ e'` checks that `e` and `e'` are alpha-equivalent.

This is a command version of the `guard_expr` tactic.

## \#guard_msgs
Defined in: `Lean.guardMsgsCmd`

`/-- ... -/ #guard_msgs in cmd` captures the messages generated by the command `cmd`
and checks that they match the contents of the docstring.

Basic example:
```lean
/--
error: Unknown identifier `x`
-/
#guard_msgs in
example : α := x
```
This checks that there is such an error and then consumes the message.

By default, the command captures all messages, but the filter condition can be adjusted.
For example, we can select only warnings:
```lean
/--
warning: declaration uses 'sorry'
-/
#guard_msgs(warning) in
example : α := sorry
```
or only errors
```lean
#guard_msgs(error) in
example : α := sorry
```
In the previous example, since warnings are not captured there is a warning on `sorry`.
We can drop the warning completely with
```lean
#guard_msgs(error, drop warning) in
example : α := sorry
```

In general, `#guard_msgs` accepts a comma-separated list of configuration clauses in parentheses:
```lean
#guard_msgs (configElt,*) in cmd
```
By default, the configuration list is
`(check all, whitespace := normalized, ordering := exact, positions := false)`.

Message filters select messages by severity:
- `info`, `warning`, `error`: (non-trace) messages with the given severity level.
- `trace`: trace messages
- `all`: all messages.

The filters can be prefixed with the action to take:
- `check` (the default): capture and check the message
- `drop`: drop the message
- `pass`: let the message pass through

If no filter is specified, `check all` is assumed.  Otherwise, these filters are processed in
left-to-right order, with an implicit `pass all` at the end.

Whitespace handling (after trimming leading and trailing whitespace):
- `whitespace := exact` requires an exact whitespace match.
- `whitespace := normalized` converts all newline characters to a space before matching
  (the default). This allows breaking long lines.
- `whitespace := lax` collapses whitespace to a single space before matching.

Message ordering:
- `ordering := exact` uses the exact ordering of the messages (the default).
- `ordering := sorted` sorts the messages in lexicographic order.
  This helps with testing commands that are non-deterministic in their ordering.

Position reporting:
- `positions := true` reports the ranges of all messages relative to the line on which
  `#guard_msgs` appears.
- `positions := false` does not report position info.

Substring matching:
- `substring := true` checks that the docstring appears as a substring of the output
  (after whitespace normalization). This is useful when you only care about part of the message.
- `substring := false` (the default) requires exact matching (modulo whitespace normalization).

Stabilizing output:
When messages contain autogenerated names (e.g., metavariables like `?m.47`), the output may
differ between runs or Lean versions. Use `set_option pp.mvars.anonymous false` to replace
anonymous metavariables with `?_` while preserving user-named metavariables like `?a`.
Alternatively, `set_option pp.mvars false` replaces all metavariables with `?_`.
Similarly, `set_option pp.fvars.anonymous false` replaces loose free variable names like
`_fvar.22` with `_fvar._`.

For example, `#guard_msgs (error, drop all) in cmd` means to check errors and drop
everything else.

The command elaborator has special support for `#guard_msgs` for linting.
The `#guard_msgs` itself wants to capture linter warnings,
so it elaborates the command it is attached to as if it were a top-level command.
However, the command elaborator runs linters for *all* top-level commands,
which would include `#guard_msgs` itself, and would cause duplicate and/or uncaptured linter warnings.
The top-level command elaborator only runs the linters if `#guard_msgs` is not present.

## \#guard_panic
Defined in: `Lean.guardPanicCmd`

`#guard_panic in cmd` runs `cmd` and succeeds if the command produces a panic message.
This is useful for testing that a command panics without matching the exact (volatile) panic text.

## \#help
Defined in: `Batteries.Tactic.«command#help_Term+____»`

The command `#help term` shows all term syntaxes that have been defined in the current environment.
See `#help cat` for more information.

## \#help
Defined in: `Batteries.Tactic.«command#help_Cat+______»`

The command `#help cat C` shows all syntaxes that have been defined in syntax category `C` in the
current environment.
Each syntax has a format like:

```
## first
Defined in: `Parser.tactic.first`

  `first | tac | ...` runs each `tac` until one succeeds, or else fails.
```lean

The quoted string is the leading token of the syntax, if applicable. It is followed by the full
name of the syntax \(which you can also click to go to the definition\), and the documentation.

* The form `#help cat C id` will show only attributes that begin with `id`.

* The form `#help cat+ C` will also show information about any `macro`s and `elab`s
  associated to the listed syntaxes.

## \#help
Defined in: `Batteries.Tactic.«command#help_Command+____»`

The command `#help command` shows all commands that have been defined in the current environment.
See `#help cat` for more information.

## \#help
Defined in: `Batteries.Tactic.«command#help_AttrAttribute___»`

The command `#help attribute` \(or the short form `#help attr`\) shows all attributes that have been
defined in the current environment.
Each attribute has a format like:

```
[inline]: mark definition to always be inlined
```

This says that `inline` is an attribute that can be placed on definitions like
`@[inline] def foo := 1`. \(Individual attributes may have restrictions on where they can be
applied; see the attribute's documentation for details.\) Both the attribute's `descr` field as well
as the docstring will be displayed here.

The form `#help attr id` will show only attributes that begin with `id`.

## \#help
Defined in: `Batteries.Tactic.«command#help_Note___»`

`#help note "foo"` searches for all library notes whose
label starts with "foo", then displays those library notes sorted alphabetically by label,
grouped by label.
The command only displays the library notes that are declared in
imported files or in the same file above the line containing the command.

## \#help
Defined in: `Batteries.Tactic.«command#help_Cats___»`

The command `#help cats` shows all syntax categories that have been defined in the
current environment.
Each syntax has a format like:

```
category command [Lean.Parser.initFn✝]
```

The name of the syntax category in this case is `command`, and `Lean.Parser.initFn✝` is the
name of the declaration that introduced it. \(It is often an anonymous declaration like this,
but you can click to go to the definition.\) It also shows the doc string if available.

The form `#help cats id` will show only syntax categories that begin with `id`.

## \#help
Defined in: `Batteries.Tactic.«command#help_Tactic+____»`

The command `#help tactic` shows all tactics that have been defined in the current environment.
See `#help cat` for more information.

## \#help
Defined in: `Batteries.Tactic.«command#help_Conv+____»`

The command `#help conv` shows all tactics that have been defined in the current environment.
See `#help cat` for more information.

## \#help
Defined in: `Batteries.Tactic.«command#help_Option___»`

The command `#help option` shows all options that have been defined in the current environment.
Each option has a format like:

```
option pp.all : Bool := false
  (pretty printer) display coercions, implicit parameters, proof terms, fully qualified names,
  universe, and disable beta reduction and notations during pretty printing
```

This says that `pp.all` is an option which can be set to a `Bool` value, and the default value is
`false`. If an option has been modified from the default using e.g. `set_option pp.all true`,
it will appear as a `(currently: true)` note next to the option.

The form `#help option id` will show only options that begin with `id`.

## \#html
Defined in: `Lean.Elab.Html.htmlCmd`

`#html e` evaluates the HTML value `e` and renders it in the infoview.
`e` must have a type supported by some `#html` elaborator:
core Lean supports `Lean.Html`, whereas other packages may support custom HTML types.

This command behaves similarly to `#eval`;
`e` may also be a computation in any monad supported by `#eval`, e.g. `IO Html`.

## \#import_bumps
Defined in: `Mathlib.Linter.MinImports.«command#import_bumps»`

The `minImports` linter incrementally computes the minimal imports needed for each file to build.
Whenever it detects that a new command requires an increase in the \(transitive\) imports that it
computed so far, it emits a warning mentioning the bigger minimal imports.

Unlike the related `#min_imports` command, the linter takes into account notation and tactic
information.
It also works incrementally, providing information that is better suited, for instance, to split
files.

Another important difference is that the `minImports` *linter* starts counting imports from
where the option is set to `true` *downwards*, whereas the `#min_imports` *command* looks at the
imports needed from the command *upwards*.

## \#import_diff
Defined in: `ImportGraph.importDiff`

`#import_diff` compares two import states with respect to the import hierarchy, and reports
statistics on the difference. (The compared imports do not need to be present in the current file.)

There are two ways to use `import_diff`:

**Relative** to the current file's imports, using `+` and `-`:

```
#import_diff
  +public import Foo
  -meta import Bar.Baz
  +import Bar
```

This will take the current file's imports as the initial import state, and diff against the final import state constructed by adding in the `+` imports and removing the `-` imports.

**Absolute**, using `to` and optionally `from`. The `from` imports are the initial import state, and the `to` imports the final one. If `from` is omitted, the current file's imports are used as the initial import state.

```
#import_diff
  from
    public import Foo
    meta import Bar
    import Baz
  to
    public import Foo
    meta import Bar.Baz
    import Bar
    import Baz
```

Note: in both cases, imports may be separated by `;` instead of newlines, if desired.

The output is a table of the form

```null
                 Δ   +   -   ∩
modules imported •   •   •   •

public           •   •   •   •
private          •   •   •   •
public meta      •   •   •   •
private meta     •   •   •   •

previous modules •   •   •   •
ir loaded        •   •   •   •

                 Δ   new old
build depth      •   •   •
```

(Changes due to `import all` are shown only if nonzero.)

**Columns:**
- `Δ`: the net changes (collapsing `+` and `-`)
- `+`: the size of the final state not present in the initial state
- `-`: the size of the initial state not present in the final state
- `∩`: the size of the overlap between the initial and final states

**Rows:**
- `modules imported`: The comparison of `modules imported` is module-system aware, and only
  includes modules that actually make it to the environment (i.e. whose `*.olean`s are actually
  loaded).
- `public`/`private`/...: The count of changes to phase and visibility. Note that this might exceed
  modules imported, as the availability of a module might change between the initial and final
  state while it is imported in both. E.g., a module may have been upgraded from a private import to
  a public import, or a module might now be imported as both meta and non-meta, while its imported
  status remained unchanged.
- `previous modules` compares the total number of prior modules in the build graph, ignoring module
  system annotations.
- `ir loaded`: compares the number of modules whose IR is loaded. `meta` imports cause more IR to
  be loaded, as the IR for every module above them is loaded, ignoring module system annotations.
  (Note: this is only accurate for `lake build`, as the server loads much more IR.)
- `build depth`: compares the old and new depth of the build graph (counting the current module),
  ignoring module system annotations.

### Notes

- Lean prepends `public import Init` and `public meta import Init` to each file behind the scenes
  (assuming you have not written `prelude`, which suppresses this behavior). However, the shared
  column (`∩`) deliberately ignores all contributions from these `Init` imports to provide a more
  useful sense of what two import states have in common. (`build depth` is the only statistic which
  *does* include contributions from `Init`.)

## \#import_diff
Defined in: `ImportGraph.oldImportDiff`

`#import_diff foo bar ...` computes the new transitive imports that are added to a given file when
modules `foo, bar, ...` are added to the set of imports of the file. More precisely, it computes the
import diff between when `foo, bar, ...` are added to the imports and when `foo, bar, ...` are removed
from the imports.

Note: the command also works when some of the modules passed as arguments are already present in the file's
imports.

## \#import_path
Defined in: `Lean.Parser.Command.importPath`

`#import_path Foo` prints the transitive import chain that brings the declaration `Foo`
into the current file's scope.

## \#info_trees
Defined in: `Lean.infoTreesCmd`

Format and print the info trees for a given command.
This is mostly useful for debugging info trees.

## \#instances
Defined in: `Batteries.Tactic.Instances.instancesCmd`

`#instances term` prints all the instances for the given class.
For example, `#instances Add _` gives all `Add` instances, and `#instances Add Nat` gives the
`Nat` instance. The `term` can be any type that can appear in `[...]` binders.

Trailing underscores can be omitted, and `#instances Add` and `#instances Add _` are equivalent;
the command adds metavariables until the argument is no longer a function.

The `#instances` command is closely related to `#synth`, but `#synth` does the full
instance synthesis algorithm and `#instances` does the first step of finding potential instances.

## \#instances
Defined in: `Batteries.Tactic.Instances.«command#instances__:_»`

`#instances term` prints all the instances for the given class.
For example, `#instances Add _` gives all `Add` instances, and `#instances Add Nat` gives the
`Nat` instance. The `term` can be any type that can appear in `[...]` binders.

Trailing underscores can be omitted, and `#instances Add` and `#instances Add _` are equivalent;
the command adds metavariables until the argument is no longer a function.

The `#instances` command is closely related to `#synth`, but `#synth` does the full
instance synthesis algorithm and `#instances` does the first step of finding potential instances.

## \#kerodon_tags
Defined in: `Mathlib.CrossRef.kerodonTags`

The `#kerodon_tags` command retrieves all declarations that have the `kerodon` attribute.

For each found declaration, it prints a line

```
'declaration_name' corresponds to tag 'declaration_tag'.
```

The variant `#kerodon_tags!` also adds the theorem statement \(for theorems\)
or declaration type \(for definitions, structures, instances, etc.\) after each summary line.

## \#leansearch
Defined in: `LeanSearchClient.leansearch_search_cmd`

Search [LeanSearch](https://leansearch.net/) from within Lean.
Queries should be a string that ends with a `.` or `?`. This works as a command, as a term
and as a tactic as in the following examples. In tactic mode, only valid tactics are displayed.

```lean
#leansearch "If a natural number n is less than m, then the successor of n is less than the successor of m."

example := #leansearch "If a natural number n is less than m, then the successor of n is less than the successor of m."

example : 3 ≤ 5 := by
  #leansearch "If a natural number n is less than m, then the successor of n is less than the successor of m."
  sorry
```

You can modify the LeanSearch URL by setting the `LEANSEARCHCLIENT_LEANSEARCH_API_URL` environment variable.

## \#lint
Defined in: `Batteries.Linter.«command#lint+-*Only___»`

The command `#lint` runs the linters on the current file \(by default\).

`#lint only someLinter` can be used to run only a single linter.

## \#list_linters
Defined in: `Batteries.Linter.«command#list_linters»`

The command `#list_linters` prints a list of all available linters.

## \#lmfdb_tags
Defined in: `Mathlib.CrossRef.lmfdbTags`

The `#lmfdb_tags` command retrieves all declarations that have the `lmfdb` attribute.

For each found declaration, it prints a line

```
'declaration_name' corresponds to tag 'declaration_tag'.
```

The variant `#lmfdb_tags!` also adds the theorem statement \(for theorems\)
or declaration type \(for definitions, structures, instances, etc.\) after each summary line.

## \#long_instances
Defined in: `«command#long_instances_»`

Lists all instances with a long name beginning with `inst`,
gathered according to the module they are defined in.
This is useful for finding automatically named instances with absurd names.

Use as `#long_names` or `#long_names 100` to specify the length.

## \#long_names
Defined in: `«command#long_names_»`

Lists all declarations with a long name, gathered according to the module they are defined in.
Use as `#long_names` or `#long_names 100` to specify the length.

## \#loogle
Defined in: `LeanSearchClient.loogle_cmd`

Search [Loogle](https://loogle.lean-lang.org/json) from within Lean. This can be used as a command, term or tactic as in the following examples. In the case of a tactic, only valid tactics are displayed.


```lean
#loogle List ?a → ?a

example := #loogle List ?a → ?a

example : 3 ≤ 5 := by
  #loogle Nat.succ_le_succ
  sorry

```

## Loogle Usage

Loogle finds definitions and lemmas in various ways:

By constant:
🔍 Real.sin
finds all lemmas whose statement somehow mentions the sine function.

By lemma name substring:
🔍 \"differ\"
finds all lemmas that have \"differ\" somewhere in their lemma name.

By subexpression:
🔍 _ * (_ ^ _)
finds all lemmas whose statements somewhere include a product where the second argument is raised to some power.

The pattern can also be non-linear, as in
🔍 Real.sqrt ?a * Real.sqrt ?a

If the pattern has parameters, they are matched in any order. Both of these will find List.map:
🔍 (?a -> ?b) -> List ?a -> List ?b
🔍 List ?a -> (?a -> ?b) -> List ?b

By main conclusion:
🔍 |- tsum _ = _ * tsum _
finds all lemmas where the conclusion (the subexpression to the right of all → and ∀) has the given shape.

As before, if the pattern has parameters, they are matched against the hypotheses of the lemma in any order; for example,
🔍 |- _ < _ → tsum _ < tsum _
will find tsum_lt_tsum even though the hypothesis f i < g i is not the last.

If you pass more than one such search filter, separated by commas Loogle will return lemmas which match all of them. The search
🔍 Real.sin, \"two\", tsum, _ * _, _ ^ _, |- _ < _ → _
would find all lemmas which mention the constants Real.sin and tsum, have \"two\" as a substring of the lemma name, include a product and a power somewhere in the type, and have a hypothesis of the form _ < _ (if there were any such lemmas). Metavariables (?a) are assigned independently in each filter.

You can modify the Loogle server URL by setting the `LEANSEARCHCLIENT_LOOGLE_API_URL` environment variable.

## \#loogle
Defined in: `LeanSearchClient.just_loogle_cmd`

Search [Loogle](https://loogle.lean-lang.org/json) from within Lean. This can be used as a command, term or tactic as in the following examples. In the case of a tactic, only valid tactics are displayed.


```lean
#loogle List ?a → ?a

example := #loogle List ?a → ?a

example : 3 ≤ 5 := by
  #loogle Nat.succ_le_succ
  sorry

```

## Loogle Usage

Loogle finds definitions and lemmas in various ways:

By constant:
🔍 Real.sin
finds all lemmas whose statement somehow mentions the sine function.

By lemma name substring:
🔍 \"differ\"
finds all lemmas that have \"differ\" somewhere in their lemma name.

By subexpression:
🔍 _ * (_ ^ _)
finds all lemmas whose statements somewhere include a product where the second argument is raised to some power.

The pattern can also be non-linear, as in
🔍 Real.sqrt ?a * Real.sqrt ?a

If the pattern has parameters, they are matched in any order. Both of these will find List.map:
🔍 (?a -> ?b) -> List ?a -> List ?b
🔍 List ?a -> (?a -> ?b) -> List ?b

By main conclusion:
🔍 |- tsum _ = _ * tsum _
finds all lemmas where the conclusion (the subexpression to the right of all → and ∀) has the given shape.

As before, if the pattern has parameters, they are matched against the hypotheses of the lemma in any order; for example,
🔍 |- _ < _ → tsum _ < tsum _
will find tsum_lt_tsum even though the hypothesis f i < g i is not the last.

If you pass more than one such search filter, separated by commas Loogle will return lemmas which match all of them. The search
🔍 Real.sin, \"two\", tsum, _ * _, _ ^ _, |- _ < _ → _
would find all lemmas which mention the constants Real.sin and tsum, have \"two\" as a substring of the lemma name, include a product and a power somewhere in the type, and have a hypothesis of the form _ < _ (if there were any such lemmas). Metavariables (?a) are assigned independently in each filter.

You can modify the Loogle server URL by setting the `LEANSEARCHCLIENT_LOOGLE_API_URL` environment variable.

## \#min_imports
Defined in: `ImportGraph.Shake.minImportsStx`

Minimize the imports of the entire current module in the module system.

This command may be written anywhere in the file, and will still take into account the whole file.
As such, the command will remain silent until the file finishes elaborating.

Currently, it accounts for constants, syntax, shake records, and runtime IR (except for
attributes like `@[inline]`), but not yet meta IR from new `meta def`s.

To eliminate redundancies among the current file's imports without taking into account whether they
are actually used or not, see `#norm_imports`.

This command currently only suggests module-system import blocks. It may still help with modulizing
non-module files if all necessary imports are already modules, or by indicating which necessary
imports are non-modules.

## \#min_imports
Defined in: `Mathlib.Command.MinImports.minImpsStx`

`#min_imports in cmd` scans the syntax `cmd` and the declaration obtained by elaborating `cmd`
to find a collection of minimal imports that should be sufficient for `cmd` to work.

## \#min_imports
Defined in: `Mathlib.Command.MinImports.«command#min_importsIn_»`

`#min_imports in cmd` scans the syntax `cmd` and the declaration obtained by elaborating `cmd`
to find a collection of minimal imports that should be sufficient for `cmd` to work.

## \#norm_imports
Defined in: `ImportGraph.NormImports.«command#norm_imports»`

Normalizes the imports of the current file. This removes rendundant imports and formats the
resulting import block in a standard fashion, ensuring that the same modules are available at the
same visibilities and phases.

`#norm_imports` does **not** take into account whether these imports are used in the current
module. For that functionality, use `#min_imports`.

`#norm_imports` will keep any direct imports of `ImportGraph.Tools.NormImports`,
`ImportGraph.Tools`, or `ImportGraph` in place, while ignoring them for the calculation
of the redundant imports.

## \#norm_num
Defined in: `Mathlib.Tactic.normNumCmd`

`#norm_num e`, where `e` is an expression, will print the `norm_num` form of `e`.
Unlike `norm_num`, this command does not fail when no simplifications are made.
`#norm_num` understands local variables, so you can use them to introduce parameters.

\(In the variants below, the `:` is optional but helpful for the parser.\)

* `#norm_num [h1, ...] : e` adds the arguments `h1, ...` to the `simp` set in addition to the
  default `simp` set. All options for `simp` arguments are supported, in particular `←`, `↑`
  and `↓`.

* `#norm_num only : e` and `#norm_num only [h1, ...] : e` do not use the default `simp` set for
  simplification.

* `#norm_num (config := cfg) : e` uses `cfg` as configuration for `simp` calls \(see the `simp`
  tactic for further details\).

## \#oeis_tags
Defined in: `Mathlib.CrossRef.oeisTags`

The `#oeis_tags` command retrieves all declarations that have the `oeis` attribute.

For each found declaration, it prints a line

```
'declaration_name' corresponds to tag 'declaration_tag'.
```

The variant `#oeis_tags!` also adds the theorem statement \(for theorems\)
or declaration type \(for definitions, structures, instances, etc.\) after each summary line.

## \#parse
Defined in: `Mathlib.GuardExceptions.parseCmd`

`#parse parserFnId => str` allows to capture parsing exceptions.
`parserFnId` is the identifier of a `ParserFn` and `str` is the string that
`parserFnId` should parse.

If the parse is successful, then the output is logged;
if the parse is successful, then the output is captured in an exception.

In either case, `#guard_msgs` can then be used to capture the resulting parsing errors.

For instance, `#parse` can be used as follows

```
/-- error: <input>:1:3: Stacks tags must be exactly 4 characters -/
#guard_msgs in #parse Mathlib.Stacks.stacksTagFn => "A05"
```

## \#pibase_tags
Defined in: `Mathlib.CrossRef.pibaseTags`

The `#pibase_tags topic` command retrieves all declarations that have the `pibase` attribute
with the given topic.

For each found declaration, it prints a line

```
'declaration_name' corresponds to tag 'declaration_tag'.
```

The variant `#pibase_tags! topic` also adds the theorem statement \(for theorems\)
or declaration type \(for definitions, structures, instances, etc.\) after each summary line.

## \#print
Defined in: `Batteries.Tactic.printPrefix`

The command `#print prefix foo` will print all definitions that start with
the namespace `foo`.

For example, the command below will print out definitions in the `List` namespace:

```
#print prefix List
```

`#print prefix` can be controlled by flags in `PrintPrefixConfig`.  These provide
options for filtering names and formatting.   For example,
`#print prefix` by default excludes internal names, but this can be controlled
via config:

```
#print prefix +internals List
```

By default, `#print prefix` prints the type after each name.  This can be controlled
by setting `showTypes` to `false`:

```
#print prefix -showTypes List
```

The complete set of flags can be seen in the documentation
for `Batteries.Tactic.PrintPrefixConfig`.

## \#print
Defined in: `Lean.Parser.Command.printSig`


## \#print
Defined in: `Lean.Parser.Command.printAxioms`

Prints the axioms used by a declaration, directly or indirectly.
Please consult [the reference manual](https://lean-lang.org/doc/reference/4.38.0-rc2/find/?domain=Verso.Genre.Manual.section&name=validating-proofs) to understand the significance of the output.

## \#print
Defined in: `Lean.Parser.Command.printTacTags`

Displays all available tactic tags, with documentation.

## \#print
Defined in: `Batteries.Tactic.«command#printOpaques_»`

The command `#print opaques X` prints all opaque definitions that `X` depends on.

Opaque definitions include partial definitions and axioms. Only dependencies that occur in a
computationally relevant context are listed, occurrences within proof terms are omitted. This is
useful to determine whether and how a definition is possibly platform dependent, possibly partial,
or possibly noncomputable.

The command `#print opaques Std.HashMap.insert` shows that `Std.HashMap.insert` depends on the
opaque definitions: `System.Platform.getNumBits` and `UInt64.toUSize`. Thus `Std.HashMap.insert`
may have different behavior when compiled on a 32 bit or 64 bit platform.

The command `#print opaques Stream.forIn` shows that `Stream.forIn` is possibly partial since it
depends on the partial definition `Stream.forIn.visit`. Indeed, `Stream.forIn` may not terminate
when the input stream is unbounded.

The command `#print opaques Classical.choice` shows that `Classical.choice` is itself an opaque
definition: it is an axiom. However, `#print opaques Classical.axiomOfChoice` returns nothing
since it is a proposition, hence not computationally relevant. \(The command `#print axioms` does
reveal that `Classical.axiomOfChoice` depends on the `Classical.choice` axiom.\)

## \#print
Defined in: `Lean.Parser.Command.printRaw`

Prints the type and value of a declaration as raw terms (see `raw⟦ … ⟧`), for debugging.
Attributes and other properties of the declaration are not shown.

## \#print
Defined in: `Mathlib.PrintSorries.«command#printSorriesIn_»`

* `#print sorries` prints all sorries that the current module depends on.

* `#print sorries id1 id2 ... idn` prints all sorries that the provided declarations depend on.

* `#print sorries in CMD` prints all the sorries in declarations added by the command.

Displayed sorries are hoverable and support "go to definition".

## \#print
Defined in: `Lean.Parser.Command.printEqns`


## \#print
Defined in: `Batteries.Tactic.«command#printDependents___»`

The command `#print dependents X Y` prints a list of all the declarations in the file that
transitively depend on `X` or `Y`. After each declaration, it shows the list of all declarations
referred to directly in the body which also depend on `X` or `Y`.

For example, `#print axioms bar'` below shows that `bar'` depends on `Classical.choice`, but not
why. `#print dependents Classical.choice` says that `bar'` depends on `Classical.choice` because
it uses `foo` and `foo` uses `Classical.em`. `bar` is not listed because it is proved without using
`Classical.choice`.

```
import Batteries.Tactic.PrintDependents

theorem foo : x = y ∨ x ≠ y := Classical.em _
theorem bar : 1 = 1 ∨ 1 ≠ 1 := by simp
theorem bar' : 1 = 1 ∨ 1 ≠ 1 := foo

#print axioms bar'
-- 'bar'' depends on axioms: [Classical.choice, Quot.sound, propext]

#print dependents Classical.choice
-- foo: Classical.em
-- bar': foo
```

## \#print
Defined in: `Mathlib.PrintSorries.printSorriesStx`

* `#print sorries` prints all sorries that the current module depends on.

* `#print sorries id1 id2 ... idn` prints all sorries that the provided declarations depend on.

* `#print sorries in CMD` prints all the sorries in declarations added by the command.

Displayed sorries are hoverable and support "go to definition".

## \#print
Defined in: `Lean.Parser.Command.print`


## \#print_fun_prop_theorems
Defined in: `Mathlib.Meta.FunProp.«command#print_fun_prop_theorems__»`

Command that prints all function properties attached to a function.

For example

```
#print_fun_prop_theorems HAdd.hAdd
```

might print out

```
Continuous
  continuous_add, args: [4,5], priority: 1000
  continuous_const_add, args: [5], priority: 1000
  continuous_add_const, args [4], priority: 1000
  ...
Differentiable
  Differentiable.add, args: [4,5], priority: 1000
  Differentiable.add_const, args: [4], priority: 1000
  Differentiable.const_add, args: [5], priority: 1000
  ...
```

You can also see only theorems about a concrete function property

```
#print_fun_prop_theorems HAdd.hAdd Continuous
```

## \#pull
Defined in: `Mathlib.Tactic.Push.pullCommand`

The syntax is `#pull head e`, where `head` is a constant and `e` is an expression,
which will print the `pull head` form of `e`.

`#pull` understands local variables, so you can use them to introduce parameters.

## \#push
Defined in: `Mathlib.Tactic.Push.pushCommand`

`#push head e`, where `head` is a constant and `e` is an expression,
prints the `push head` form of `e`.

`#push` understands local variables, so you can use them to introduce parameters.

## \#push_discr_tree
Defined in: `Mathlib.Tactic.Push.pushTree`

`#push_discr_tree X` shows the discrimination tree of all lemmas used by `push X`.
This can be helpful when you are constructing a set of `push` lemmas for the constant `X`.

## \#reduce
Defined in: `Lean.reduceCmd`

`#reduce <expression>` reduces the expression `<expression>` to its normal form. This
involves applying reduction rules until no further reduction is possible.

By default, proofs and types within the expression are not reduced. Use modifiers
`(proofs := true)`  and `(types := true)` to reduce them.
Recall that propositions are types in Lean.

**Warning:** This can be a computationally expensive operation,
especially for complex expressions.

Consider using `#eval <expression>` for simple evaluation/execution
of expressions.

## \#redundant_imports
Defined in: `«command#redundant_imports»`

List the imports in this file which can be removed
because they are transitively implied by another import.

## \#reset_min_imports
Defined in: `Mathlib.Linter.«command#reset_min_imports»`

`#reset_min_imports` sets to empty the current list of cumulative imports.

## \#rw??
Defined in: `Mathlib.Tactic.LibraryRewrite.rw??Command`

`#rw?? e` gives all possible rewrites of `e`. It is a testing command for the `rw??` tactic

## \#sample
Defined in: `Plausible.«command#sample_»`

`#sample type`, where `type` has an instance of `SampleableExt`, prints ten random
values of type `type` using an increasing size parameter.

```lean
#sample Nat
-- prints
-- 0
-- 0
-- 2
-- 24
-- 64
-- 76
-- 5
-- 132
-- 8
-- 449
-- or some other sequence of numbers

#sample List Int
-- prints
-- []
-- [1, 1]
-- [-7, 9, -6]
-- [36]
-- [-500, 105, 260]
-- [-290]
-- [17, 156]
-- [-2364, -7599, 661, -2411, -3576, 5517, -3823, -968]
-- [-643]
-- [11892, 16329, -15095, -15461]
-- or whatever
```

## \#search
Defined in: `LeanSearchClient.search_cmd`

Search from within Lean, depending on the option `leansearchclient.backend` (currently only leansearch).
Queries should be a string that ends with a `.` or `?`. This works as a command, as a term
and as a tactic as in the following examples. In tactic mode, only valid tactics are displayed.

```lean
#search "If a natural number n is less than m, then the successor of n is less than the successor of m."

example := #search "If a natural number n is less than m, then the successor of n is less than the successor of m."

example : 3 ≤ 5 := by
  #search "If a natural number n is less than m, then the successor of n is less than the successor of m."
  sorry

In tactic mode, if the query string is not supplied, then [LeanStateSearch](https://premise-search.com) is queried based on the goal state.
```lean

## \#show_deprecated_modules
Defined in: `Lean.Parser.Command.showDeprecatedModules`

`#show_deprecated_modules` displays all modules in the current environment that have been
marked with `deprecated_module`.

## \#show_imports
Defined in: `ImportGraph.Shake.«command#show_imports_For__»`

`#show_imports for <cmd>` shows a minimal set of imports needed by `<cmd>`. This includes

- The import needs of any declarations elaborated in the command
- The import needs of any previously-defined constants from the same file used in those
  declarations
- The syntax needs of the current command (but not the syntax needs of same-file dependencies of
  constants produced in the command, which we do not have access to)
- Any extra shake records produced by the command. (These may be due to syntax, tactics, etc.)

The imports may be copied by clicking the "copy" icon.

## \#show_kind
Defined in: `Mathlib.Linter.UnusedTactic.«command#show_kind_»`

`#show_kind tac` takes as input the syntax of a tactic and returns the `SyntaxNodeKind`
at the head of the tactic syntax tree.

The input syntax needs to parse, though it can be *extremely* elided.
For instance, to see the `SyntaxNodeKind` of the `refine` tactic, you could use

```
#show_kind refine _
```

The trailing underscore `_` makes the syntax valid, since `refine` expects something else.

## \#show_unused
Defined in: `Batteries.Tactic.ShowUnused.«command#show_unused___»`

`#show_unused decl1 decl2 ..` will highlight every theorem or definition in the current file
not involved in the definition of declarations `decl1`, `decl2`, etc. The result is shown
both in the message on `#show_unused`, as well as on the declarations themselves.

```
def foo := 1
def baz := 2
def bar := foo
#show_unused bar -- highlights `baz`
```

## \#simp
Defined in: `Mathlib.Tactic.Conv.simpCmd`

* `#simp => e` runs `simp` on the expression `e` and displays the resulting expression after
  simplification.

* `#simp only [lems] => e` runs `simp only [lems]` on `e`.

* The `=>` is optional, so `#simp e` and `#simp only [lems] e` have the same behavior.
  It is mostly useful for disambiguating the expression `e` from the lemmas.

## \#stacks_tags
Defined in: `Mathlib.CrossRef.stacksTags`

`#stacks_tags` retrieves all declarations that have the `stacks` attribute.

For each found declaration, it prints a line

```
'declaration_name' corresponds to tag 'declaration_tag'.
```

The variant `#stacks_tags!` also adds the theorem statement \(for theorems\)
or declaration type \(for definitions, structures, instances, etc.\) after each summary line.

## \#string_diagram
Defined in: `Mathlib.Tactic.Widget.stringDiagram`

Display the string diagram for a given term.

Example usage:

```
/- String diagram for the equality theorem. -/
#string_diagram MonoidalCategory.whisker_exchange

/- String diagram for the morphism. -/
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) in
#string_diagram f
```

## \#synth
Defined in: `Lean.Parser.Command.synth`


## \#test
Defined in: `Plausible.«command#test_»`


## \#time
Defined in: `Lean.Parser.timeCmd`

Time the elaboration of a command, and print the result (in milliseconds).

Example usage:
```lean
set_option maxRecDepth 100000 in
#time example : (List.range 500).length = 500 := rfl
```

## \#trans_imports
Defined in: `transImportsStx`

`#trans_imports` reports how many transitive imports the current module has.
The command takes an optional string input: `#trans_imports str` also shows the transitively
imported modules whose name begins with `str`.

Mostly for the sake of tests, the command also takes an optional `at_most x` input:
if the number of imports does not exceed `x`, then the message involves `x`, rather than the
actual, possibly varying, number of imports.

## \#unfold?
Defined in: `Mathlib.Tactic.ClickSuggestions.«command#unfold?_»`

`#unfold? e` gives all unfolds of `e`.
In tactic mode, use `unfold?` instead.

## \#version
Defined in: `Lean.Parser.Command.version`

Shows the current Lean version. Prints `Lean.versionString`.

## \#whats_new
Defined in: `Mathlib.WhatsNew.«command#whats_newIn__»`

`#whats_new in` executes the following command and then prints the
declarations that were added to the environment.

## \#where
Defined in: `Lean.Parser.Command.where`

`#where` gives a description of the state of the current scope scope.
This includes the current namespace, `open` namespaces, `universe` and `variable` commands,
and options set with `set_option`.

## \#whnf
Defined in: `Mathlib.Tactic.Conv.whnfCmd`

The command `#whnf e` evaluates `e` to Weak Head Normal Form, which means that the "head"
of the expression is reduced to a primitive - a lambda or forall, or an axiom or inductive type.
It is similar to `#reduce e`, but it does not reduce the expression completely,
only until the first constructor is exposed. For example:

```
open Nat List
set_option pp.notation false
#whnf [1, 2, 3].map succ
-- cons (succ 1) (map succ (cons 2 (cons 3 nil)))
#reduce [1, 2, 3].map succ
-- cons 2 (cons 3 (cons 4 nil))
```

The head of this expression is the `List.cons` constructor,
so we can see from this much that the list is not empty,
but the subterms `Nat.succ 1` and `List.map Nat.succ (List.cons 2 (List.cons 3 List.nil))` are
still unevaluated. `#reduce` is equivalent to using `#whnf` on every subexpression.

## \#whnfR
Defined in: `Mathlib.Tactic.Conv.whnfRCmd`

The command `#whnfR e` evaluates `e` to Weak Head Normal Form with Reducible transparency,
that is, it uses `whnf` but only unfolding reducible definitions.

## \#widget
Defined in: `Lean.Widget.widgetCmd`

Use `#widget <widget>` to display a panel widget,
and `#widget <widget> with <props>` to display it with the given props.
Useful for debugging widgets.

The type of `<widget>` must implement `Widget.ToModule`,
and the type of `<props>` must implement `Server.RpcEncodable`.
In particular, `<props> : Json` works.

## \#wikidata_tags
Defined in: `Mathlib.CrossRef.wikidataTags`

The `#wikidata_tags` command retrieves all declarations that have the `wikidata` attribute.

For each found declaration, it prints a line

```
'declaration_name' corresponds to tag 'declaration_tag'.
```

The variant `#wikidata_tags!` also adds the theorem statement \(for theorems\)
or declaration type \(for definitions, structures, instances, etc.\) after each summary line.

## \#with_exporting
Defined in: `Lean.Parser.Command.withExporting`

Debugging command. Runs the following command in an exported context just like elaboration of
declaration signatures.

## /-!
Defined in: `Lean.Parser.Command.moduleDoc`

`/-! <text> -/` defines a *module docstring* that can be displayed by documentation generation
tools. The string is associated with the corresponding position in the file. It can be used
multiple times in the same file.

## /--
Defined in: `Lean.Parser.Command.addDocString`

Adds a docstring to an existing declaration, replacing any existing docstring.
The provided docstring should be written as a docstring for the `add_decl_doc` command, as in
```
/-- My new docstring -/
add_decl_doc oldDeclaration
```

This is useful for auto-generated declarations
for which there is no place to write a docstring in the source code.

Parent projections in structures are an example of this:
```lean
structure Triple (α β γ : Type) extends Prod α β where
  thrd : γ

/-- Extracts the first two projections of a triple. -/
add_decl_doc Triple.toProd
```

Documentation can only be added to declarations in the same module.

## ?
Defined in: `Lean.Parser.Command.binderPredicate`

Declares a binder predicate.  For example:
```lean
binder_predicate x " > " y:term => `($x > $y)
```

## abbrev
Defined in: `Lean.Parser.Command.declaration`


## add_aesop_rules
Defined in: `Aesop.Frontend.Parser.addRules`


## alias
Defined in: `Batteries.Tactic.Alias.alias`

The command `alias name := target` creates a synonym of `target` with the given name.

The command `alias ⟨fwd, rev⟩ := target` creates synonyms for the forward and reverse directions
of an iff theorem. Use `_` if only one direction is required.

These commands accept all modifiers and attributes that `def` and `theorem` do.

An alias of a definition has the same reducibility status as its target, so an alias of an
`abbrev` is reducible. A reducibility attribute on the alias, such as `@[irreducible]`, sets its
status instead.

## alias
Defined in: `Batteries.Tactic.Alias.aliasLR`

The command `alias name := target` creates a synonym of `target` with the given name.

The command `alias ⟨fwd, rev⟩ := target` creates synonyms for the forward and reverse directions
of an iff theorem. Use `_` if only one direction is required.

These commands accept all modifiers and attributes that `def` and `theorem` do.

An alias of a definition has the same reducibility status as its target, so an alias of an
`abbrev` is reducible. A reducibility attribute on the alias, such as `@[irreducible]`, sets its
status instead.

## allow_unused_tactic
Defined in: `Mathlib.Linter.UnusedTactic.allowUnusedTactic`

`allow_unused_tactic` takes as input a space-separated list of identifiers.
These identifiers are then allowed by the unused tactic linter:
even if these tactics do not modify goals, there will be no warning emitted.

Note: for this to work, these identifiers should be the `SyntaxNodeKind` of each tactic.

For instance, you can allow the `done` and `skip` tactics using

```
allow_unused_tactic Lean.Parser.Tactic.done Lean.Parser.Tactic.skip
```

This change is global and persistent across imports. For a file-local or scoped change, use
`local allow_unused_tactic` or `scoped allow_unused_tactic`, respectively.

The command `#show_kind tac` may help to find the `SyntaxNodeKind`.

## assert_no_sorry
Defined in: `commandAssert_no_sorry_`

Throws an error if the given identifier uses sorryAx.

## assert_not_exists
Defined in: `Lean.Parser.Command.assertNotExists`

`assert_not_exists Foo Bar` asserts that the declarations `Foo` and `Bar` do not exist
in the current import scope. Used for dependency management.

## assert_not_imported
Defined in: `Lean.Parser.Command.assertNotImported`

`assert_not_imported Mod1 Mod2` asserts that the modules `Mod1` and `Mod2` are not
transitively imported by the current file. Used for dependency management.

## attribute
Defined in: `Lean.Parser.Command.attribute`


## builtin_cbv_simproc
Defined in: `Lean.Parser.«command__Builtin_cbv_simproc____(_):=_»`


## builtin_cbv_simproc_decl
Defined in: `Lean.Parser.«command_Builtin_cbv_simproc_decl_(_):=_»`


## builtin_cbv_simproc_pattern%
Defined in: `Lean.Parser.cbvSimprocPatternBuiltin`


## builtin_dsimproc
Defined in: `Lean.Parser.«command__Builtin_dsimproc__[_]_(_):=_»`

A builtin defeq simplification procedure.

## builtin_dsimproc_decl
Defined in: `Lean.Parser.«command_Builtin_dsimproc_decl_(_):=_»`

A builtin defeq simplification procedure declaration.

## builtin_grind_propagator
Defined in: `Lean.Parser.«command_Builtin_grind_propagator____:=_»`

A builtin propagator for the `grind` tactic.

## builtin_simproc
Defined in: `Lean.Parser.«command__Builtin_simproc__[_]_(_):=_»`

A builtin simplification procedure.

## builtin_simproc_decl
Defined in: `Lean.Parser.«command_Builtin_simproc_decl_(_):=_»`

A builtin simplification procedure declaration.

## builtin_simproc_pattern%
Defined in: `Lean.Parser.simprocPatternBuiltin`

Auxiliary command for associating a pattern with a builtin simplification procedure.

## cbv_simproc
Defined in: `Lean.Parser.«command__Cbv_simproc____(_):=_»`

A user-defined simplification procedure used by the `cbv` tactic.
The body must have type `Lean.Meta.Sym.Simp.Simproc` (`Expr → SimpM Result`).
Procedures are indexed by a discrimination tree pattern and fire at one of three phases:
`↓` (pre), `cbv_eval` (eval), or `↑` (post, default).

## cbv_simproc_decl
Defined in: `Lean.Parser.«command_Cbv_simproc_decl_(_):=_»`

A `cbv_simproc` declaration without automatically adding it to the cbv simproc set.
To activate, use `attribute [cbv_simproc]`.

## cbv_simproc_pattern%
Defined in: `Lean.Parser.cbvSimprocPattern`


## class
Defined in: `Lean.Parser.Command.classAbbrev`

Expands
```
class abbrev C <params> := D_1, ..., D_n
```
into
```
class C <params> extends D_1, ..., D_n
attribute [instance] C.mk
```

## compile_def%
Defined in: `Mathlib.Util.«commandCompile_def%_»`

`compile_def% Foo.foo` adds compiled code for the definition `Foo.foo`.
This can be used for type class projections or definitions like `List._sizeOf_1`,
for which Lean does not generate compiled code by default
\(since it is not used 99% of the time\).

## compile_inductive%
Defined in: `Mathlib.Util.«commandCompile_inductive%_»`

`compile_inductive% Foo` creates compiled code for the recursor `Foo.rec`,
so that `Foo.rec` can be used in a definition
without having to mark the definition as `noncomputable`.

## declare_aesop_rule_sets
Defined in: `Aesop.Frontend.Parser.declareRuleSets`


## declare_bitwise_int_theorems
Defined in: `commandDeclare_bitwise_int_theorems__`


## declare_bitwise_uint_theorems
Defined in: `commandDeclare_bitwise_uint_theorems__`


## declare_command_config_elab
Defined in: `Lean.Elab.ConfigEval.declareCommandConfig`

`declare_core_config_elab f struct binders* [where ...]` defines a configuration elaborator
```lean
f binders* (cfg : Syntax) (init : struct := {}) (logExceptions : Bool := true) : CommandElabM struct
```
that evaluates the `cfg` configuration items to update `init`.
Acceptable configuration syntax is documented in `Lean.Elab.ConfigEval.foldConfigM`,
which includes anything that looks like `Lean.Parser.Term.optConfig`, possibly wrapped
in null nodes.

The command will transitively derive any necessary `ConfigEval.EvalTerm`/`ConfigEval.EvalExpr`
instances to support evaluation of configuration options for structure fields.
These instances will be `private local`.

See `ConfigEval.defEvalConfigItemCmd` for further documentation.

See also `declare_core_config_elab`, `declare_term_config_elab`, and `declare_config_elab`.

## declare_command_config_elab_legacy
Defined in: `Lean.Elab.Tactic.commandConfigElab`

`declare_command_config_elab_legacy elabName TypeName` declares a function `elabName : Syntax → CommandElabM TypeName`
that elaborates a command configuration.
The configuration can be from `Lean.Parser.Tactic.optConfig` or `Lean.Parser.Tactic.config`,
and these can also be wrapped in null nodes (for example, from `(config)?`).

The elaborator has error recovery enabled.

This command has been deprecated since 2026-05-14. Use `declare_command_config_elab` instead.

## declare_config_elab
Defined in: `Lean.Elab.ConfigEval.declareTacticConfig`

`declare_config_elab f struct binders* [where ...]` defines a configuration elaborator
```lean
f binders* (cfg : Syntax) (init : struct := {}) (logExceptions : Bool := true) : TacticM struct
```
that evaluates the `cfg` configuration items to update `init`.
Acceptable configuration syntax is documented in `Lean.Elab.ConfigEval.foldConfigM`,
which includes anything that looks like `Lean.Parser.Term.optConfig`, possibly wrapped
in null nodes.

When `logExceptions` is true, it uses the current `recover` state to decide whether or not to
recover by logging errors and skipping invalid options.

The command will transitively derive any necessary `ConfigEval.EvalTerm`/`ConfigEval.EvalExpr`
instances to support evaluation of configuration options for structure fields.
These instances will be `private local`.

See `ConfigEval.defEvalConfigItemCmd` for further documentation.

See also `declare_core_config_elab`, `declare_term_config_elab`, and `declare_command_config_elab`.

## declare_config_elab_legacy
Defined in: `Lean.Elab.Tactic.configElab`

`declare_config_elab_legacy elabName TypeName` declares a function `elabName : Syntax → TacticM TypeName`
that elaborates a tactic configuration.
The tactic configuration can be from `Lean.Parser.Tactic.optConfig` or `Lean.Parser.Tactic.config`,
and these can also be wrapped in null nodes (for example, from `(config)?`).

The elaborator responds to the current recovery state.

For defining elaborators for commands, use `declare_command_config_elab`.

This command has been deprecated since 2026-05-14. Use `declare_config_elab` instead.

## declare_core_config_elab
Defined in: `Lean.Elab.ConfigEval.declareCoreConfigElab`

`declare_core_config_elab f struct binders* [where ...]` defines a configuration elaborator
```lean
f binders* (cfg : Syntax) (init : struct := {}) (logExceptions : Bool := false) : CoreM struct
```
that evaluates the `cfg` configuration items to update `init`.
Acceptable configuration syntax is documented in `Lean.Elab.ConfigEval.foldConfigM`,
which includes anything that looks like `Lean.Parser.Term.optConfig`, possibly wrapped
in null nodes.

The command will transitively derive any necessary `ConfigEval.EvalTerm`/`ConfigEval.EvalExpr`
instances to support evaluation of configuration options for structure fields.
These instances will be `private local`.

See `ConfigEval.defEvalConfigItemCmd` for further documentation.

See also `declare_term_config_elab`, `declare_config_elab`, and `declare_command_config_elab`.

## declare_decidable_int_quantifiers
Defined in: `commandDeclare_decidable_int_quantifiers__`


## declare_decidable_uint_quantifiers
Defined in: `commandDeclare_decidable_uint_quantifiers__`


## declare_eval_bin
Defined in: `Lean.Meta.Sym.Simp.commandDeclare_eval_bin__`


## declare_eval_bin
Defined in: `Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__`


## declare_eval_bin_bitwise
Defined in: `Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bitwise__`


## declare_eval_bin_bitwise
Defined in: `Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bitwise__`


## declare_eval_bin_bool_pred
Defined in: `Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bool_pred__`


## declare_eval_bin_bool_pred
Defined in: `Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bool_pred__`


## declare_int_theorems
Defined in: `commandDeclare_int_theorems__`


## declare_simp_like_tactic
Defined in: `Lean.Parser.Tactic.declareSimpLikeTactic`


## declare_sint_simprocs
Defined in: `Lean.commandDeclare_sint_simprocs_`


## declare_syntax_cat
Defined in: `Lean.Parser.Command.syntaxCat`


## declare_term_config_elab
Defined in: `Lean.Elab.ConfigEval.declareTermConfigElab`

`declare_term_config_elab f struct binders* [where ...]` defines a configuration elaborator
```lean
f binders* (cfg : Syntax) (init : struct := {}) (logExceptions : Bool := true) : TermElabM struct
```
that evaluates the `cfg` configuration items to update `init`.
Acceptable configuration syntax is documented in `Lean.Elab.ConfigEval.foldConfigM`,
which includes anything that looks like `Lean.Parser.Term.optConfig`, possibly wrapped
in null nodes.

When `logExceptions` is true, it uses the current `errToSorry` state to decide whether or not to
recover by logging errors and skipping invalid options.

The command will transitively derive any necessary `ConfigEval.EvalTerm`/`ConfigEval.EvalExpr`
instances to support evaluation of configuration options for structure fields.
These instances will be `private local`.

See `ConfigEval.defEvalConfigItemCmd` for further documentation.

See also `declare_core_config_elab`, `declare_config_elab`, and `declare_command_config_elab`.

## declare_uint_simprocs
Defined in: `Lean.commandDeclare_uint_simprocs_`


## declare_uint_theorems
Defined in: `commandDeclare_uint_theorems__`


## def_eval_config_item
Defined in: `Lean.Elab.ConfigEval.defEvalConfigItemCmd`

`def_eval_config_item f binders* for struct` defines a `ConfigEval.EvalConfigItem struct` structure named `f`
parameterized by the given binders. This structure contains a setter for updating a configuration
object of type `struct`.

The command will transitively derive any necessary `ConfigEval.EvalTerm`/`ConfigEval.EvalExpr`
instances to support evaluation of configuration options for structure fields.
The syntax supports `public`/`private` modifiers. It also supports `scoped`/`local`, which apply
to any derived instances.

The `EvalConfigItem struct` structure can be customized with a `where` clause.
The possible items of the `where` clause are:
- `omit f1, f2, f3` disables generating setters for fields `f1`, `f2`, and `f3` of `struct`
- `option key := fun cfg item => ...` adds a configuration option named `key` with the given
expression as its handler. The handler is only called when the key is an exact match.
The provided value is in `item.value`. Such a handler implies `omit key`.
- `option key* := fun cfg item => ...` adds configuration options with `key` as a proper prefix.
The most-specific `*` handler is called if no handlers for exact matches apply.

## def_wanted
Defined in: `«def_wanted»`

This construction would be a welcome contribution to the library!

The syntax mirrors `theorem_wanted` but admits any `Sort` \(not just `Prop`\). It accepts the same
`❰…❱` bracket syntax for cross-referencing earlier `theorem_wanted` or `def_wanted` declarations,
including parametrised ones — `❰foo❱ x y` applies `foo`'s parameters. A body without any `❰…❱`
reference is rejected with an actionable "Try this:" suggesting `def`.

A **bodyless** `def_wanted` records an opaque placeholder of type `... → DefWanted type` \(a hole\). A
`def_wanted` **with a body** is instead emitted as a genuine `@[reducible]` definition of type
`... → DerivedWanted type` \(carrying the body\), so `❰foo❱` inlines it and is definitionally equal to
its body — letting you derive honest accessors and data on top of opaque holes. The `DerivedWanted`
wrapper keeps it from being used directly as a value of `type`; only `❰…❱` accesses it. Either
way no `axiom`/`sorry` is introduced \(see the module docstring\).

Modifiers \(such as `@[simp]`\) are accepted for syntactic compatibility with `def` but are
currently ignored.

Typical usage:

```
def_wanted decision_procedure (n : Nat) : Decidable (Nat.Prime n)

def_wanted prime_dec_3 : Decidable (Nat.Prime 3) := ❰decision_procedure❱ 3
```

## deprecate
Defined in: `Mathlib.Tactic.DeprecateTo.oldStx`

Writing

```
#deprecate to new_name new_name₂ ... new_nameₙ
theorem old_name : True := .intro
```

where `new_name new_name₂ ... new_nameₙ` is a sequence of identifiers produces the
`Try this` suggestion:

```
theorem new_name : True := .intro

@[deprecated (since := "YYYY-MM-DD")] alias old_name := new_name

@[deprecated (since := "YYYY-MM-DD")] alias old_name₂ := new_name₂
...

@[deprecated (since := "YYYY-MM-DD")] alias old_nameₙ := new_nameₙ
```

where `old_name old_name₂ ... old_nameₙ` are the non-blacklisted declarations
\(auto\)generated by the initial command.

The "YYYY-MM-DD" entry is today's date and it is automatically filled in.

`#deprecate to` makes an effort to match `old_name`, the "visible" name, with
`new_name`, the first identifier produced by the user.
The "old", autogenerated declarations `old_name₂ ... old_nameₙ` are retrieved in alphabetical order.
In the case in which the initial declaration produces at most 1 non-blacklisted
declarations besides itself, the alphabetical sorting is irrelevant.

Technically, the command also take an optional `String` argument to fill in the date in `since`.
However, its use is mostly intended for debugging purposes, where having a variable date would
make tests time-dependent.

## deprecated_module
Defined in: `Lean.Parser.Command.deprecated_module`

`deprecated_module` marks the current module as deprecated.
When another module imports a deprecated module, a warning is emitted during elaboration.

```
deprecated_module "use NewModule instead" (since := "2026-03-19")
```

The warning message is optional but recommended.
The warning can be disabled with `set_option linter.deprecated.module false` or
`-Dlinter.deprecated.module=false`.

## deprecated_syntax
Defined in: `Lean.Parser.Command.deprecatedSyntax`

Mark a syntax kind as deprecated. When this syntax is elaborated, a warning will be emitted.

```
deprecated_syntax Lean.Parser.Term.let_fun "use `have` instead" (since := "2026-03-18")
```

Syntax can also be deprecated where it is declared, using `@[deprecated "..." (since := "...")]`
on the `syntax`, `macro`, `elab` or `notation` command that declares it.

The deprecation can be followed by `macro_rules`-style alternatives that rewrite the deprecated
syntax into its replacement. When the user writes syntax matched by one of the alternatives, the
warning offers the result as a "Try this" suggestion. Only the first alternative whose pattern
matches is run; if it throws an exception (such as `Macro.throwUnsupported`), there is no
suggestion.

```
deprecated_syntax Lean.Parser.Tactic.rwaAtLegacyLocation
  "use `rw [...] at ... <;> assumption` instead" (since := "2026-08-27")
  | `(tactic| rwa $rws:rwRuleSeq $loc:location) =>
    `(tactic| rw $rws:rwRuleSeq $loc:location <;> assumption)
```

As with `macro_rules`, the patterns are syntax quotations of the deprecated syntax kind and the
right-hand sides run in `MacroM`. Alternatively, a single alternative with an identifier pattern,
such as `| stx => f stx` for some `f : Macro`, receives every use of the deprecated syntax. In a
module, the function `f` should be marked as `meta`. A single alternative with the pattern `_`, such
as ``| _ => `(tactic| trivial)``, also receives every use, which is convenient for syntax without
arguments.

The result is printed as source text, so it should be syntax that can be kept in the source. There
are some simple heuristics to ensure that the replacement parses correctly, but in more complex
cases the result will need to be adjusted manually.

Suggestions are only offered for deprecated syntax written by the user, not for deprecated syntax
produced by a macro, and only if the syntax kind belongs to a single syntax category. A later
`deprecated_syntax` command for the same syntax kind replaces the earlier one, including its
alternatives.

## deriving
Defined in: `Lean.Parser.Command.deriving`


## docs_to_verso
Defined in: `Lean.Parser.Command.docs_to_verso`

An internal bootstrapping command that reinterprets a Markdown docstring as Verso.

## dsimproc
Defined in: `Lean.Parser.«command__Dsimproc__[_]_(_):=_»`

Similar to `simproc`, but resulting expression must be definitionally equal to the input one.

## dsimproc_decl
Defined in: `Lean.Parser.«command_Dsimproc_decl_(_):=_»`

A user-defined defeq simplification procedure declaration. To activate this procedure in `simp` tactic,
we must provide it as an argument, or use the command `attribute` to set its `[simproc]` attribute.

## elab
Defined in: `Lean.Parser.Command.elab`


## elab_rules
Defined in: `Lean.Parser.Command.elab_rules`


## elab_stx_quot
Defined in: `Lean.Elab.Term.Quotation.commandElab_stx_quot_`


## end
Defined in: `Lean.Parser.Command.end`

`end` closes a `section` or `namespace` scope. If the scope is named `<id>`, it has to be closed
with `end <id>`. The `end` command is optional at the end of a file.

## erase_aesop_rules
Defined in: `Aesop.Frontend.Parser.eraseRules`


## export
Defined in: `Lean.Parser.Command.export`

Adds names from other namespaces to the current namespace.

The command `export Some.Namespace (name₁ name₂)` makes `name₁` and `name₂`:

- visible in the current namespace without prefix `Some.Namespace`, like `open`, and
- visible from outside the current namespace `N` as `N.name₁` and `N.name₂`.

## Examples

```lean
namespace Morning.Sky
  def star := "venus"
end Morning.Sky

namespace Evening.Sky
  export Morning.Sky (star)
  -- `star` is now in scope
  #check star
end Evening.Sky

-- `star` is visible in `Evening.Sky`
#check Evening.Sky.star
```

## export
Defined in: `Lean.Elab.Command.exportPrivate`

The command `export private a b c in foo bar` is similar to `open private`, but instead of opening
them in the current scope it will create public aliases to the private definition. The definition
will exist at exactly the original location and name, as if the `private` keyword was not used
originally.

It will also open the newly created alias definition under the provided short name, like
`open private`.
It is also possible to specify the module instead with
`export private a b c from Other.Module`.

## extend_docs
Defined in: `Mathlib.Tactic.ExtendDocs.commandExtend_docs__Before__After_`

`extend_docs <declName> before <prefix_string> after <suffix_string>` extends the
docs of `<declName>` by adding `<prefix_string>` before and `<suffix_string>` after.

## gen_injective_theorems%
Defined in: `Lean.Parser.Command.genInjectiveTheorems`

This is an auxiliary command to generate constructor injectivity theorems for
inductive types defined at `Prelude.lean`.
Temporarily also controls the generation of the `ctorIdx` definition.
It is meant for bootstrapping purposes only.

## grind_annotated
Defined in: `Lean.Parser.Command.grindAnnotated`

`grind_annotated "YYYY-MM-DD"` marks the current file as having been manually annotated for `grind`.

When the LibrarySuggestion framework is called with `caller := "grind"` (as happens when using
`grind +suggestions`), theorems from grind-annotated files are excluded from premise selection.
This is because these files have already been manually reviewed and annotated with appropriate
`@[grind]` attributes.

The date argument (in YYYY-MM-DD format) records when the file was annotated. This is currently
informational only, but may be used in the future to detect files that have been significantly
modified since annotation and may need re-review.

Example:
```lean
grind_annotated "2025-01-15"
```

This command should typically appear near the top of a file, after imports.

## grind_pattern
Defined in: `Lean.Parser.Command.grindPattern`

The `grind_pattern` command can be used to manually select a pattern for theorem instantiation.
Enabling the option `trace.grind.ematch.instance` causes `grind` to print a trace message for each
theorem instance it generates, which can be helpful when determining patterns.

When multiple patterns are specified together, all of them must match in the current context before
`grind` attempts to instantiate the theorem. This is referred to as a *multi-pattern*.
This is useful for theorems such as transitivity rules, where multiple premises must be simultaneously
present for the rule to apply.

In the following example, `R` is a transitive binary relation over `Int`.
```
opaque R : Int → Int → Prop
axiom Rtrans {x y z : Int} : R x y → R y z → R x z
```
To use the fact that `R` is transitive, `grind` must already be able to satisfy both premises.
This is represented using a multi-pattern:
```lean
grind_pattern Rtrans => R x y, R y z

example {a b c d} : R a b → R b c → R c d → R a d := by
  grind
```
The multi-pattern `R x y`, `R y z` instructs `grind` to instantiate `Rtrans` only when both `R x y`
and `R y z` are available in the context. In the example, `grind` applies `Rtrans` to derive `R a c`
from `R a b` and `R b c`, and can then repeat the same reasoning to deduce `R a d` from `R a c` and
`R c d`.

You can add constraints to restrict theorem instantiation. For example:
```lean
grind_pattern extract_extract => (as.extract i j).extract k l where
  as =/= #[]
```
The constraint instructs `grind` to instantiate the theorem only if `as` is **not** definitionally equal
to `#[]`.

## Constraints

- `x =/= term`: The term bound to `x` (one of the theorem parameters) is **not** definitionally equal to `term`.
  The term may contain holes (i.e., `_`).

- `x =?= term`: The term bound to `x` is definitionally equal to `term`.
  The term may contain holes (i.e., `_`).

- `size x < n`: The term bound to `x` has size less than `n`. Implicit arguments
and binder types are ignored when computing the size.

- `depth x < n`: The term bound to `x` has depth less than `n`.

- `is_ground x`: The term bound to `x` does not contain local variables or meta-variables.

- `is_value x`: The term bound to `x` is a value. That is, it is a constructor fully applied to value arguments,
a literal (`Nat`, `Int`, `String`, etc.), or a lambda `fun x => t`.

- `is_strict_value x`: Similar to `is_value`, but without lambdas.

- `not_value x`: The term bound to `x` is a **not** value (see `is_value`).

- `not_strict_value x`: Similar to `not_value`, but without lambdas.

- `gen < n`: The theorem instance has generation less than `n`. Recall that each term is assigned a
generation, and terms produced by theorem instantiation have a generation that is one greater than
the maximal generation of all the terms used to instantiate the theorem. This constraint complements
the `gen` option available in `grind`.

- `max_insts < n`: A new instance is generated only if less than `n` instances have been generated so far.

- `guard e`: The instantiation is delayed until `grind` learns that `e` is `true` in this state.

- `check e`: Similar to `guard e`, but `grind` checks whether `e` is implied by its current state by
assuming `¬ e` and trying to deduce an inconsistency.

## Example

Consider the following example where `f` is a monotonic function
```
opaque f : Nat → Nat
axiom fMono : x ≤ y → f x ≤ f y
```
and you want to instruct `grind` to instantiate `fMono` for every pair of terms `f x` and `f y` when
`x ≤ y` and `x` is **not** definitionally equal to `y`. You can use
```
grind_pattern fMono => f x, f y where
  guard x ≤ y
  x =/= y
```
Then, in the following example, only three instances are generated.
```lean
/--
trace: [grind.ematch.instance] fMono: a ≤ f a → f a ≤ f (f a)
[grind.ematch.instance] fMono: f a ≤ f (f a) → f (f a) ≤ f (f (f a))
[grind.ematch.instance] fMono: a ≤ f (f a) → f a ≤ f (f (f a))
-/
#guard_msgs in
example : f b = f c → a ≤ f a → f (f a) ≤ f (f (f a)) := by
  set_option trace.grind.ematch.instance true in
  grind
```

## grind_propagator
Defined in: `Lean.Parser.«command_Grind_propagator___(_):=_»`

A user-defined propagator for the `grind` tactic.

## guard_min_heartbeats
Defined in: `Mathlib.CountHeartbeats.commandGuard_min_heartbeatsApproximately_In__`

Guard the minimal number of heartbeats used in the enclosed command.

This is most useful in the context of debugging and minimizing an example of a slow declaration.
By guarding the number of heartbeats used in the slow declaration,
an error message will be generated if a minimization step makes the slow behaviour go away.

The default number of minimal heartbeats is the value of `maxHeartbeats` \(typically 200000\).
Alternatively, you can specify a number of heartbeats to guard against,
using the syntax `guard_min_heartbeats n in cmd`.

The optional `approximately` keyword rounds down the heartbeats to the nearest thousand.
This helps make the tests more stable to small changes in heartbeats.
To use this functionality, use `guard_min_heartbeats approximately (n)? in cmd`.

## import
Defined in: `Lean.Parser.Command.import`


syntax ..."in"... [Lean.Parser.Command.in]

## include
Defined in: `Lean.Parser.Command.include`

`include eeny meeny` instructs Lean to include the section `variable`s `eeny` and `meeny` in all
theorems in the remainder of the current section, differing from the default behavior of
conditionally including variables based on use in the theorem header. Other commands are
not affected. `include` is usually followed by `in theorem ...` to limit the inclusion
to the subsequent declaration.

## init_grind_norm
Defined in: `Lean.Parser.Command.initGrindNorm`


## init_quot
Defined in: `Lean.Parser.Command.init_quot`


## initialize
Defined in: `Lean.Parser.Command.initialize`


## initialize_simps_projections
Defined in: `Lean.Parser.Command.initialize_simps_projections`

This command allows customisation of the lemmas generated by `simps`.

By default, tagging a definition of an element `myObj` of a structure `MyStruct` with `@[simps]`
generates one `@[simp]` lemma `myObj_myProj` for each projection `myProj` of `MyStruct`. There are a
few exceptions to this general rule:

* For algebraic structures, we will automatically use the notation \(like `Mul`\)
  for the projections if such an instance is available.

* By default, the projections to parent structures are not default projections,
  but all the data-carrying fields are \(including those in parent structures\).

This default behavior is customisable as such:

* You can disable a projection by default by running
  `initialize_simps_projections MulEquiv (-invFun)`
  This will ensure that no simp lemmas are generated for this projection,
  unless this projection is explicitly specified by the user \(as in
  `@[simps invFun] def myEquiv : MulEquiv _ _ := _`\).

* Conversely, you can enable a projection by default by running
  `initialize_simps_projections MulEquiv (+toEquiv)`.

* You can specify custom names by writing e.g.
  `initialize_simps_projections MulEquiv (toFun → apply, invFun → symm_apply)`.

* If you want the projection name added as a prefix in the generated lemma name, you can use
  `as_prefix fieldName`:
  `initialize_simps_projections MulEquiv (toFun → coe, as_prefix coe)`
  Note that this does not influence the parsing of projection names: if you have a declaration
  `foo` and you want to apply the projections `snd`, `coe` \(which is a prefix\) and `fst`, in that
  order you can run `@[simps snd_coe_fst] def foo ...` and this will generate a lemma with the
  name `coe_foo_snd_fst`.

Here are a few extra pieces of information:

* Run `initialize_simps_projections?` \(or `set_option trace.simps.verbose true`\)
  to see the generated projections.

* Running `initialize_simps_projections MyStruct` without arguments is not necessary, it has the
  same effect if you just add `@[simps]` to a declaration.

* It is recommended to call `@[simps]` or `initialize_simps_projections` in the same file as the
  structure declaration. Otherwise, the projections could be generated multiple times in different
  files.

Some common uses:

* If you define a new homomorphism-like structure \(like `MulHom`\) you can just run
  `initialize_simps_projections` after defining the `DFunLike` instance \(or instance that implies
  a `DFunLike` instance\).

  ```
    @[macro_inline]
    instance {mM : Mul M} {mN : Mul N} : FunLike (MulHom M N) M N := ...
    initialize_simps_projections MulHom (toFun → apply)
  ```

  This will generate `foo_apply` lemmas for each declaration `foo`.

* If you prefer `coe_foo` lemmas that state equalities between functions, use
  `initialize_simps_projections MulHom (toFun → coe, as_prefix coe)`
  In this case you have to use `@[simps -fullyApplied]` whenever you call `@[simps]`.

* You can also initialize to use both, in which case you have to choose which one to use by default,
  by using either of the following

  ```
    initialize_simps_projections MulHom (toFun → apply, toFun → coe, as_prefix coe, -coe)
    initialize_simps_projections MulHom (toFun → apply, toFun → coe, as_prefix coe, -apply)
  ```

  In the first case, you can get both lemmas using `@[simps, simps -fullyApplied coe]` and in
  the second case you can get both lemmas using `@[simps -fullyApplied, simps apply]`.

* If you declare a new homomorphism-like structure \(like `RelEmbedding`\),
  then `initialize_simps_projections` will automatically find any `DFunLike` coercions
  that will be used as the default projection for the `toFun` field.

  ```
    initialize_simps_projections relEmbedding (toFun → apply)
  ```

* If you have an isomorphism-like structure \(like `Equiv`\) you often want to define a custom
  projection for the inverse:

  ```
    def Equiv.Simps.symm_apply (e : α ≃ β) : β → α := e.symm
    initialize_simps_projections Equiv (toFun → apply, invFun → symm_apply)
  ```

## initialize_simps_projections?
Defined in: `Lean.Parser.Command.commandInitialize_simps_projections?_`

This command allows customisation of the lemmas generated by `simps`.

By default, tagging a definition of an element `myObj` of a structure `MyStruct` with `@[simps]`
generates one `@[simp]` lemma `myObj_myProj` for each projection `myProj` of `MyStruct`. There are a
few exceptions to this general rule:

* For algebraic structures, we will automatically use the notation \(like `Mul`\)
  for the projections if such an instance is available.

* By default, the projections to parent structures are not default projections,
  but all the data-carrying fields are \(including those in parent structures\).

This default behavior is customisable as such:

* You can disable a projection by default by running
  `initialize_simps_projections MulEquiv (-invFun)`
  This will ensure that no simp lemmas are generated for this projection,
  unless this projection is explicitly specified by the user \(as in
  `@[simps invFun] def myEquiv : MulEquiv _ _ := _`\).

* Conversely, you can enable a projection by default by running
  `initialize_simps_projections MulEquiv (+toEquiv)`.

* You can specify custom names by writing e.g.
  `initialize_simps_projections MulEquiv (toFun → apply, invFun → symm_apply)`.

* If you want the projection name added as a prefix in the generated lemma name, you can use
  `as_prefix fieldName`:
  `initialize_simps_projections MulEquiv (toFun → coe, as_prefix coe)`
  Note that this does not influence the parsing of projection names: if you have a declaration
  `foo` and you want to apply the projections `snd`, `coe` \(which is a prefix\) and `fst`, in that
  order you can run `@[simps snd_coe_fst] def foo ...` and this will generate a lemma with the
  name `coe_foo_snd_fst`.

Here are a few extra pieces of information:

* Run `initialize_simps_projections?` \(or `set_option trace.simps.verbose true`\)
  to see the generated projections.

* Running `initialize_simps_projections MyStruct` without arguments is not necessary, it has the
  same effect if you just add `@[simps]` to a declaration.

* It is recommended to call `@[simps]` or `initialize_simps_projections` in the same file as the
  structure declaration. Otherwise, the projections could be generated multiple times in different
  files.

Some common uses:

* If you define a new homomorphism-like structure \(like `MulHom`\) you can just run
  `initialize_simps_projections` after defining the `DFunLike` instance \(or instance that implies
  a `DFunLike` instance\).

  ```
    @[macro_inline]
    instance {mM : Mul M} {mN : Mul N} : FunLike (MulHom M N) M N := ...
    initialize_simps_projections MulHom (toFun → apply)
  ```

  This will generate `foo_apply` lemmas for each declaration `foo`.

* If you prefer `coe_foo` lemmas that state equalities between functions, use
  `initialize_simps_projections MulHom (toFun → coe, as_prefix coe)`
  In this case you have to use `@[simps -fullyApplied]` whenever you call `@[simps]`.

* You can also initialize to use both, in which case you have to choose which one to use by default,
  by using either of the following

  ```
    initialize_simps_projections MulHom (toFun → apply, toFun → coe, as_prefix coe, -coe)
    initialize_simps_projections MulHom (toFun → apply, toFun → coe, as_prefix coe, -apply)
  ```

  In the first case, you can get both lemmas using `@[simps, simps -fullyApplied coe]` and in
  the second case you can get both lemmas using `@[simps -fullyApplied, simps apply]`.

* If you declare a new homomorphism-like structure \(like `RelEmbedding`\),
  then `initialize_simps_projections` will automatically find any `DFunLike` coercions
  that will be used as the default projection for the `toFun` field.

  ```
    initialize_simps_projections relEmbedding (toFun → apply)
  ```

* If you have an isomorphism-like structure \(like `Equiv`\) you often want to define a custom
  projection for the inverse:

  ```
    def Equiv.Simps.symm_apply (e : α ≃ β) : β → α := e.symm
    initialize_simps_projections Equiv (toFun → apply, invFun → symm_apply)
  ```

## insert_to_additive_translation
Defined in: `Mathlib.Tactic.ToAdditive.commandInsert_to_additive_translation__`

`insert_to_additive_translation mulName addName` inserts the translation `mulName ↦ addName`
into the `to_additive` dictionary. This is useful for translating namespaces that don't \(yet\)
have a corresponding translated declaration.

## insert_to_dual_translation
Defined in: `Mathlib.Tactic.ToDual.commandInsert_to_dual_translation__`

`insert_to_dual_translation name dualName` inserts the translation `name ↔ dualName`
into the `to_dual` dictionary. This is useful for translating namespaces that don't \(yet\)
have a corresponding translated declaration.

## instance_wanted
Defined in: `«instance_wanted»`

This typeclass instance would be a welcome contribution to the library!

The syntax mirrors `instance` \(the name is optional, auto-generated from the class head if
absent\) and the payload must be a typeclass. The placeholder is recorded as
`DefWanted (TheClass …)` like `def_wanted`, but additionally the declared name is registered so a
subsequent `theorem_wanted` / `def_wanted` / `instance_wanted` can use it via typeclass synth
without an explicit `❰…❱` reference — matching the auto-availability of regular `instance`
declarations.

Inclusion is **on use** \(like `variable [inst]`\): a later declaration carries a `[d_…]` binder
for an earlier `instance_wanted` only when its statement or body actually uses it. A declaration
that does
not need the instance does not carry it, so unrelated instances do not accumulate as a file grows.
The registration is **module-scoped and order-sensitive**: only `instance_wanted`s declared earlier
in the current file are candidates. Registrations persist across `section` / `namespace` boundaries
within the file and are dropped at module boundaries \(the placeholder defs are `private`, so
nothing propagates to importers\).

Typical usage:

```
def_wanted Jacobian (C : Over (Spec (.of k))) [IsProper C.hom] : Over (Spec (.of k))

instance_wanted : GrpObj (❰Jacobian❱ C)

theorem_wanted comp_ofCurve … : … = η[❰Jacobian❱ C]
  -- automatically picks up the GrpObj instance, no haveI needed
```

## irreducible_def
Defined in: `Lean.Elab.Command.command_Irreducible_def____`

Introduces an irreducible definition.
`irreducible_def foo := 42` generates
a constant `foo : Nat` as well as
a theorem `foo_def : foo = 42`.

## lemma
Defined in: `Batteries.Tactic.Lemma.lemmaCmd`

`lemma` is not supported, please use `theorem` instead

## lemma
Defined in: `«lemma»`

`lemma` means the same as `theorem`. It is used to denote "less important" theorems

## library_note
Defined in: `Batteries.Util.LibraryNote.commandLibrary_note___`

`library_note «my note» /-- documentation -/` creates a library note named `my note`
in the `LibraryNote` namespace, whose content is `/-- documentation -/`.
This can then be cross-referenced using

```
-- See note [some tag]
```

in doc-comments.
You can access the contents using, for example, `#print LibraryNote.my_note`.
\(Note: spaces in the name are converted to underscores in the declaration name for
compatibility with the Lean export format.\)
Use `#help note "some tag"` to display all notes with the tag `"some tag"` in the infoview.
This command can be imported from Batteries.Tactic.HelpCmd .

## lrat_proof
Defined in: `Mathlib.Tactic.Sat.commandLrat_proof_Example____`

A macro for producing SAT proofs from CNF / LRAT files.
These files are commonly used in the SAT community for writing proofs.

The input to the `lrat_proof` command is the name of the theorem to define,
and the statement \(written in CNF format\) and the proof \(in LRAT format\).
For example:

```
lrat_proof foo
  "p cnf 2 4  1 2 0  -1 2 0  1 -2 0  -1 -2 0"
  "5 -2 0 4 3 0  5 d 3 4 0  6 1 0 5 1 0  6 d 1 0  7 0 5 2 6 0"
```

produces a theorem:

```
foo : ∀ (a a_1 : Prop), (¬a ∧ ¬a_1 ∨ a ∧ ¬a_1) ∨ ¬a ∧ a_1 ∨ a ∧ a_1
```

* You can see the theorem statement by hovering over the word `foo`.

* You can use the `example` keyword in place of `foo` to avoid generating a theorem.

* You can use the `include_str` macro in place of the two strings
  to load CNF / LRAT files from disk.

## macro
Defined in: `Lean.Parser.Command.macro`


## macro_rules
Defined in: `Lean.Parser.Command.macro_rules`


## mk_iff_of_inductive_prop
Defined in: `Mathlib.Tactic.MkIff.mkIffOfInductiveProp`

`mk_iff_of_inductive_prop i r` makes an `iff` rule for the inductively-defined proposition `i`.
The new rule `r` has the shape `∀ ps is, i as ↔ ⋁_j, ∃ cs, is = cs`, where

* `ps` are the type parameters,

* `is` are the indices,

* `j` ranges over all possible constructors,

* the `cs` are the parameters for each of the constructors, and

* the equalities `is = cs` are the instantiations for
  each constructor for each of the indices to the inductive type `i`.

In each case, we remove constructor parameters \(i.e. `cs`\) when the corresponding equality would
be just `c = i` for some index `i`.

For example, `mk_iff_of_inductive_prop` on `List.Chain` produces:

```
∀ { α : Type*} (R : α → α → Prop) (a : α) (l : List α),
  Chain R a l ↔ l = [] ∨ ∃ (b : α) (l' : List α), R a b ∧ Chain R b l ∧ l = b :: l'
```

See also the `mk_iff` user attribute.

## mutual
Defined in: `Lean.Parser.Command.mutual`


## name_poly_vars
Defined in: `Mathlib.Tactic.namePolyVarsOver`

The command `name_poly_vars` names variables in
`MvPolynomial (Fin n) R` for the appropriate value of `n`.
The notation introduced by this command is local.

Usage:

```
variable (R : Type) [CommRing R]

name_poly_vars X, Y, Z over R

#check Y -- Y : MvPolynomial (Fin 3) R
```

## name_power_vars
Defined in: `Mathlib.Tactic.namePowerVarsOver`

The command `name_power_vars` names variables in
`MvPowerSeries (Fin n) R` for the appropriate value of `n`.
The notation introduced by this command is local.

Usage:

```
variable (R : Type) [CommRing R]

name_power_vars X, Y, Z over R

#check Y -- Y : MvPowerSeries (Fin 3) R
```

## namespace
Defined in: `Lean.Parser.Command.namespace`

`namespace <id>` opens a section with label `<id>` that influences naming and name resolution inside
the section:
* Declarations names are prefixed: `def seventeen : ℕ := 17` inside a namespace `Nat` is given the
  full name `Nat.seventeen`.
* Names introduced by `export` declarations are also prefixed by the identifier.
* All names starting with `<id>.` become available in the namespace without the prefix. These names
  are preferred over names introduced by outer namespaces or `open`.
* Within a namespace, declarations can be `protected`, which excludes them from the effects of
  opening the namespace.

As with `section`, namespaces can be nested and the scope of a namespace is terminated by a
corresponding `end <id>` or the end of the file.

`namespace` also acts like `section` in delimiting the scope of `variable`, `open`, and other scoped commands.

## norm_cast_add_elim
Defined in: `Lean.Parser.Tactic.normCastAddElim`

`norm_cast_add_elim foo` registers `foo` as an elim-lemma in `norm_cast`.

## notation
Defined in: `Lean.Parser.Command.notation`


## notation3
Defined in: `Mathlib.Notation3.notation3`

`notation3` declares notation using Lean-3-style syntax.

Examples:

```
notation3 "∀ᶠ " (...) " in " f ", " r:(scoped p => Filter.eventually p f) => r
notation3 "MyList[" (x", "* => foldr (a b => MyList.cons a b) MyList.nil) "]" => x
```

By default notation is unable to mention any variables defined using `variable`, but
`local notation3` is able to use such local variables.

The item `(noWs)` forbids whitespace before the next item, as in `syntax`. For example,
`notation3:max μ (noWs) "[|" s "]" => cond μ s` parses `μ[|s]` but not `μ [|s]`.

Use `notation3 (prettyPrint := false)` to keep the command from generating a pretty printer
for the notation.

This command can be used in mathlib4 but it has an uncertain future and was created primarily
for backward compatibility.

## omit
Defined in: `Lean.Parser.Command.omit`

`omit` instructs Lean to not include a variable previously `include`d. Apart from variable names, it
can also refer to typeclass instance variables by type using the syntax `omit [TypeOfInst]`, in
which case all instance variables that unify with the given type are omitted. `omit` should usually
only be used in conjunction with `in` in order to keep the section structure simple.

## open
Defined in: `Lean.Elab.Command.openPrivate`

The command `open private a b c in foo bar` will look for private definitions named `a`, `b`, `c`
in declarations `foo` and `bar` and open them in the current scope. This does not make the
definitions public, but rather makes them accessible in the current section by the short name `a`
instead of the \(unnameable\) internal name for the private declaration, something like
`_private.Other.Module.0.Other.Namespace.foo.a`, which cannot be typed directly because of the `0`
name component.

It is also possible to specify the module instead with
`open private a b c from Other.Module`.

## open
Defined in: `Lean.Parser.Command.open`

Makes names from other namespaces visible without writing the namespace prefix.

Names that are made available with `open` are visible within the current `section` or `namespace`
block. This makes referring to (type) definitions and theorems easier, but note that it can also
make [scoped instances], notations, and attributes from a different namespace available.

The `open` command can be used in a few different ways:

* `open Some.Namespace.Path1 Some.Namespace.Path2` makes all non-protected names in
  `Some.Namespace.Path1` and `Some.Namespace.Path2` available without the prefix, so that
  `Some.Namespace.Path1.x` and `Some.Namespace.Path2.y` can be referred to by writing only `x` and
  `y`.

* `open Some.Namespace.Path hiding def1 def2` opens all non-protected names in `Some.Namespace.Path`
  except `def1` and `def2`.

* `open Some.Namespace.Path (def1 def2)` only makes `Some.Namespace.Path.def1` and
  `Some.Namespace.Path.def2` available without the full prefix, so `Some.Namespace.Path.def3` would
  be unaffected.

  This works even if `def1` and `def2` are `protected`.

* `open Some.Namespace.Path renaming def1 → def1', def2 → def2'` same as `open Some.Namespace.Path
  (def1 def2)` but `def1`/`def2`'s names are changed to `def1'`/`def2'`.

  This works even if `def1` and `def2` are `protected`.

* `open scoped Some.Namespace.Path1 Some.Namespace.Path2` **only** opens [scoped instances],
  notations, and attributes from `Namespace1` and `Namespace2`; it does **not** make any other name
  available.

* `open <any of the open shapes above> in` makes the names `open`-ed visible only in the next
  command or expression.

[scoped instance]: https://lean-lang.org/theorem_proving_in_lean4/type_classes.html#scoped-instances
(Scoped instances in Theorem Proving in Lean)


## Examples

```lean
/-- SKI combinators https://en.wikipedia.org/wiki/SKI_combinator_calculus -/
namespace Combinator.Calculus
  def I (a : α) : α := a
  def K (a : α) : β → α := fun _ => a
  def S (x : α → β → γ) (y : α → β) (z : α) : γ := x z (y z)
end Combinator.Calculus

section
  -- open everything under `Combinator.Calculus`, *i.e.* `I`, `K` and `S`,
  -- until the section ends
  open Combinator.Calculus

  theorem SKx_eq_K : S K x = I := rfl
end

-- open everything under `Combinator.Calculus` only for the next command (the next `theorem`, here)
open Combinator.Calculus in
theorem SKx_eq_K' : S K x = I := rfl

section
  -- open only `S` and `K` under `Combinator.Calculus`
  open Combinator.Calculus (S K)

  theorem SKxy_eq_y : S K x y = y := rfl

  -- `I` is not in scope, we have to use its full path
  theorem SKxy_eq_Iy : S K x y = Combinator.Calculus.I y := rfl
end

section
  open Combinator.Calculus
    renaming
      I → identity,
      K → konstant

  #check identity
  #check konstant
end

section
  open Combinator.Calculus
    hiding S

  #check I
  #check K
end

section
  namespace Demo
    inductive MyType
    | val

    namespace N1
      scoped infix:68 " ≋ " => BEq.beq

      scoped instance : BEq MyType where
        beq _ _ := true

      def Alias := MyType
    end N1
  end Demo

  -- bring `≋` and the instance in scope, but not `Alias`
  open scoped Demo.N1

  #check Demo.MyType.val == Demo.MyType.val
  #check Demo.MyType.val ≋ Demo.MyType.val
  -- #check Alias -- unknown identifier 'Alias'
end
```

## prefix
Defined in: `Lean.Parser.Command.mixfix`


## proof_wanted
Defined in: `«proof_wanted»`

`proof_wanted` is a synonym for `theorem_wanted`; see its documentation. \(It is expected to be
deprecated in favour of `theorem_wanted` eventually.\)

## recall
Defined in: `Lean.Parser.Command.recallCmd`

`recall` restates a previous declaration for illustrative purposes and checks that its type and
optional value are definitionally equal to the original declaration.

## recall?
Defined in: `Lean.Parser.Command.recallQuestionCmd`

`recall?` suggests a `recall` statement for a previous declaration.

## recommended_spelling
Defined in: `Lean.Parser.Command.recommended_spelling`

Documents a recommended spelling for a notation in identifiers.

Theorems should generally be systematically named after their statement, rather than creatively.
Non-identifier notations should be referred to consistently by their recommended spelling.

```
/-- some additional info -/
recommended_spelling "and" for "∧" in [And, «term_∧_»]
```

will do the following:
* Adds the sentence "The recommended spelling of `∧` in identifiers is `and` (some additional info)."
  to the end of the docstring for `And` and for `∧`. If the additional info is more than a single
  line, it will be placed below the sentence instead of in parentheses.
* Registers this information in an environment extension, so that it will later be possible to
  generate a table with all recommended spellings.

You can add attach the recommended spelling to as many declarations as you want. It is recommended
to attach the recommended spelling to all relevant parsers as well as the declaration the parsers
refer to (if such a declaration exists). Note that the `inherit_doc` attribute does *not* copy
recommended spellings, so even though the parser for `∧` uses `@[inherit_doc And]`, we have to
attach the recommended spelling to both `And` and `«term_∧_»`.

The `syntax`, `macro`, `elab` and `notation` commands accept a `(name := parserName)` option to
assign a name to the created parser so that you do not have to guess the automatically generated
name. The `syntax`, `macro` and `elab` commands can be hovered to see the name of the parser.

For complex notations which enclose identifiers, the convention is to use example identifiers rather
than other placeholders. This is an example following the convention:
```lean
recommended_spelling "singleton" for "[a]" in [List.cons, «term[_]»]
```
Using `[·]` or `[⋯]` or `[…]` instead of `[a]` would be against the convention. When attaching a
recommended spelling to a notation whose docstring already has an example, try to reuse the
identifier names chosen in the docstring for consistency.

## register_builtin_option
Defined in: `Lean.Option.registerBuiltinOption`


## register_error_explanation
Defined in: `Lean.Parser.Command.registerErrorExplanationStx`

Registers an error explanation.

Note that the error name is not relativized to the current namespace.

## register_grind_attr
Defined in: `Lean.Parser.Command.registerGrindAttr`


## register_hint
Defined in: `Mathlib.Tactic.Hint.registerHintStx`

Register a tactic for use with the `hint` tactic, e.g. `register_hint 1000 simp_all`.
The numeric argument specifies the priority: tactics with larger priorities run before
those with smaller priorities. The priority must be provided explicitly.

## register_label_attr
Defined in: `Lean.Parser.Command.registerLabelAttr`

Initialize a new "label" attribute.
Declarations tagged with the attribute can be retrieved using `Lean.labelled`.

## register_linter_set
Defined in: `Lean.Linter.«command_Register_linter_set_:=_»`

Declare a new linter set by giving the set of options that will be enabled along with the set.

## register_option
Defined in: `Lean.Option.registerOption`


## register_simp_attr
Defined in: `Lean.Parser.Command.registerSimpAttr`


## register_sym_dsimp
Defined in: `Lean.Parser.Command.registerSymDSimp`

Register a named `Sym.dsimp` variant.

```
register_sym_dsimp myVariant where
  pre  := match
  post := ground >> zeta_delta
  maxSteps := 50000
```

## register_sym_simp
Defined in: `Lean.Parser.Command.registerSymSimp`

Register a named `Sym.simp` variant.

```
register_sym_simp myVariant where
  pre  := telescope
  post := ground >> rewrite [thm1, thm2] with self
  discharger := grind
  maxSteps := 50000
```

## register_sym_simp_attr
Defined in: `Lean.Parser.Command.registerSymSimpAttr`


## register_tactic_tag
Defined in: `Lean.Parser.Command.register_tactic_tag`

Registers a tactic tag, saving its user-facing name and docstring.

Tactic tags can be used by documentation generation tools to classify related tactics.

## register_try?_tactic
Defined in: `Lean.Parser.Command.registerTryTactic`

`register_try?_tactic tac` registers a tactic `tac` as a suggestion generator for the `try?` tactic.

An optional priority can be specified with `register_try?_tactic (priority := 500) tac`.
Higher priority generators are tried first. The default priority is 1000.

## reprove
Defined in: `Lean.Elab.Command.reprove`

Reproves a list of declarations with a given tactic sequence.

```lean
reprove theorem1 theorem2 theorem3 by simp
```

## reset_grind_attrs%
Defined in: `Lean.Parser.resetGrindAttrs`

Reset all `grind` attributes. This command is intended for testing purposes only and should not be used in applications.

## run_cmd
Defined in: `Lean.runCmd`

The `run_cmd doSeq` command executes code in `CommandElabM Unit`.
This is the same as `#eval show CommandElabM Unit from discard do doSeq`.

## run_elab
Defined in: `Lean.runElab`

The `run_elab doSeq` command executes code in `TermElabM Unit`.
This is the same as `#eval show TermElabM Unit from discard do doSeq`.

## run_meta
Defined in: `Lean.runMeta`

The `run_meta doSeq` command executes code in `MetaM Unit`.
This is the same as `#eval show MetaM Unit from discard do doSeq`.

(This is effectively a synonym for `run_elab` since `MetaM` lifts to `TermElabM`.)

## scoped
Defined in: `Mathlib.Tactic.scopedNS`

`scoped[NS]` is similar to the `scoped` modifier on attributes and notations,
but it scopes the syntax in the specified namespace instead of the current namespace.

```
scoped[Matrix] postfix:1024 "ᵀ" => Matrix.transpose
-- declares `ᵀ` as a notation for matrix transposition
-- which is only accessible if you `open Matrix` or `open scoped Matrix`.

namespace Nat

scoped[Nat.Count] attribute [instance] CountSet.fintype
-- make the definition Nat.CountSet.fintype an instance,
-- but only if `Nat.Count` is open
```

## seal
Defined in: `Lean.Parser.commandSeal__`

The `seal foo` command ensures that the definition of `foo` is sealed, meaning it is marked as `[irreducible]`.
This command is particularly useful in contexts where you want to prevent the reduction of `foo` in proofs.

In terms of functionality, `seal foo` is equivalent to `attribute [local irreducible] foo`.
This attribute specifies that `foo` should be treated as irreducible only within the local scope,
which helps in maintaining the desired abstraction level without affecting global settings.

## section
Defined in: `Lean.Parser.Command.section`

A `section`/`end` pair delimits the scope of `variable`, `include`, `open`, `set_option`, and `local`
commands. Sections can be nested. `section <id>` provides a label to the section that has to appear
with the matching `end`. In either case, the `end` can be omitted, in which case the section is
closed at the end of the file.

## set_library_suggestions
Defined in: `Lean.setLibrarySuggestionsCmd`

Specify a library suggestion engine.
Note that Lean does not ship a default library suggestion engine,
so this is only useful in conjunction with a downstream package which provides one.

## set_option
Defined in: `Lean.Parser.Command.set_option`

`set_option <id> <value>` sets the option `<id>` to `<value>`. Depending on the type of the option,
the value can be `true`, `false`, a string, or a numeral. Options are used to configure behavior of
Lean as well as user-defined extensions. The setting is active until the end of the current `section`
or `namespace` or the end of the file.
Auto-completion is available for `<id>` to list available options.

`set_option <id> <value> in <command>` sets the option for just a single command:
```lean
set_option pp.all true in
#check 1 + 1
```
Similarly, `set_option <id> <value> in` can also be used inside terms and tactics to set an option
only in a single term or tactic.

## show_panel_widgets
Defined in: `Lean.Widget.showPanelWidgetsCmd`

Use `show_panel_widgets [<widget>]` to mark that `<widget>`
should always be displayed, including in downstream modules.

The type of `<widget>` must implement `Widget.ToModule`,
and the type of `<props>` must implement `Server.RpcEncodable`.
In particular, `<props> : Json` works.

Use `show_panel_widgets [<widget> with <props>]`
to specify the `<props>` that the widget should be given
as arguments.

Use `show_panel_widgets [local <widget> (with <props>)?]` to mark it
for display in the current section, namespace, or file only.

Use `show_panel_widgets [scoped <widget> (with <props>)?]` to mark it
for display only when the current namespace is open.

Use `show_panel_widgets [-<widget>]` to temporarily hide a previously shown widget
in the current section, namespace, or file.
Note that persistent erasure is not possible, i.e.,
`-<widget>` has no effect on downstream modules.

## simproc
Defined in: `Lean.Parser.«command__Simproc__[_]_(_):=_»`

A user-defined simplification procedure used by the `simp` tactic, and its variants.
Here is an example.
```lean
theorem and_false_eq {p : Prop} (q : Prop) (h : p = False) : (p ∧ q) = False := by simp [*]

open Lean Meta Simp
simproc ↓ shortCircuitAnd (And _ _) := fun e => do
  let_expr And p q := e | return .continue
  let r ← simp p
  let_expr False := r.expr | return .continue
  let proof ← mkAppM ``and_false_eq #[q, (← r.getProof)]
  return .done { expr := r.expr, proof? := some proof }
```
The `simp` tactic invokes `shortCircuitAnd` whenever it finds a term of the form `And _ _`.
The simplification procedures are stored in an (imperfect) discrimination tree.
The procedure should **not** assume the term `e` perfectly matches the given pattern.
The body of a simplification procedure must have type `Simproc`, which is an alias for
`Expr → SimpM Step`
You can instruct the simplifier to apply the procedure before its sub-expressions
have been simplified by using the modifier `↓` before the procedure name.
Simplification procedures can be also scoped or local.

## simproc_decl
Defined in: `Lean.Parser.«command_Simproc_decl_(_):=_»`

A user-defined simplification procedure declaration. To activate this procedure in `simp` tactic,
we must provide it as an argument, or use the command `attribute` to set its `[simproc]` attribute.

## simproc_pattern%
Defined in: `Lean.Parser.simprocPattern`

Auxiliary command for associating a pattern with a simplification procedure.

## sudo
Defined in: `commandSudoSet_option___`

The command `sudo set_option name val` is similar to `set_option name val`,
but it also allows to set undeclared options.

## suppress_compilation
Defined in: `commandSuppress_compilation`

Replacing `def` and `instance` by `noncomputable def` and `noncomputable instance`, designed
to disable the compiler in a given file or a given section.
This is a hack to work around [https://github.com/leanprover-community/mathlib4/issues/7103](https://github.com/leanprover-community/mathlib4/issues/7103).
Note that it does not work with `notation3`. You need to prefix such a notation declaration with
`unsuppress_compilation` if `suppress_compilation` is active.

## syntax
Defined in: `Lean.Parser.Command.syntax`


## syntax
Defined in: `Lean.Parser.Command.syntaxAbbrev`


## tactic_extension
Defined in: `Lean.Parser.Command.tactic_extension`

Adds more documentation as an extension of the documentation for a given tactic.

The extended documentation is placed in the command's docstring. It is shown as part of a bulleted
list, so it should be brief.

## test_extern
Defined in: `Lean.testExternCmd`


## theorem_wanted
Defined in: `«theorem_wanted»`

This proof would be a welcome contribution to the library!

The syntax of `theorem_wanted` declarations is just like that of `theorem`. Without `:=` and a
proof body it records a wanted theorem; with one it records a partial proof that still depends on
other wanted lemmas. Lean checks that `theorem_wanted` declarations are well-formed \(e.g. it
ensures that all the mentioned names are in scope, and that the theorem statement is a valid
proposition\), and records a private placeholder declaration of type `... → ProofWanted statement`.

Modifiers \(such as `@[simp]`\) are accepted for syntactic compatibility with `theorem` but are
currently ignored.

`proof_wanted` is a synonym for `theorem_wanted`.

Inside another `theorem_wanted` or `def_wanted`, write `❰foo❱` to reference an earlier
`theorem_wanted` or `def_wanted` named `foo`. The bracket may appear in the statement or
the body, and each distinct reference becomes a fresh parameter binder of the matching type. For
parametrised `foo : ∀ args, ProofWanted _`, the binder type is itself Π-quantified, so `❰foo❱ x
y` applies the parameter to `x y`. `❰foo❱` only resolves names within the current file, since
the placeholders are `private`.

A body must reference at least one `❰…❱` \(in the statement or the body\); otherwise the body is
a complete proof and the declaration should be a `theorem`.

Typical usage:

```
-- A parameterless wanted fact:
theorem_wanted size_of_two_pushes_onto_empty :
    ((#[] : Array Nat).push 1 |>.push 2).size = 2

-- Referencing an earlier `theorem_wanted` inside a statement (here in the `Fin`
-- bound proof, which rewrites by the wanted fact):
theorem_wanted first_index_after_two_pushes :
    (⟨0, by rw [❰size_of_two_pushes_onto_empty❱]; decide⟩
      : Fin ((#[] : Array Nat).push 1 |>.push 2).size).val = 0

-- A parametrised wanted fact:
theorem_wanted size_after_two_pushes {α : Type _} (a : Array α) (x y : α) :
    ((a.push x).push y).size = a.size + 2

-- Referencing the parametrised wanted with arguments: `❰foo❱ a x y`.
theorem_wanted index_after_two_pushes {α : Type _} (a : Array α) (x y : α) :
    (⟨a.size, by rw [❰size_after_two_pushes❱ a x y]; omega⟩
      : Fin ((a.push x).push y).size).val = a.size

-- A partial proof may be supplied with `:= body`, deferring the harder step via `❰…❱`:
theorem_wanted size_after_three_pushes {α : Type _} (a : Array α) (x y z : α) :
    (((a.push x).push y).push z).size = a.size + 3 := by
  rw [Array.size_push, ❰size_after_two_pushes❱ a x y]
```

## to_additive_name_hint
Defined in: `Mathlib.Tactic.ToAdditive.commandTo_additive_name_hint__`

`to_additive_name_hint src tgt` lets `to_additive` translate the name segment `src` to `tgt`
for the rest of the file current. `src` and `tgt` should both be capitalized.

## to_dual_for
Defined in: `Mathlib.Tactic.ToDual.«commandTo_dual_for_:=_»`

`to_dual_for src := e` tells `to_dual` to translate the constant `src` to `e`,
where `e` can be an arbitrary expression.
To see the expected type of `e` and/or provide a tactic proof, use `to_dual_for src := by ...`

TODO: this currently doesn't accept the `(dont_translate := ...)`/`(relevant_arg := ...)` syntax.
This can be added if necessary.

## to_dual_insert_cast
Defined in: `Mathlib.Tactic.ToDual.«commandTo_dual_insert_cast_:=_»`

The `to_dual_insert_cast` attribute is used to tag declarations `foo` that should not be
unfolded in a proof that is translated. Instead, a rewrite with an equality theorem is inserted.
This equality theorem can then be translated by the translation attribute.

## to_dual_insert_cast_fun
Defined in: `Mathlib.Tactic.ToDual.«commandTo_dual_insert_cast_fun_:=_,_»`

The `to_dual_insert_cast_fun` attribute is used to tag types that should not be unfolded in a
proof that is translated. Instead, a casting function is inserted. This casting function then may be
translated by the translation attribute.

## to_dual_name_hint
Defined in: `Mathlib.Tactic.ToDual.«commandTo_dual_name_hint__,,»`

`to_dual_name_hint src₁ tgt₁, ..., srcₙ tgtₙ` lets `to_dual` translate between the name segments
`srcᵢ` and `tgtᵢ` for the rest of the file current. The name segments should be capitalized.

## unif_hint
Defined in: `Lean.«command__Unif_hint____Where_|_-⊢__»`


## universe
Defined in: `Lean.Parser.Command.universe`

Declares one or more universe variables.

`universe u v`

`Prop`, `Type`, `Type u` and `Sort u` are types that classify other types, also known as
*universes*. In `Type u` and `Sort u`, the variable `u` stands for the universe's *level*, and a
universe at level `u` can only classify universes that are at levels lower than `u`. For more
details on type universes, please refer to [the relevant chapter of Theorem Proving in Lean][tpil
universes].

Just as type arguments allow polymorphic definitions to be used at many different types, universe
parameters, represented by universe variables, allow a definition to be used at any required level.
While Lean mostly handles universe levels automatically, declaring them explicitly can provide more
control when writing signatures. The `universe` keyword allows the declared universe variables to be
used in a collection of definitions, and Lean will ensure that these definitions use them
consistently.

[tpil universes]: https://lean-lang.org/theorem_proving_in_lean4/dependent_type_theory.html#types-as-objects
(Type universes on Theorem Proving in Lean)

```lean
/- Explicit type-universe parameter. -/
def id₁.{u} (α : Type u) (a : α) := a

/- Implicit type-universe parameter, equivalent to `id₁`.
  Requires option `autoImplicit true`, which is the default. -/
def id₂ (α : Type u) (a : α) := a

/- Explicit standalone universe variable declaration, equivalent to `id₁` and `id₂`. -/
universe u
def id₃ (α : Type u) (a : α) := a
```

On a more technical note, using a universe variable only in the right-hand side of a definition
causes an error if the universe has not been declared previously.

```lean
def L₁.{u} := List (Type u)

-- def L₂ := List (Type u) -- error: `unknown universe level 'u'`

universe u
def L₃ := List (Type u)
```

## Examples

```lean
universe u v w

structure Pair (α : Type u) (β : Type v) : Type (max u v) where
  a : α
  b : β

#check Pair.{v, w}
-- Pair : Type v → Type w → Type (max v w)
```

## unlock_limits
Defined in: `Lean.Parser.Command.unlock_limits`

`unlock_limits` disables all built-in resource limit options (currently `maxRecDepth`,
`maxHeartbeats`, and `synthInstance.maxHeartbeats`) in the current scope by setting them to 0.

## unseal
Defined in: `Lean.Parser.commandUnseal__`

The `unseal foo` command ensures that the definition of `foo` is unsealed, meaning it is marked as `[semireducible]`, the
default reducibility setting. This command is useful when you need to allow some level of reduction of `foo` in proofs.

Functionally, `unseal foo` is equivalent to `attribute [local semireducible] foo`.
Applying this attribute makes `foo` semireducible only within the local scope.

## unset_option
Defined in: `Lean.Elab.Command.unsetOption`

Unset a user option

## unsuppress_compilation
Defined in: `commandUnsuppress_compilationIn_`

The command `unsuppress_compilation in def foo : ...` makes sure that the definition is
compiled to executable code, even if `suppress_compilation` is active.

## variable
Defined in: `Lean.Parser.Command.variable`

Declares one or more typed variables, or modifies whether already-declared variables are
  implicit.

Introduces variables that can be used in definitions within the same `namespace` or `section` block.
When a definition mentions a variable, Lean will add it as an argument of the definition. This is
useful in particular when writing many definitions that have parameters in common (see below for an
example).

Variable declarations have the same flexibility as regular function parameters. In particular they
can be [explicit, implicit][binder docs], or [instance implicit][tpil classes] (in which case they
can be anonymous). This can be changed, for instance one can turn explicit variable `x` into an
implicit one with `variable {x}`. Note that currently, you should avoid changing how variables are
bound and declare new variables at the same time; see [issue 2789] for more on this topic.

In *theorem bodies* (i.e. proofs), variables are not included based on usage in order to ensure that
changes to the proof cannot change the statement of the overall theorem. Instead, variables are only
available to the proof if they have been mentioned in the theorem header or in an `include` command
or are instance implicit and depend only on such variables.

See [*Variables and Sections* from Theorem Proving in Lean][tpil vars] for a more detailed
discussion.

[tpil vars]:
https://lean-lang.org/theorem_proving_in_lean4/dependent_type_theory.html#variables-and-sections
(Variables and Sections on Theorem Proving in Lean) [tpil classes]:
https://lean-lang.org/theorem_proving_in_lean4/type_classes.html (Type classes on Theorem Proving in
Lean) [binder docs]:
https://leanprover-community.github.io/mathlib4_docs/Lean/Expr.html#Lean.BinderInfo (Documentation
for the BinderInfo type) [issue 2789]: https://github.com/leanprover/lean4/issues/2789 (Issue 2789
on github)

## Examples

```lean
section
  variable
    {α : Type u}      -- implicit
    (a : α)           -- explicit
    [instBEq : BEq α] -- instance implicit, named
    [Hashable α]      -- instance implicit, anonymous

  def isEqual (b : α) : Bool :=
    a == b

  #check isEqual
  -- isEqual.{u} {α : Type u} (a : α) [instBEq : BEq α] (b : α) : Bool

  variable
    {a} -- `a` is implicit now

  def eqComm {b : α} := a == b ↔ b == a

  #check eqComm
  -- eqComm.{u} {α : Type u} {a : α} [instBEq : BEq α] {b : α} : Prop
end
```

The following shows a typical use of `variable` to factor out definition arguments:

```lean
variable (Src : Type)

structure Logger where
  trace : List (Src × String)
#check Logger
-- Logger (Src : Type) : Type

namespace Logger
  -- switch `Src : Type` to be implicit until the `end Logger`
  variable {Src}

  def empty : Logger Src where
    trace := []
  #check empty
  -- Logger.empty {Src : Type} : Logger Src

  variable (log : Logger Src)

  def len :=
    log.trace.length
  #check len
  -- Logger.len {Src : Type} (log : Logger Src) : Nat

  variable (src : Src) [BEq Src]

  -- at this point all of `log`, `src`, `Src` and the `BEq` instance can all become arguments

  def filterSrc :=
    log.trace.filterMap
      fun (src', str') => if src' == src then some str' else none
  #check filterSrc
  -- Logger.filterSrc {Src : Type} (log : Logger Src) (src : Src) [inst✝ : BEq Src] : List String

  def lenSrc :=
    log.filterSrc src |>.length
  #check lenSrc
  -- Logger.lenSrc {Src : Type} (log : Logger Src) (src : Src) [inst✝ : BEq Src] : Nat
end Logger
```

The following example demonstrates availability of variables in proofs:
```lean
variable
  {α : Type}    -- available in the proof as indirectly mentioned through `a`
  [ToString α]  -- available in the proof as `α` is included
  (a : α)       -- available in the proof as mentioned in the header
  {β : Type}    -- not available in the proof
  [ToString β]  -- not available in the proof

theorem ex : a = a := rfl
```
After elaboration of the proof, the following warning will be generated to highlight the unused
hypothesis:
```lean
included section variable '[ToString α]' is not used in 'ex', consider excluding it
```
In such cases, the offending variable declaration should be moved down or into a section so that
only theorems that do depend on it follow it until the end of the section.

## variable?
Defined in: `Mathlib.Command.Variable.variable?`

The `variable?` command has the same syntax as `variable`, but it will auto-insert
missing instance arguments wherever they are needed.
It does not add variables that can already be deduced from others in the current context.
By default the command checks that variables aren't implied by earlier ones, but it does *not*
check that earlier variables aren't implied by later ones.
Unlike `variable`, the `variable?` command does not support changing variable binder types.

The `variable?` command will give a suggestion to replace itself with a command of the form
`variable? ...binders... => ...binders...`.  The binders after the `=>` are the completed
list of binders. When this `=>` clause is present, the command verifies that the expanded
binders match the post-`=>` binders.  The purpose of this is to help keep code that uses
`variable?` resilient against changes to the typeclass hierarchy, at least in the sense
that this additional information can be used to debug issues that might arise.
One can also replace `variable? ...binders... =>` with `variable`.

The core algorithm is to try elaborating binders one at a time, and whenever there is a
typeclass instance inference failure, it synthesizes binder syntax for it and adds it to
the list of binders and tries again, recursively. There are no guarantees that this
process gives the "correct" list of binders.

Structures tagged with the `variable_alias` attribute can serve as aliases for a collection
of typeclasses. For example, given

```
@[variable_alias]
structure VectorSpace (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
```

then `variable? [VectorSpace k V]` is
equivalent to `variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]`, assuming
that there are no pre-existing instances on `k` and `V`.
Note that this is not a simple replacement: it only adds instances not inferable
from others in the current scope.

A word of warning: the core algorithm depends on pretty printing, so if terms that appear
in binders do not round trip, this algorithm can fail. That said, it has some support
for quantified binders such as `[∀ i, F i]`.

## variables
Defined in: `Mathlib.Tactic.variables`

Syntax for the `variables` command: this command is just a stub,
and merely warns that it has been renamed to `variable` in Lean 4.

## whatsnew
Defined in: `Mathlib.WhatsNew.oldStx`

`#whats_new in` executes the following command and then prints the
declarations that were added to the environment.

## with_weak_namespace
Defined in: `Lean.Parser.Command.withWeakNamespace`

`with_weak_namespace <id> <cmd>` changes the current namespace to `<id>` for the duration of
executing command `<cmd>`, without causing scoped things to go out of scope.

This is in contrast to `namespace <id>` which pushes a new scope and deactivates scoped entries
from the previous namespace. `with_weak_namespace` modifies the existing scope's namespace,
so scoped extensions remain active.

This is primarily useful for defining syntax extensions that should be scoped to a different
namespace than the current one.

## with_weak_namespace
Defined in: `Lean.Elab.Command.commandWith_weak_namespace__`

Changes the current namespace without causing scoped things to go out of scope

