# Attributes

Mathlib version: `c61cf71fac680970b165e18363185f4153f8ee0b`

## PolyInferBaseAttr
 adds a polynomial extension that infers the base ring of a polynomial-like type

## Std.Internal.tree_tac
 simp theorems used by internal DTreeMap lemmas

## aesop
 Register a declaration as an Aesop rule.

## aesop_Bound
 simp theorems in the Aesop rule set 'Bound'

## aesop_Bound_proc
 simprocs in the Aesop rule set 'Bound'

## aesop_CStarAlgebra
 simp theorems in the Aesop rule set 'CStarAlgebra'

## aesop_CStarAlgebra_proc
 simprocs in the Aesop rule set 'CStarAlgebra'

## aesop_CategoryTheory
 simp theorems in the Aesop rule set 'CategoryTheory'

## aesop_CategoryTheory_proc
 simprocs in the Aesop rule set 'CategoryTheory'

## aesop_Continuous
 simp theorems in the Aesop rule set 'Continuous'

## aesop_Continuous_proc
 simprocs in the Aesop rule set 'Continuous'

## aesop_IsMultiplicative
 simp theorems in the Aesop rule set 'IsMultiplicative'

## aesop_IsMultiplicative_proc
 simprocs in the Aesop rule set 'IsMultiplicative'

## aesop_Matroid
 simp theorems in the Aesop rule set 'Matroid'

## aesop_Matroid_proc
 simprocs in the Aesop rule set 'Matroid'

## aesop_Measurable
 simp theorems in the Aesop rule set 'Measurable'

## aesop_Measurable_proc
 simprocs in the Aesop rule set 'Measurable'

## aesop_Restrict
 simp theorems in the Aesop rule set 'Restrict'

## aesop_Restrict_proc
 simprocs in the Aesop rule set 'Restrict'

## aesop_SetLike
 simp theorems in the Aesop rule set 'SetLike'

## aesop_SetLike!
 simp theorems in the Aesop rule set 'SetLike!'

## aesop_SetLike!_proc
 simprocs in the Aesop rule set 'SetLike!'

## aesop_SetLike_proc
 simprocs in the Aesop rule set 'SetLike'

## aesop_SimpleGraph
 simp theorems in the Aesop rule set 'SimpleGraph'

## aesop_SimpleGraph_proc
 simprocs in the Aesop rule set 'SimpleGraph'

## aesop_Sym2
 simp theorems in the Aesop rule set 'Sym2'

## aesop_Sym2_proc
 simprocs in the Aesop rule set 'Sym2'

## aesop_builtin
 simp theorems in the Aesop rule set 'builtin'

## aesop_builtin_proc
 simprocs in the Aesop rule set 'builtin'

## aesop_default
 simp theorems in the Aesop rule set 'default'

## aesop_default_proc
 simprocs in the Aesop rule set 'default'

## aesop_finiteness
 simp theorems in the Aesop rule set 'finiteness'

## aesop_finiteness_proc
 simprocs in the Aesop rule set 'finiteness'

## algebraize
 Tag that lets the `algebraize` tactic know which `Algebra` property corresponds to this `RingHom`
property.
A user attribute that is used to tag `RingHom` properties that can be converted to `Algebra`
properties. Using an (optional) parameter, it will also generate a `Name` of a declaration which
will help the `algebraize` tactic access the corresponding `Algebra` property.

There are two cases for what declaration corresponding to this `Name` can be.

1. An inductive type (i.e. the `Algebra` property itself), in this case it is assumed that the
   `RingHom` and the `Algebra` property are definitionally the same, and the tactic will construct
   the `Algebra` property by giving the `RingHom` property as a term.
2. A lemma (or constructor) proving the `Algebra` property from the `RingHom` property. In this case
   it is assumed that the `RingHom` property is the final argument, and that no other explicit
   argument is needed. The tactic then constructs the `Algebra` property by applying the lemma or
   constructor.

Finally, if no argument is provided to the `algebraize` attribute, it is assumed that the tagged
declaration has name `RingHom.Property` and that the corresponding `Algebra` property has name
`Algebra.Property`. The attribute then returns `Algebra.Property` (so assume case 1 above).

## aliasIn
 create alias in another namespace
Adds an alias of this declaration in a different namespace.
Example:
```lean
@[alias_in Foo.Bar] def A.B.C.d := ...
```
behaves like
```
alias A.Foo.Bar.d := A.B.C.d
```
You can see the name of the alias by mousing over the name argument of `alias_in`.

We replace the rightmost/innermost namespaces, but always leave the final part of the name intact.
By default, `alias_in` assumes that we want to replace the same number of namespaces from the
original name as given in the new namespace. You can override this by adding a number at the end
```
@[alias_in Foo.Bar 3] def A.B.C.d := ...
```
behaves like
```
alias Foo.Bar.d := A.B.C.d
```

## allow_numeric_proj
 Allow numeric projections of the tagged structure type to appear in syntax.
Structures `Foo` tagged with `@[allow_numeric_proj]` are exempt from the `numericProjections`
linter, and thus their projections are allowed to appear as numeric projections in syntax. E.g., if
`foo : Foo`, the linter will not warn on `foo.2`.

## always_inline
 mark definition to be always inlined
Changes the inlining behavior. This attribute comes in several variants:
- `@[inline]`: marks the definition to be inlined when it is appropriate.
- `@[inline_if_reduce]`: marks the definition to be inlined if an application of it after inlining
  and applying reduction isn't a `match` expression. This attribute can be used for inlining
  structurally recursive functions.
- `@[noinline]`: marks the definition to never be inlined.
- `@[always_inline]`: marks the definition to always be inlined.
- `@[macro_inline]`: marks the definition to always be inlined at the beginning of compilation.
  This makes it possible to define functions that evaluate some of their parameters lazily.
  Example:
  ```
  @[macro_inline]
  def test (x y : Nat) : Nat :=
    if x = 42 then x else y

  #eval test 42 (2^1000000000000) -- doesn't compute 2^1000000000000
  ```
  Only non-recursive functions may be marked `@[macro_inline]`.

## app_unexpander
 Register an unexpander for applications of a given constant.
Registers an unexpander for applications of a given constant.

`@[app_unexpander c]` registers a `Lean.PrettyPrinter.Unexpander` for applications of the constant
`c`. The unexpander is passed the result of pre-pretty printing the application *without*
implicitly passed arguments. If `pp.explicit` is set to true or `pp.notation` is set to false,
it will not be called at all.

Unexpanders work as an alternative for delaborators (`@[app_delab]`) that can be used without
special imports. This however also makes them much less capable since they can only transform
syntax and don't have access to the expression tree.

## attr_parser
 parser

## backward_defeq
 mark theorem as a definitional equality under the permissive pre-stricter-inference rules, used by `dsimp` when `set_option backward.defeqAttrib.useBackward true`
Marks a theorem as a definitional equality under the permissive transparency rules that
predated the stricter `@[defeq]` inference (i.e. an equality that holds at `.default` or
`.all` transparency, but possibly not at `.instances` transparency as required by `dsimp`).

Such theorems are inferred automatically by `inferDefEqAttr`: any theorem that the old
`:= rfl` inference would have accepted is tagged `@[backward_defeq]`, and additionally
tagged `@[defeq]` when it also passes the stricter check at instance transparency.

`dsimp` ignores `@[backward_defeq]` theorems by default. Setting
`set_option backward.defeqAttrib.useBackward true` (typically scoped to a single proof
with `set_option ... in`) makes `dsimp` treat them like `@[defeq]` theorems, which
provides a local backwards-compatibility escape hatch for proofs broken by the stricter
inference.

## bareiss_ext
 adds a computation model to the Bareiss elimination

## basifyElim
 an eliminator that `basify` uses to case split a value of a registered type

## basifyOp
 an operation of a registered type that `basify` looks inside of

## basify_simp
 The simp set `basify` runs, after each case split and once at the end: the lemmas that clear
away the degenerate branches, where some atom is `⊤` or `⊥`, and those that translate a proposition
down, such as `↑a ≤ ↑b ↔ a ≤ b`. Lemmas tagged `@[basify_op]` are added here as well.
The simp set `basify` runs, after each case split and once at the end: the lemmas that clear
away the degenerate branches, where some atom is `⊤` or `⊥`, and those that translate a proposition
down, such as `↑a ≤ ↑b ↔ a ≤ b`. Lemmas tagged `@[basify_op]` are added here as well.

## basify_simp_proc
 simproc set for basify_simp_proc
Simplification procedure

## bitvec_to_nat
 simp lemmas converting `BitVec` goals to `Nat` goals

## bool_to_prop
 simp lemmas converting boolean expressions in terms of `decide` into propositional statements

## bound
 Register a theorem as an apply rule for the `bound` tactic.
Register a lemma as an `apply` rule for the `bound` tactic.

A lemma is appropriate for `bound` if it proves an inequality using structurally simpler
inequalities, "recursing" on the structure of the expressions involved, assuming positivity or
nonnegativity where useful. Examples include
1. `gcongr`-like inequalities over `<` and `≤` such as `f x ≤ f y` where `f` is monotone (note that
   `gcongr` supports other relations).
2. `mul_le_mul` which proves `a * b ≤ c * d` from `a ≤ c ∧ b ≤ d ∧ 0 ≤ b ∧ 0 ≤ c`
3. Positivity or nonnegativity inequalities such as `sub_nonneg`: `a ≤ b → 0 ≤ b - a`
4. Inequalities involving `1` such as `one_le_div` or `Real.one_le_exp`
5. Disjunctions where the natural recursion branches, such as `a ^ n ≤ a ^ m` when the inequality
   for `n,m` depends on whether `1 ≤ a ∨ a ≤ 1`.

Each `@[bound]` lemma is assigned a score based on the number and complexity of its hypotheses,
and the `aesop` implementation chooses lemmas with lower scores first:
1. Inequality hypotheses involving `0` add 1 to the score.
2. General inequalities add `10`.
3. Disjunctions `a ∨ b` add `100` plus the sum of the scores of `a` and `b`.

The functionality of `bound` overlaps with `positivity` and `gcongr`, but can jump back and forth
between `0 ≤ x` and `x ≤ y`-type inequalities.  For example, `bound` proves
  `0 ≤ c → b ≤ a → 0 ≤ a * c - b * c`
by turning the goal into `b * c ≤ a * c`, then using `mul_le_mul_of_nonneg_right`.  `bound` also
uses specialized lemmas for goals of the form `1 ≤ x, 1 < x, x ≤ 1, x < 1`.

See also `@[bound_forward]` which marks a lemma as a forward rule for `bound`: these lemmas are
applied to hypotheses to extract inequalities (e.g. `HasPowerSeriesOnBall.r_pos`).

## builtin_attr_parser
 Builtin parser

## builtin_category_parenthesizer
 (builtin) Register a parenthesizer for a syntax category.
Registers a parenthesizer for a syntax category.

`@[category_parenthesizer cat]` registers a declaration of type
`Lean.PrettyPrinter.CategoryParenthesizer` for the syntax category `cat`, which is used when
parenthesizing occurrences of `cat:prec` (`categoryParser cat prec`). Implementations should call
`maybeParenthesize` with the precedence and `cat`. If no category parenthesizer is registered, the
category will never be parenthesized, but still traversed for parenthesizing nested categories.

## builtin_code_action_provider
 (builtin) Use to decorate methods for suggesting code actions. This is a low-level interface for making code actions.

## builtin_command_code_action
 Declare a new builtin command code action, to appear in the code actions on commands

## builtin_command_elab
 (builtin) command elaborator
Registers a command elaborator for the given syntax node kind.

A command elaborator should have type `Lean.Elab.Command.CommandElab` (which is
`Lean.Syntax → Lean.Elab.Term.CommandElabM Unit`), i.e. should take syntax of the given syntax
node kind as a parameter and perform an action.

The `elab_rules` and `elab` commands should usually be preferred over using this attribute
directly.

## builtin_command_parser
 Builtin parser

## builtin_deferred_doc_check
 Registers a builtin `DeferredCheckHandler` for deferred docstring checks whose data has the named type.

## builtin_delab
 (builtin) Register a delaborator
Registers a delaborator.

`@[delab k]` registers a declaration of type `Lean.PrettyPrinter.Delaborator.Delab` for the
`Lean.Expr` constructor `k`. Multiple delaborators for a single constructor are tried in turn until
the first success. If the term to be delaborated is an application of a constant `c`, elaborators
for `app.c` are tried first; this is also done for `Expr.const`s ("nullary applications") to reduce
special casing. If the term is an `Expr.mdata` with a single key `k`, `mdata.k` is tried first.

## builtin_doElem_control_info
 (builtin) control info inference elaborator
Registers a `ControlInfo` inference handler for the given `doElem` syntax node kind.

A handler should have type `ControlInfoHandler` (i.e. `DoElem → TermElabM ControlInfo`).
For pure handlers, use `fun stx => return ControlInfo.pure`.

## builtin_doElem_elab
 (builtin) do element elaborator
Registers a `do` element elaborator for the given syntax node kind.

A `do` element elaborator should have type `DoElab` (which is
`Lean.Syntax → DoElemCont → DoElabM Expr`), i.e. should take syntax of the given syntax node kind
and a `DoElemCont` as parameters and produce an expression.

When elaborating a `do` block `do e; rest`, the elaborator for `e` is invoked with the syntax of `e`
and the `DoElemCont` representing `rest`.

The `elab_rules` and `elab` commands should usually be preferred over using this attribute
directly.

## builtin_doElem_parser
 Builtin parser

## builtin_doc
 make the docs and location of this declaration available as a builtin
Makes the documentation and location of a declaration available as a builtin.

This allows the documentation of core Lean features to be visible without importing the file they
are defined in. This is only useful during bootstrapping and should not be used outside of
the Lean source code.

## builtin_doc_block_md
 builtin Markdown renderer for a docstring block element

## builtin_doc_code_block
 docstring code block expander

## builtin_doc_code_block_suggestions
 builtin docstring code block suggestion provider

## builtin_doc_code_suggestions
 docstring code element suggestion provider

## builtin_doc_command
 builtin docstring command expander

## builtin_doc_directive
 docstring directive expander

## builtin_doc_inline_md
 builtin Markdown renderer for a docstring inline element

## builtin_doc_role
 docstring role expander

## builtin_env_linter
 Use this declaration as a linting test in `lake builtin-lint`

## builtin_formatter
 (builtin) Register a formatter for a parser.
Registers a formatter for a parser.

`@[formatter k]` registers a declaration of type `Lean.PrettyPrinter.Formatter` to be used for
formatting syntax of kind `k`.

## builtin_grind_tactic
 (builtin) grind elaborator

## builtin_incremental
 (builtin) Marks an elaborator (tactic or command, currently) as supporting incremental elaboration. For unmarked elaborators, the corresponding snapshot bundle field in the elaboration context is unset so as to prevent accidental, incorrect reuse.
Marks an elaborator (tactic or command, currently) as supporting incremental elaboration.

For unmarked elaborators, the corresponding snapshot bundle field in the elaboration context is
unset so as to prevent accidental, incorrect reuse.

## builtin_inductive_elab
 (builtin) Register an elaborator for inductive types
Registers an inductive type elaborator for the given syntax node kind.

Commands registered using this attribute are allowed to be used together in mutual blocks with
other inductive type commands. This attribute is mostly used internally for `inductive` and
`structure`.

An inductive type elaborator should have type `Lean.Elab.Command.InductiveElabDescr`.

## builtin_init
 initialization procedure for global references
Registers a builtin initialization procedure.

This attribute is used internally to define builtin initialization procedures for bootstrapping and
should not be used otherwise.

## builtin_level_parser
 Builtin parser

## builtin_macro
 (builtin) macro elaborator
Registers a macro expander for a given syntax node kind.

A macro expander should have type `Lean.Macro` (which is `Lean.Syntax → Lean.MacroM Lean.Syntax`),
i.e. should take syntax of the given syntax node kind as a parameter and produce different syntax
in the same syntax category.

The `macro_rules` and `macro` commands should usually be preferred over using this attribute
directly.

## builtin_missing_docs_handler
 (builtin) adds a syntax traversal for the missing docs linter

## builtin_parenthesizer
 (builtin) Register a parenthesizer for a parser.
Registers a parenthesizer for a parser.

`@[parenthesizer k]` registers a declaration of type `Lean.PrettyPrinter.Parenthesizer` to be used
for parenthesizing syntax of kind `k`.

## builtin_prec_parser
 Builtin parser

## builtin_prio_parser
 Builtin parser

## builtin_quot_precheck
 (builtin) Register a double backtick syntax quotation pre-check.
Registers a double backtick syntax quotation pre-check.

`@[quot_precheck k]` registers a declaration of type `Lean.Elab.Term.Quotation.Precheck` for the
syntax node kind `k`. It should implement eager name analysis on the passed syntax by throwing an
exception on unbound identifiers, and calling `precheck` recursively on nested terms, potentially
with an extended local context (`withNewLocal`). Macros without registered precheck hook are
unfolded, and identifier-less syntax is ultimately assumed to be well-formed.

## builtin_structInstFieldDecl_parser
 Builtin parser

## builtin_sym_discharger
 (builtin) sym_discharger elaborator

## builtin_sym_dsimproc
 (builtin) sym_dsimproc elaborator

## builtin_sym_simproc
 (builtin) sym_simproc elaborator

## builtin_syntax_parser
 Builtin parser

## builtin_tactic
 (builtin) tactic elaborator
Registers a tactic elaborator for the given syntax node kind.

A tactic elaborator should have type `Lean.Elab.Tactic.Tactic` (which is
`Lean.Syntax → Lean.Elab.Tactic.TacticM Unit`), i.e. should take syntax of the given syntax
node kind as a parameter and alter the tactic state.

The `elab_rules` and `elab` commands should usually be preferred over using this attribute
directly.

## builtin_tactic_parser
 Builtin parser

## builtin_term_elab
 (builtin) term elaborator
Registers a term elaborator for the given syntax node kind.

A term elaborator should have type `Lean.Elab.Term.TermElab` (which is
`Lean.Syntax → Option Lean.Expr → Lean.Elab.Term.TermElabM Lean.Expr`), i.e. should take syntax of
the given syntax node kind and an optional expected type as parameters and produce an expression.

The `elab_rules` and `elab` commands should usually be preferred over using this attribute
directly.

## builtin_term_parser
 Builtin parser

## builtin_try_tactic
 (builtin) try_tactic elaborator

## builtin_unused_variables_ignore_fn
 (builtin) Marks a function of type `Lean.Linter.IgnoreFunction` for suppressing unused variable warnings
Adds the `@[{builtin_}unused_variables_ignore_fn]` attribute, which is applied
to declarations of type `IgnoreFunction` for use by the unused variables linter.

## builtin_widget_module
 (builtin) Registers a widget module. Its type must implement Lean.Widget.ToModule.
Registers a widget module. Its type must implement `Lean.Widget.ToModule`.

## bv_normalize
 simp theorems used by bv_normalize

## cases_eliminator
 custom `casesOn`-like eliminator for the `cases` tactic
Registers a custom eliminator for the `cases` tactic.

Whenever the types of the targets in an `cases` call matches a custom eliminator, it is used
instead of the `casesOn` eliminator. This can be useful for redefining the default eliminator to a
more useful one.

Example:
```lean example
structure Three where
  val : Fin 3

example (x : Three) (p : Three → Prop) : p x := by
  cases x
  -- val : Fin 3 ⊢ p ⟨val⟩

@[cases_eliminator, elab_as_elim]
def Three.myRec {motive : Three → Sort u}
    (zero : motive ⟨0⟩) (one : motive ⟨1⟩) (two : motive ⟨2⟩) :
    ∀ x, motive x
  | ⟨0⟩ => zero | ⟨1⟩ => one | ⟨2⟩ => two

example (x : Three) (p : Three → Prop) : p x := by
  cases x
  -- ⊢ p ⟨0⟩
  -- ⊢ p ⟨1⟩
  -- ⊢ p ⟨2⟩
```

`@[induction_eliminator]` works similarly for the `induction` tactic.

## cat_nf
 The `cat_nf` simp set records normal forms in category theory.

Definitional unfolding theorems for functors, natural transformations and other categorical
structures usually belong to this simp set.

The standard practices for normalizing expressions in category theory are
- Compositions are right-associated, i.e. `f ≫ g ≫ h` is the normal form of `(f ≫ g) ≫ h`.
- Identities are removed: `𝟙 _ ≫ f` and `f ≫ 𝟙 _` both normalize to `f`.
- Functor-like behaviors are applied. For instance, functorial projections are applied,
  which means that eg `φ.app x ≫ ψ.app x` is the normal form of `(φ ≫ ψ).app x`.

To keep this simp set confluent and predictable, please do not tag commutative diagrams with
`cat_nf`: instances of `NatTrans.naturality` should not be tagged. Similarly,
`CommaMorphism.w` should not be tagged.
The `cat_nf` simp set records normal forms in category theory.

Definitional unfolding theorems for functors, natural transformations and other categorical
structures usually belong to this simp set.

The standard practices for normalizing expressions in category theory are
- Compositions are right-associated, i.e. `f ≫ g ≫ h` is the normal form of `(f ≫ g) ≫ h`.
- Identities are removed: `𝟙 _ ≫ f` and `f ≫ 𝟙 _` both normalize to `f`.
- Functor-like behaviors are applied. For instance, functorial projections are applied,
  which means that eg `φ.app x ≫ ψ.app x` is the normal form of `(φ ≫ ψ).app x`.

To keep this simp set confluent and predictable, please do not tag commutative diagrams with
`cat_nf`: instances of `NatTrans.naturality` should not be tagged. Similarly,
`CommaMorphism.w` should not be tagged.

## cat_nf_proc
 simproc set for cat_nf_proc
Simplification procedure

## category_parenthesizer
 Register a parenthesizer for a syntax category.
Registers a parenthesizer for a syntax category.

`@[category_parenthesizer cat]` registers a declaration of type
`Lean.PrettyPrinter.CategoryParenthesizer` for the syntax category `cat`, which is used when
parenthesizing occurrences of `cat:prec` (`categoryParser cat prec`). Implementations should call
`maybeParenthesize` with the precedence and `cat`. If no category parenthesizer is registered, the
category will never be parenthesized, but still traversed for parenthesizing nested categories.

## cbvSimprocAttr
 Cbv simplification procedure

## cbvSimprocBuiltinAttr
 Builtin cbv simplification procedure

## cbv_eval
 Register a theorem as a rewrite rule for `cbv` evaluation of a given definition.

## cbv_opaque
 Mark declarations that should not be unfolded by the `cbv` tactic

## class
 type class
Registers an inductive type or structure as a type class. Using `class` or `class inductive` is
generally preferred over using `@[class] structure` or `@[class] inductive` directly.

## closedness
 The `[closedness]` attribute is used to annotate declarations.When applied to an equational theorem, `[closedness =]`, `[closedness =_]`, or `[closedness _=_]`will mark the theorem for use in heuristic instantiations by the `closedness` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[closedness =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[closedness ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[closedness →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[closedness]` by itself will effectively try `[closedness ←]` (if the conclusion is sufficient for instantiation) and then `[closedness →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[closedness =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.
The `closedness` attribute is a custom grind-set specialized to prove that sets are closed.
It is called by the `closedness` tactic.

## closedness!
 The `[closedness!]` attribute is used to annotate declarations, but selecting minimal indexable subterms.When applied to an equational theorem, `[closedness =]`, `[closedness =_]`, or `[closedness _=_]`will mark the theorem for use in heuristic instantiations by the `closedness` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[closedness =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[closedness ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[closedness →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[closedness]` by itself will effectively try `[closedness ←]` (if the conclusion is sufficient for instantiation) and then `[closedness →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[closedness =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.
The `closedness` attribute is a custom grind-set specialized to prove that sets are closed.
It is called by the `closedness` tactic.

## closedness!?
 The `[closedness!?]` attribute is identical to the `[closedness!]` attribute, but displays inferred pattern information.When applied to an equational theorem, `[closedness =]`, `[closedness =_]`, or `[closedness _=_]`will mark the theorem for use in heuristic instantiations by the `closedness` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[closedness =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[closedness ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[closedness →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[closedness]` by itself will effectively try `[closedness ←]` (if the conclusion is sufficient for instantiation) and then `[closedness →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[closedness =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.
The `closedness` attribute is a custom grind-set specialized to prove that sets are closed.
It is called by the `closedness` tactic.

## closedness?
 The `[closedness?]` attribute is identical to the `[closedness]` attribute, but displays inferred pattern information.When applied to an equational theorem, `[closedness =]`, `[closedness =_]`, or `[closedness _=_]`will mark the theorem for use in heuristic instantiations by the `closedness` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[closedness =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[closedness ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[closedness →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[closedness]` by itself will effectively try `[closedness ←]` (if the conclusion is sufficient for instantiation) and then `[closedness →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[closedness =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.
The `closedness` attribute is a custom grind-set specialized to prove that sets are closed.
It is called by the `closedness` tactic.

## coassoc_simps
 `coassoc_simps` is a simp set useful to prove tautologies on coalgebras.

The general algorithm it follows is to push the associators `TensorProduct.assoc` and
commutators `TensorProduct.comm` inwards (to the right) until they cancel against
co-multiplications.

The simp set makes the following choice of normal form

* It regards `TensorProduct.map`, `TensorProduct.assoc`, `TensorProduct.comm` as the primitive
  constructions and rewrites everything else such as `lTensor`, `leftComm` using them.
* It rewrites both sides into a right associated composition of linear maps.
  In particular `LinearMap.comp_assoc` and `LinearEquiv.coe_trans` are tagged.
* It rewrites `(f₂ ⊗ g₂) ∘ (f₁ ⊗ g₁)` into `(f₂ ∘ f₁) ⊗ (g₂ ∘ g₁)`.

## Notes

* It is not confluent with `(ε ⊗ₘ id) ∘ₗ δ = λ⁻¹`.
  It is often useful to `trans` (or `calc`) with a term containing
  `(ε ⊗ₘ _) ∘ₗ δ` or `(_ ⊗ₘ ε) ∘ₗ δ`,
  and use one of `map_counit_comp_comul_left` `map_counit_comp_comul_right`
  `map_counit_comp_comul_left_assoc` `map_counit_comp_comul_right_assoc` to continue.

* Some lemmas (e.g. `lid_comp_map : λ ∘ₗ (f ⊗ₘ g) = g ∘ₗ λ ∘ₗ (f ⊗ₘ id)`) loops when tagged as simp,
  so we wrap it inside a rudimentary simproc that only fires when `g ≠ id`.
`coassoc_simps` is a simp set useful to prove tautologies on coalgebras.

The general algorithm it follows is to push the associators `TensorProduct.assoc` and
commutators `TensorProduct.comm` inwards (to the right) until they cancel against
co-multiplications.

The simp set makes the following choice of normal form

* It regards `TensorProduct.map`, `TensorProduct.assoc`, `TensorProduct.comm` as the primitive
  constructions and rewrites everything else such as `lTensor`, `leftComm` using them.
* It rewrites both sides into a right associated composition of linear maps.
  In particular `LinearMap.comp_assoc` and `LinearEquiv.coe_trans` are tagged.
* It rewrites `(f₂ ⊗ g₂) ∘ (f₁ ⊗ g₁)` into `(f₂ ∘ f₁) ⊗ (g₂ ∘ g₁)`.

## Notes

* It is not confluent with `(ε ⊗ₘ id) ∘ₗ δ = λ⁻¹`.
  It is often useful to `trans` (or `calc`) with a term containing
  `(ε ⊗ₘ _) ∘ₗ δ` or `(_ ⊗ₘ ε) ∘ₗ δ`,
  and use one of `map_counit_comp_comul_left` `map_counit_comp_comul_right`
  `map_counit_comp_comul_left_assoc` `map_counit_comp_comul_right_assoc` to continue.

* Some lemmas (e.g. `lid_comp_map : λ ∘ₗ (f ⊗ₘ g) = g ∘ₗ λ ∘ₗ (f ⊗ₘ id)`) loops when tagged as simp,
  so we wrap it inside a rudimentary simproc that only fires when `g ≠ id`.

## coassoc_simps_proc
 simproc set for coassoc_simps_proc
Simplification procedure

## code_action_provider
 Use to decorate methods for suggesting code actions. This is a low-level interface for making code actions.

## coe
 Adds a definition as a coercion

## coe_decl
 auxiliary definition used to implement coercion (unfolded during elaboration)
Tags declarations to be unfolded during coercion elaboration.

This is mostly used to hide coercion implementation details and show the coerced result instead of
an application of auxiliary definitions (e.g. `CoeT.coe`, `Coe.coe`). This attribute only works on
reducible functions and instance projections.

## combinator_formatter
 Register a formatter for a parser combinator

## combinator_parenthesizer
 Register a parenthesizer for a parser combinator.

## command_code_action
 Declare a new command code action, to appear in the code actions on commands

## command_elab
 command elaborator
Registers a command elaborator for the given syntax node kind.

A command elaborator should have type `Lean.Elab.Command.CommandElab` (which is
`Lean.Syntax → Lean.Elab.Term.CommandElabM Unit`), i.e. should take syntax of the given syntax
node kind as a parameter and perform an action.

The `elab_rules` and `elab` commands should usually be preferred over using this attribute
directly.

## command_parser
 parser

## compactness
 The `[compactness]` attribute is used to annotate declarations.When applied to an equational theorem, `[compactness =]`, `[compactness =_]`, or `[compactness _=_]`will mark the theorem for use in heuristic instantiations by the `compactness` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[compactness =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[compactness ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[compactness →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[compactness]` by itself will effectively try `[compactness ←]` (if the conclusion is sufficient for instantiation) and then `[compactness →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[compactness =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.
The `compactness` attribute is a custom grind-set specialized to prove that sets are compact.
It is called by the `compactness` tactic.

## compactness!
 The `[compactness!]` attribute is used to annotate declarations, but selecting minimal indexable subterms.When applied to an equational theorem, `[compactness =]`, `[compactness =_]`, or `[compactness _=_]`will mark the theorem for use in heuristic instantiations by the `compactness` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[compactness =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[compactness ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[compactness →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[compactness]` by itself will effectively try `[compactness ←]` (if the conclusion is sufficient for instantiation) and then `[compactness →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[compactness =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.
The `compactness` attribute is a custom grind-set specialized to prove that sets are compact.
It is called by the `compactness` tactic.

## compactness!?
 The `[compactness!?]` attribute is identical to the `[compactness!]` attribute, but displays inferred pattern information.When applied to an equational theorem, `[compactness =]`, `[compactness =_]`, or `[compactness _=_]`will mark the theorem for use in heuristic instantiations by the `compactness` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[compactness =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[compactness ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[compactness →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[compactness]` by itself will effectively try `[compactness ←]` (if the conclusion is sufficient for instantiation) and then `[compactness →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[compactness =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.
The `compactness` attribute is a custom grind-set specialized to prove that sets are compact.
It is called by the `compactness` tactic.

## compactness?
 The `[compactness?]` attribute is identical to the `[compactness]` attribute, but displays inferred pattern information.When applied to an equational theorem, `[compactness =]`, `[compactness =_]`, or `[compactness _=_]`will mark the theorem for use in heuristic instantiations by the `compactness` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[compactness =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[compactness ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[compactness →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[compactness]` by itself will effectively try `[compactness ←]` (if the conclusion is sufficient for instantiation) and then `[compactness →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[compactness =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.
The `compactness` attribute is a custom grind-set specialized to prove that sets are compact.
It is called by the `compactness` tactic.

## computed_field
 Marks a function as a computed field of an inductive
Marks a function as a computed field of an inductive.

Computed fields are specified in the with-block of an inductive type declaration. They can be used
to allow certain values to be computed only once at the time of construction and then later be
accessed immediately.

Example:
```lean
inductive NatList where
  | nil
  | cons : Nat → NatList → NatList
with
  @[computed_field] sum : NatList → Nat
  | .nil => 0
  | .cons x l => x + l.sum
  @[computed_field] length : NatList → Nat
  | .nil => 0
  | .cons _ l => l.length + 1
```

## congr
 congruence theorem
Registers `simp` congruence lemmas.

A `simp` congruence lemma should prove the equality of two applications of the same function from
the equality of the individual arguments. They are used by `simp` to visit subexpressions of an
application where the default congruence algorithm fails. This is particularly important for
functions where some parameters depend on previous parameters.

Congruence lemmas should have an equality for every parameter, possibly bounded by foralls, with
the right hand side being an application of a parameter on the right-hand side. When applying
congruence theorems, `simp` will first infer parameters from the right-hand side, then try to
simplify each left-hand side of the parameter equalities and finally infer the right-hand side
parameters from the result.

Example:
```lean
def Option.pbind (o : Option α) (f : (a : α) → o = some a → Option β) : Option β := ...

@[congr]
theorem Option.pbind_congr
    {o o' : Option α} (ho : o = o') -- equality for first parameter
    {f : (a : α) → o = some a → Option β} {f' : (a : α) → o' = some a → Option β}
    (hf : ∀ (a : α) (h : _), f a (ho.trans h) = f' a h) : -- equality for second parameter
    o.pbind f = o'.pbind f' := -- conclusion: equality of the whole application
  ...
```

## cpass
 compiler passes for the code generator

## csimp
 simplification theorem for the compiler
Tags compiler simplification theorems, which allow one value to be replaced by another equal value
in compiled code. This is typically used to replace a slow function whose definition is convenient
in proofs with a faster equivalent or to make noncomputable functions computable. In particular,
many operations on lists and arrays are replaced by tail-recursive equivalents.

A compiler simplification theorem cannot take any parameters and must prove a statement `@f = @g`
where `f` and `g` may be arbitrary constants. In functions defined after the theorem tagged
`@[csimp]`, any occurrence of `f` is replaced with `g` in compiled code, but not in the type
theory. In this sense, `@[csimp]` is a safer alternative to `@[implemented_by]`.

However it is still possible to register unsound `@[csimp]` lemmas by using `unsafe` or unsound
axioms (like `sorryAx`).

## default_instance
 type class default instance

## defeq
 mark theorem as a definitional equality, to be used by `dsimp`
Marks the theorem as a definitional equality that can be used by `dsimp`.

The theorem must be an equality that holds at `.implicit` transparency. A theorem
with a definition that is (syntactically) `:= rfl` is implicitly marked `@[defeq]`
(and also `@[backward_defeq]`, since the latter is a superset); write `:= (rfl)`
instead to suppress this.

The attribute should be given before a `@[simp]` attribute to have effect.

When using the module system, an exported theorem can only be `@[defeq]` if all
definitions that need to be unfolded to prove the theorem are exported and exposed.

Tagging a theorem with `@[defeq]` automatically also tags it with `@[backward_defeq]`,
maintaining the invariant that `@[defeq]` theorems form a subset of `@[backward_defeq]`
theorems.

## deferred_doc_check
 Registers a `DeferredCheckHandler` for deferred docstring checks whose data has the named type.

## delab
 Register a delaborator
Registers a delaborator.

`@[delab k]` registers a declaration of type `Lean.PrettyPrinter.Delaborator.Delab` for the
`Lean.Expr` constructor `k`. Multiple delaborators for a single constructor are tried in turn until
the first success. If the term to be delaborated is an application of a constant `c`, elaborators
for `app.c` are tried first; this is also done for `Expr.const`s ("nullary applications") to reduce
special casing. If the term is an `Expr.mdata` with a single key `k`, `mdata.k` is tried first.

## deprecated
 mark declaration as deprecated

## deprecated_arg
 mark a parameter as deprecated

## dlmfTag
 Apply a DLMF identifier to a declaration.

## doElem_control_info
 control info inference elaborator
Registers a `ControlInfo` inference handler for the given `doElem` syntax node kind.

A handler should have type `ControlInfoHandler` (i.e. `DoElem → TermElabM ControlInfo`).
For pure handlers, use `fun stx => return ControlInfo.pure`.

## doElem_elab
 do element elaborator
Registers a `do` element elaborator for the given syntax node kind.

A `do` element elaborator should have type `DoElab` (which is
`Lean.Syntax → DoElemCont → DoElabM Expr`), i.e. should take syntax of the given syntax node kind
and a `DoElemCont` as parameters and produce an expression.

When elaborating a `do` block `do e; rest`, the elaborator for `e` is invoked with the syntax of `e`
and the `DoElemCont` representing `rest`.

The `elab_rules` and `elab` commands should usually be preferred over using this attribute
directly.

## doElem_parser
 parser

## doc_block_md
 Markdown renderer for a docstring block element of type `BlockMdRendererOf X`

## doc_code_block
 docstring code block expander

## doc_code_block_suggestions
 docstring code block suggestion provider

## doc_code_suggestions
 docstring code element suggestion provider

## doc_command
 docstring command expander

## doc_directive
 docstring directive expander

## doc_inline_md
 Markdown renderer for a docstring inline element of type `InlineMdRendererOf X`

## doc_role
 docstring role expander

## elab_as_elim
 instructs elaborator that the arguments of the function application should be elaborated as were an eliminator
Instructs the elaborator that applications of this function should be elaborated like an eliminator.

An eliminator is a function that returns an application of a "motive." A motive is a parameter `p`
whose type is of the form `(x₁ : _) → … → (xₙ : _) → Sort _`, i.e., a function that takes in some
number of arguments (referred to as "major premises") and returns a type. The arguments `x₁`
through `xₙ` of the motive can be arbitrary expressions. When elaborating an eliminator application,
Lean first solves for `p` by matching `p x₁ … xₙ` against the expected type, then replacing `xₙ`
through `x₁` (in that order) with variables to obtain the body of `p`. The elaborator will throw an
error if this process fails (i.e., the resulting motive is not type-correct) or if the expected type
cannot be determined.

Eliminator elaboration can be compared to the `induction` tactic: The expected type is used as the
return value of the motive, with occurrences of the major premises replaced with the arguments.
When more arguments are specified than necessary, the remaining arguments are reverted into the
expected type.

The automatically-generated `rec` and `casesOn` functions of inductive types are always elaborated
as eliminators. Any other functions must be tagged with this attribute in order to be elaborated in
this fashion.

Examples:
```lean example
@[elab_as_elim]
def evenOddRec {motive : Nat → Sort u}
    (even : ∀ n, motive (n * 2)) (odd : ∀ n, motive (n * 2 + 1))
    (n : Nat) : motive n := sorry

-- simple usage
example (a : Nat) : (a * a) % 2 = a % 2 :=
  evenOddRec _ _ a
  /-
  1. basic motive is `fun n => (a + 2) % 2 = a % 2`
  2. major premise `a` substituted: `fun n => (n + 2) % 2 = n % 2`
  3. now elaborate the other parameters as usual:
    "even" (first hole): expected type `∀ n, ((n * 2) * (n * 2)) % 2 = (n * 2) % 2`,
    "odd" (second hole): expected type `∀ n, ((n * 2 + 1) * (n * 2 + 1)) % 2 = (n * 2 + 1) % 2`
  -/

-- complex substitution
example (a : Nat) (f : Nat → Nat) : (f a + 1) % 2 ≠ f a :=
  evenOddRec _ _ (f a)
  /-
  Similar to before, except `f a` is substituted: `motive := fun n => (n + 1) % 2 ≠ n`.
  Now the first hole has expected type `∀ n, (n * 2 + 1) % 2 ≠ n * 2`.
  Now the second hole has expected type `∀ n, (n * 2 + 1 + 1) % 2 ≠ n * 2 + 1`.

  Note that while this might appear to work even if the `elab_as_elim` attribute is omitted from
  `evenOddRec`, the inferred motive if one does so (`fun n => (f a + 1) % 2 ≠ n`) is, in fact,
  insufficiently general: the first hole, for example, ends up with expected type
  `∀ (n : Nat), (f a + 1) % 2 ≠ n * 2`, leaving the first `f a` unsubstituted.
  -/

-- more parameters
example (a : Nat) (h : a % 2 = 1) : (a + 1) % 2 = 0 :=
  evenOddRec _ _ a h
  /-
  Before substitution, `a % 2 = 1` is reverted: `motive := fun n => a % 2 = 0 → (a + 1) % 2 = 0`.
  Substitution: `motive := fun n => n % 2 = 1 → (n + 1) % 2 = 0`
  Now the first hole has expected type `∀ n, n * 2 % 2 = 1 → (n * 2) % 2 = 0`.
  Now the second hole has expected type `∀ n, (n * 2 + 1) % 2 = 1 → (n * 2 + 1) % 2 = 0`.
  -/
```

See also `@[induction_eliminator]` and `@[cases_eliminator]` for registering default eliminators.

## elab_without_expected_type
 mark that applications of the given declaration should be elaborated without the expected type
Instructs the elaborator to elaborate applications of the given declaration without an expected
type. This may prevent the elaborator from incorrectly inferring implicit arguments.

## elementwise
 

## enat_to_nat_coe
 A simp set for pushing coercions from `ℕ` to `ℕ∞` in `enat_to_nat`.
A simp set for pushing coercions from `ℕ` to `ℕ∞` in `enat_to_nat`.

## enat_to_nat_coe_proc
 simproc set for enat_to_nat_coe_proc
Simplification procedure

## enat_to_nat_top
 A simp set for simplifying expressions involving `⊤` in `enat_to_nat`.
A simp set for simplifying expressions involving `⊤` in `enat_to_nat`.

## enat_to_nat_top_proc
 simproc set for enat_to_nat_top_proc
Simplification procedure

## env_linter
 Use this declaration as a linting test in #lint

## eqns
 Overrides the equation lemmas for a declaration to the provided list
Similar to `registerParametricAttribute` except that attributes do not
have to be assigned in the same file as the declaration.

## export
 name to be used by code generators
Exports a function under the provided unmangled symbol name. This can be used to refer to Lean
functions from other programming languages like C.

Example:
```lean
@[export lean_color_from_map]
def colorValue (properties : @& Std.HashMap String String) : UInt32 :=
  match properties["color"]? with
  | some "red" => 0xff0000
  | some "green" => 0x00ff00
  | some "blue" => 0x0000ff
  | _ => -1
```
C code:
```c
#include <lean/lean.h>

uint32_t lean_color_from_map(b_lean_obj_arg properties);

void fill_rectangle_from_map(b_lean_obj_arg properties) {
    uint32_t color = lean_color_from_map(properties);
    // ...
}
```

The opposite of this is `@[extern]`, which allows Lean functions to refer to functions from other
programming languages.

## expose
 (module system) Make bodies of definitions available to importing modules.
Makes the bodies of definitions available to importing modules.

This only has an effect if both the module the definition is defined in and the importing module
have the module system enabled.

## expr_presenter
 Register an Expr presenter. It must have the type `ProofWidgets.ExprPresenter`.
Register an Expr presenter. It must have the type `ProofWidgets.ExprPresenter`.

## ext
 Marks a theorem as an extensionality theorem

## extern
 builtin and foreign functions

## field
 Attribute grouping the simprocs associated to the field_simp tactic
Initialize the attribute `field` grouping the simprocs associated to the `field_simp` tactic.

## fin_omega
 A simp set for the `fin_omega` wrapper around `omega`.
A simp set for the `fin_omega` wrapper around `omega`.

## fin_omega_proc
 simproc set for fin_omega_proc
Simplification procedure

## formatter
 Register a formatter for a parser.
Registers a formatter for a parser.

`@[formatter k]` registers a declaration of type `Lean.PrettyPrinter.Formatter` to be used for
formatting syntax of kind `k`.

## frameproc
 register a frame inference procedure for `vcgen`

## fun_prop
 `fun_prop` tactic to prove function properties like `Continuous`, `Differentiable`, `IsLinearMap`
Initialization of `funProp` attribute

## functor_norm
 Simp set for `functor_norm`
Simp set for `functor_norm`

## functor_norm_proc
 simproc set for functor_norm_proc
Simplification procedure

## gcongrAttr
 generalized congruence
Attribute marking "generalized congruence" (`gcongr`) lemmas.  Such lemmas must have a
conclusion of a form such as `f x₁ y z₁ ∼ f x₂ y z₂`; that is, a relation between the application of
a function to two argument lists, in which the "varying argument" pairs (here `x₁`/`x₂` and
`z₁`/`z₂`) are all free variables. These lemmas are used by the `gcongr` and `grw` tactics.

The antecedents of such a lemma are classified as generating "main goals" if they are of the form
`x₁ ≈ x₂` for some "varying argument" pair `x₁`/`x₂` (and a possibly different relation `≈` to `∼`),
or more generally of the form `∀ i h h' j h'', f₁ i j ≈ f₂ i j` (say) for some "varying argument"
pair `f₁`/`f₂`, where the arguments of `f₁` and `f₂` are the same list of variables which have to
be bound by the preceding `∀`. (Other antecedents are considered to generate "side goals".)

If a lemma such as `add_le_add : a ≤ b → c ≤ d → a + c ≤ b + d` has been tagged with `gcongr`,
then a direct consequence like `a ≤ b → a + c ≤ b + c` does _not_ need to be tagged.
However, if a more specific lemma has fewer side conditions, it should also be tagged with `gcongr`.
For example, `mul_le_mul_of_nonneg_right` and `mul_le_mul_of_nonneg_left` are both tagged.

* `gcongr only` relaxes some checks that ensure that the lemma is suitable for use in `grw`.
  So, a lemma tagged `gcongr only` is not used by `grw`, but it may still be used by `gcongr`.
* `gcongr strict` lets you tag lemmas where the conclusion relates two different constants,
  instead of a constant with itself.
  This allows `grw` to replace one constant with another while doing a rewrite.
  In particular, we use this to have special support for rewriting with strict inequalities (`<`).
  This is done by applying `gcongr strict` to `lt_of_lt_of_le`, which has the conclusion
  `b ≤ c → a < c` that relates `LE.le` with `LT.lt` (and similarly for `lt_of_lt_of_le'`).
  As a result, a rewrite with a strict inequality can turn `<` into `≤`, or `≤` into `<`,
  depending on whether this appears in positive or negative position.

## gcongr_forward
 adds a gcongr_forward extension

## gen_constructor_elims
 generate the `.toCtorIdx` and `.ctor.elim` definitions for the given inductive
Generate the `.toCtorIdx` and `.ctor.elim` definitions for the given inductive.

This attribute is only meant to be used in `Init.Prelude` to build these constructions for
types where we did not generate them immediately (due to `set_option genCtorIdx false`).

## ghost_simps
 Simplification rules for ghost equations.
Simplification rules for ghost equations.

## ghost_simps_proc
 simproc set for ghost_simps_proc
Simplification procedure

## grind
 The `[grind]` attribute is used to annotate declarations.When applied to an equational theorem, `[grind =]`, `[grind =_]`, or `[grind _=_]`will mark the theorem for use in heuristic instantiations by the `grind` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[grind =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[grind ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[grind →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[grind]` by itself will effectively try `[grind ←]` (if the conclusion is sufficient for instantiation) and then `[grind →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[grind =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.

## grind!
 The `[grind!]` attribute is used to annotate declarations, but selecting minimal indexable subterms.When applied to an equational theorem, `[grind =]`, `[grind =_]`, or `[grind _=_]`will mark the theorem for use in heuristic instantiations by the `grind` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[grind =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[grind ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[grind →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[grind]` by itself will effectively try `[grind ←]` (if the conclusion is sufficient for instantiation) and then `[grind →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[grind =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.

## grind!?
 The `[grind!?]` attribute is identical to the `[grind!]` attribute, but displays inferred pattern information.When applied to an equational theorem, `[grind =]`, `[grind =_]`, or `[grind _=_]`will mark the theorem for use in heuristic instantiations by the `grind` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[grind =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[grind ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[grind →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[grind]` by itself will effectively try `[grind ←]` (if the conclusion is sufficient for instantiation) and then `[grind →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[grind =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.

## grind?
 The `[grind?]` attribute is identical to the `[grind]` attribute, but displays inferred pattern information.When applied to an equational theorem, `[grind =]`, `[grind =_]`, or `[grind _=_]`will mark the theorem for use in heuristic instantiations by the `grind` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[grind =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[grind ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[grind →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[grind]` by itself will effectively try `[grind ←]` (if the conclusion is sufficient for instantiation) and then `[grind →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[grind =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.

## grindPropagatorBuiltinAttr
 Builtin `grind` propagator procedure

## grind_tactic
 grind elaborator

## higherOrder
 From a lemma of the shape `∀ x, f (g x) = h x` derive an auxiliary lemma of the
form `f ∘ g = h` for reasoning about higher-order functions.

Syntax: `[higher_order]` or `[higher_order name]`, where the given name is used for the
generated theorem.
The `higher_order` attribute. From a lemma of the shape `∀ x, f (g x) = h x` derive an
auxiliary lemma of the form `f ∘ g = h` for reasoning about higher-order functions.

Syntax: `[higher_order]` or `[higher_order name]` where the given name is used for the
generated theorem.

## hole_code_action
 Declare a new hole code action, to appear in the code actions on ?_ and _

## hypothesisExtAttr
 adds a hypothesis extension
Register the `hypothesis_ext` attribute.

## hypothesisOpAttr
 adds an inclusion-hypothesis operation

## implemented_by
 name of the Lean (probably unsafe) function that implements opaque constant
Instructs the compiler to use a different function as the implementation of a function. With the
exception of tactics that call native code such as `native_decide`, the kernel and type checking
are unaffected. When this attribute is used on a function, the function is not compiled and all
compiler-related attributes (e.g. `noncomputable`, `@[inline]`) are ignored. Calls to this
function are replaced by calls to its implementation.

The most common use cases of `@[implemented_by]` are to provide an efficient unsafe implementation
and to make an unsafe function accessible in safe code through an opaque function:

```
unsafe def testEqImpl (as bs : Array Nat) : Bool :=
  ptrEq as bs || as == bs

@[implemented_by testEqImpl]
def testEq (as bs : Array Nat) : Bool :=
  as == bs

unsafe def printAddrImpl {α : Type u} (x : α) : IO Unit :=
  IO.println s!"Address: {ptrAddrUnsafe x}"

@[implemented_by printAddrImpl]
opaque printAddr {α : Type u} (x : α) : IO Unit
```

The provided implementation is not checked to be equivalent to the original definition. This makes
it possible to prove `False` with `native_decide` using incorrect implementations. For a safer
variant of this attribute that however doesn't work for unsafe implementations, see `@[csimp]`,
which requires a proof that the two functions are equal.

## implicit_reducible
 implicit reducible declaration
Marks a definition as `[implicit_reducible]`, meaning it is unfolded at
`TransparencyMode.implicit` or above but *not* at `TransparencyMode.instances` or
`TransparencyMode.reducible`.

Use this attribute for definitions that should unfold when checking implicit-argument
definitional equality (e.g. abbreviations in downstream libraries such as Mathlib functors),
without affecting type class search. When proof automation applies a lemma, implicit arguments
are checked with increased transparency so that type-level computations (e.g. `n + 0` vs `n`)
are resolved.

To mark a potential *type class instance* — so it can be unfolded during type class synthesis —
use `[instance_reducible]` instead (which the `instance` command applies automatically).

## inclusionExtAttr
 adds an inclusion extension

## inclusionOpAttr
 adds an inclusion operation

## inclusionParamAttr
 registers an inclusion-tactic parameter

## incremental
 Marks an elaborator (tactic or command, currently) as supporting incremental elaboration. For unmarked elaborators, the corresponding snapshot bundle field in the elaboration context is unset so as to prevent accidental, incorrect reuse.
Marks an elaborator (tactic or command, currently) as supporting incremental elaboration.

For unmarked elaborators, the corresponding snapshot bundle field in the elaboration context is
unset so as to prevent accidental, incorrect reuse.

## induction_eliminator
 custom `rec`-like eliminator for the `induction` tactic
Registers a custom eliminator for the `induction` tactic.

Whenever the types of the targets in an `induction` call matches a custom eliminator, it is used
instead of the recursor. This can be useful for redefining the default eliminator to a more useful
one.

Example:
```lean example
structure Three where
  val : Fin 3

example (x : Three) (p : Three → Prop) : p x := by
  induction x
  -- val : Fin 3 ⊢ p ⟨val⟩

@[induction_eliminator, elab_as_elim]
def Three.myRec {motive : Three → Sort u}
    (zero : motive ⟨0⟩) (one : motive ⟨1⟩) (two : motive ⟨2⟩) :
    ∀ x, motive x
  | ⟨0⟩ => zero | ⟨1⟩ => one | ⟨2⟩ => two

example (x : Three) (p : Three → Prop) : p x := by
  induction x
  -- ⊢ p ⟨0⟩
  -- ⊢ p ⟨1⟩
  -- ⊢ p ⟨2⟩
```

`@[cases_eliminator]` works similarly for the `cases` tactic.

## inductive_elab
 Register an elaborator for inductive types
Registers an inductive type elaborator for the given syntax node kind.

Commands registered using this attribute are allowed to be used together in mutual blocks with
other inductive type commands. This attribute is mostly used internally for `inductive` and
`structure`.

An inductive type elaborator should have type `Lean.Elab.Command.InductiveElabDescr`.

## inherit_doc
 inherit documentation from a specified declaration
Uses documentation from a specified declaration.

`@[inherit_doc decl]` is used to inherit the documentation from the declaration `decl`.

## init
 initialization procedure for global references
Registers an initialization procedure. Initialization procedures are run in files that import the
file they are defined in.

This attribute comes in two kinds: Without arguments, the tagged declaration should have type
`IO Unit` and are simply run during initialization. With a declaration name as a argument, the
tagged declaration should be an opaque constant and the provided declaration name an action in `IO`
that returns a value of the type of the tagged declaration. Such initialization procedures store
the resulting value and make it accessible through the tagged declaration.

The `initialize` command should usually be preferred over using this attribute directly.

## inline
 mark definition to be inlined
Changes the inlining behavior. This attribute comes in several variants:
- `@[inline]`: marks the definition to be inlined when it is appropriate.
- `@[inline_if_reduce]`: marks the definition to be inlined if an application of it after inlining
  and applying reduction isn't a `match` expression. This attribute can be used for inlining
  structurally recursive functions.
- `@[noinline]`: marks the definition to never be inlined.
- `@[always_inline]`: marks the definition to always be inlined.
- `@[macro_inline]`: marks the definition to always be inlined at the beginning of compilation.
  This makes it possible to define functions that evaluate some of their parameters lazily.
  Example:
  ```
  @[macro_inline]
  def test (x y : Nat) : Nat :=
    if x = 42 then x else y

  #eval test 42 (2^1000000000000) -- doesn't compute 2^1000000000000
  ```
  Only non-recursive functions may be marked `@[macro_inline]`.

## inline_if_reduce
 mark definition to be inlined when resultant term after reduction is not a `cases_on` application
Changes the inlining behavior. This attribute comes in several variants:
- `@[inline]`: marks the definition to be inlined when it is appropriate.
- `@[inline_if_reduce]`: marks the definition to be inlined if an application of it after inlining
  and applying reduction isn't a `match` expression. This attribute can be used for inlining
  structurally recursive functions.
- `@[noinline]`: marks the definition to never be inlined.
- `@[always_inline]`: marks the definition to always be inlined.
- `@[macro_inline]`: marks the definition to always be inlined at the beginning of compilation.
  This makes it possible to define functions that evaluate some of their parameters lazily.
  Example:
  ```
  @[macro_inline]
  def test (x y : Nat) : Nat :=
    if x = 42 then x else y

  #eval test 42 (2^1000000000000) -- doesn't compute 2^1000000000000
  ```
  Only non-recursive functions may be marked `@[macro_inline]`.

## instance
 type class instance
Registers type class instances.

The `instance` command, which expands to `@[instance] def`, is usually preferred over using this
attribute directly. However it might sometimes still be necessary to use this attribute directly,
in particular for `opaque` instances.

To assign priorities to instances, `@[instance prio]` can be used (where `prio` is a priority).
This corresponds to the `instance (priority := prio)` notation.

## instance_reducible
 instance reducible declaration
Marks a definition as `[instance_reducible]`, meaning it is unfolded at
`TransparencyMode.instances` or above but *not* at `TransparencyMode.reducible`.

Applied to type class instances and instance-like support symbols (e.g., subobject projections
to class parents). The `instance` command automatically adds `[instance_reducible]`.

Applying `[implicit_reducible]` to an `[instance_reducible]` declaration moves it to the higher
implicit reducibility level; it will no longer unfold at `.instances` transparency.

## int_toBitVec
 simp theorems used to convert UIntX/IntX statements into BitVec ones

## int_toBitVec_meta
 meta simp theorems used to convert UIntX/IntX statements into BitVec ones

## int_toBitVec_sym
 sym simp theorems used to convert UIntX/IntX statements into BitVec ones

## integral_simps
 Simp set for integral rules.
Simp set for integral rules.

## integral_simps_proc
 simproc set for integral_simps_proc
Simplification procedure

## irreducible
 irreducible declaration

## is_poly
 A stub attribute for `is_poly`.

## lia
 The `[lia]` attribute is used to annotate declarations.When applied to an equational theorem, `[lia =]`, `[lia =_]`, or `[lia _=_]`will mark the theorem for use in heuristic instantiations by the `lia` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[lia =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[lia ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[lia →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[lia]` by itself will effectively try `[lia ←]` (if the conclusion is sufficient for instantiation) and then `[lia →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[lia =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.
Extension backing the `@[lia]` attribute. It uses the same recording mechanism as `@[grind]`
(see `registerAttr`), but provides a separate, smaller E-matching lemma set that the `lia`
tactic instantiates (e.g. `Nat.max_def`), without enabling the full `@[grind]` set.

## lia!
 The `[lia!]` attribute is used to annotate declarations, but selecting minimal indexable subterms.When applied to an equational theorem, `[lia =]`, `[lia =_]`, or `[lia _=_]`will mark the theorem for use in heuristic instantiations by the `lia` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[lia =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[lia ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[lia →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[lia]` by itself will effectively try `[lia ←]` (if the conclusion is sufficient for instantiation) and then `[lia →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[lia =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.
Extension backing the `@[lia]` attribute. It uses the same recording mechanism as `@[grind]`
(see `registerAttr`), but provides a separate, smaller E-matching lemma set that the `lia`
tactic instantiates (e.g. `Nat.max_def`), without enabling the full `@[grind]` set.

## lia!?
 The `[lia!?]` attribute is identical to the `[lia!]` attribute, but displays inferred pattern information.When applied to an equational theorem, `[lia =]`, `[lia =_]`, or `[lia _=_]`will mark the theorem for use in heuristic instantiations by the `lia` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[lia =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[lia ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[lia →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[lia]` by itself will effectively try `[lia ←]` (if the conclusion is sufficient for instantiation) and then `[lia →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[lia =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.
Extension backing the `@[lia]` attribute. It uses the same recording mechanism as `@[grind]`
(see `registerAttr`), but provides a separate, smaller E-matching lemma set that the `lia`
tactic instantiates (e.g. `Nat.max_def`), without enabling the full `@[grind]` set.

## lia?
 The `[lia?]` attribute is identical to the `[lia]` attribute, but displays inferred pattern information.When applied to an equational theorem, `[lia =]`, `[lia =_]`, or `[lia _=_]`will mark the theorem for use in heuristic instantiations by the `lia` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[lia =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[lia ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[lia →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[lia]` by itself will effectively try `[lia ←]` (if the conclusion is sufficient for instantiation) and then `[lia →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[lia =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.
Extension backing the `@[lia]` attribute. It uses the same recording mechanism as `@[grind]`
(see `registerAttr`), but provides a separate, smaller E-matching lemma set that the `lia`
tactic instantiates (e.g. `Nat.max_def`), without enabling the full `@[grind]` set.

## library_suggestions
 library suggestions selector
Attribute for registering library suggestions selectors.

## lmfdbTag
 Apply an LMFDB identifier to a declaration.

## macro
 macro elaborator
Registers a macro expander for a given syntax node kind.

A macro expander should have type `Lean.Macro` (which is `Lean.Syntax → Lean.MacroM Lean.Syntax`),
i.e. should take syntax of the given syntax node kind as a parameter and produce different syntax
in the same syntax category.

The `macro_rules` and `macro` commands should usually be preferred over using this attribute
directly.

## macro_inline
 mark definition to always be inlined before ANF conversion
Changes the inlining behavior. This attribute comes in several variants:
- `@[inline]`: marks the definition to be inlined when it is appropriate.
- `@[inline_if_reduce]`: marks the definition to be inlined if an application of it after inlining
  and applying reduction isn't a `match` expression. This attribute can be used for inlining
  structurally recursive functions.
- `@[noinline]`: marks the definition to never be inlined.
- `@[always_inline]`: marks the definition to always be inlined.
- `@[macro_inline]`: marks the definition to always be inlined at the beginning of compilation.
  This makes it possible to define functions that evaluate some of their parameters lazily.
  Example:
  ```
  @[macro_inline]
  def test (x y : Nat) : Nat :=
    if x = 42 then x else y

  #eval test 42 (2^1000000000000) -- doesn't compute 2^1000000000000
  ```
  Only non-recursive functions may be marked `@[macro_inline]`.

## mapStx
 

## match_pattern
 mark that a definition can be used in a pattern (remark: the dependent pattern matching compiler will unfold the definition)
Instructs the pattern matcher to unfold occurrences of this definition.

By default, only constructors and literals can be used for pattern matching. Using
`@[match_pattern]` allows using other definitions, as long as they eventually reduce to
constructors and literals.

Example:
```lean
@[match_pattern]
def yellowString : String := "yellow"

def isYellow (color : String) : Bool :=
  match color with
  | yellowString => true
  | _ => false
```

## measurability
 The `measurability` attribute used to tag measurability statements for the `measurability` tactic.

## membership
 The `[membership]` attribute is used to annotate declarations.When applied to an equational theorem, `[membership =]`, `[membership =_]`, or `[membership _=_]`will mark the theorem for use in heuristic instantiations by the `membership` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[membership =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[membership ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[membership →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[membership]` by itself will effectively try `[membership ←]` (if the conclusion is sufficient for instantiation) and then `[membership →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[membership =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.
The `membership` attribute is a custom grind-set specialized to prove
membership goals in algebraic substructures by backward reasoning.
It is called by the `membership` tactic.

## membership!
 The `[membership!]` attribute is used to annotate declarations, but selecting minimal indexable subterms.When applied to an equational theorem, `[membership =]`, `[membership =_]`, or `[membership _=_]`will mark the theorem for use in heuristic instantiations by the `membership` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[membership =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[membership ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[membership →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[membership]` by itself will effectively try `[membership ←]` (if the conclusion is sufficient for instantiation) and then `[membership →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[membership =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.
The `membership` attribute is a custom grind-set specialized to prove
membership goals in algebraic substructures by backward reasoning.
It is called by the `membership` tactic.

## membership!?
 The `[membership!?]` attribute is identical to the `[membership!]` attribute, but displays inferred pattern information.When applied to an equational theorem, `[membership =]`, `[membership =_]`, or `[membership _=_]`will mark the theorem for use in heuristic instantiations by the `membership` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[membership =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[membership ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[membership →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[membership]` by itself will effectively try `[membership ←]` (if the conclusion is sufficient for instantiation) and then `[membership →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[membership =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.
The `membership` attribute is a custom grind-set specialized to prove
membership goals in algebraic substructures by backward reasoning.
It is called by the `membership` tactic.

## membership?
 The `[membership?]` attribute is identical to the `[membership]` attribute, but displays inferred pattern information.When applied to an equational theorem, `[membership =]`, `[membership =_]`, or `[membership _=_]`will mark the theorem for use in heuristic instantiations by the `membership` tactic,
      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `[membership =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `[membership ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem
      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `[membership →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses
      (that is, it will use the theorem for forwards reasoning).The attribute `[membership]` by itself will effectively try `[membership ←]` (if the conclusion is sufficient for instantiation) and then `[membership →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@[membership =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`.
The `membership` attribute is a custom grind-set specialized to prove
membership goals in algebraic substructures by backward reasoning.
It is called by the `membership` tactic.

## method_specs
 generate method specification theorems
Generate method specification theorems for the methods of the given type class instance.

This expects all (non-proof) methods of the instance to be defined via separate helper functions,
which must take the same arguments as the instance itself, in the same order.

If it is applied to an instance
```
instance instClsT : Cls T where op := opImpl
```
it produces a theorem `instClsT.op_spec` based on `opImpl.eq_def`, but phrased in terms of the
overloaded `Cls.op` operation, and similarly `instClsT.op_spec_<n>` based on the equational theorems
`opImpl.eq_<n>`.

## method_specs_simp
 simp lemma used to post-process the theorem created by `@[method_specs]`.

## mfld_simps
 The simpset `mfld_simps` records several simp lemmas that are especially useful in manifolds.
It is a subset of the whole set of simp lemmas, but it makes it possible to have quicker proofs
(when used with `simp?` or `simp only`) while retaining readability.

The typical use case is the following, in a file on manifolds:
If `simp [foo, bar]` is slow, replace it with `simp? [foo, bar, mfld_simps]` and click the
"Try this" suggestion in the infoview. The list of lemmas should be reasonable (contrary to the
output of `simp? [foo, bar]` which might contain tens of lemmas), and the outcome should be quick
enough.
The simpset `mfld_simps` records several simp lemmas that are especially useful in manifolds.
It is a subset of the whole set of simp lemmas, but it makes it possible to have quicker proofs
(when used with `simp?` or `simp only`) while retaining readability.

The typical use case is the following, in a file on manifolds:
If `simp [foo, bar]` is slow, replace it with `simp? [foo, bar, mfld_simps]` and click the
"Try this" suggestion in the infoview. The list of lemmas should be reasonable (contrary to the
output of `simp? [foo, bar]` which might contain tens of lemmas), and the outcome should be quick
enough.

## mfld_simps_proc
 simproc set for mfld_simps_proc
Simplification procedure

## missing_docs_handler
 adds a syntax traversal for the missing docs linter

## mkIff
 Generate an `iff` lemma for an inductive `Prop`.

## mon_tauto
 `mon_tauto` is a simp set to prove tautologies about morphisms from some (tensor) power of `M`
to `M`, where `M` is a (commutative) monoid object in a (braided) monoidal category.

**This `simp` set is incompatible with the standard simp set.**
If you want to use it, make sure to add the following to your simp call to disable the problematic
default simp lemmas:
```lean
-MonoidalCategory.whiskerLeft_id, -MonoidalCategory.id_whiskerRight,
-MonoidalCategory.tensor_comp, -MonoidalCategory.tensor_comp_assoc,
-MonObj.mul_assoc, -MonObj.mul_assoc_assoc
```

The general algorithm it follows is to push the associators `α_` and commutators `β_` inwards until
they cancel against the right sequence of multiplications.

This approach is justified by the fact that a tautology in the language of (commutative) monoid
objects "remembers" how it was proved: Every use of a (commutative) monoid object axiom inserts a
unitor, associator or commutator, and proving a tautology simply amounts to undoing those moves as
prescribed by the presence of unitors, associators and commutators in its expression.

This simp set is opinionated about its normal form, which is why it cannot be used concurrently with
some of the simp lemmas in the standard simp set:

* It eliminates all mentions of whiskers by rewriting them to tensored homs,
  which goes against `whiskerLeft_id` and `id_whiskerRight`:
  `X ◁ f = 𝟙 X ⊗ₘ f`, `f ▷ X = 𝟙 X ⊗ₘ f`.
  This goes against `whiskerLeft_id` and `id_whiskerRight` in the standard simp set.
* It collapses compositions of tensored homs to the tensored hom of the compositions,
  which goes against `tensor_comp`:
  `(f₁ ⊗ₘ g₁) ≫ (f₂ ⊗ₘ g₂) = (f₁ ≫ f₂) ⊗ₘ (g₁ ≫ g₂)`. TODO: Isn't this direction Just Better?
* It cancels the associators against multiplications,
  which goes against `mul_assoc`:
  `(α_ M M M).hom ≫ (𝟙 M ⊗ₘ μ) ≫ μ = (μ ⊗ₘ 𝟙 M) ≫ μ`,
  `(α_ M M M).inv ≫ (μ ⊗ₘ 𝟙 M) ≫ μ = (𝟙 M ⊗ₘ μ) ≫ μ`
* It unfolds non-primitive coherence isomorphisms, like the tensor strengths `tensorμ`, `tensorδ`.
`mon_tauto` is a simp set to prove tautologies about morphisms from some (tensor) power of `M`
to `M`, where `M` is a (commutative) monoid object in a (braided) monoidal category.

**This `simp` set is incompatible with the standard simp set.**
If you want to use it, make sure to add the following to your simp call to disable the problematic
default simp lemmas:
```lean
-MonoidalCategory.whiskerLeft_id, -MonoidalCategory.id_whiskerRight,
-MonoidalCategory.tensor_comp, -MonoidalCategory.tensor_comp_assoc,
-MonObj.mul_assoc, -MonObj.mul_assoc_assoc
```

The general algorithm it follows is to push the associators `α_` and commutators `β_` inwards until
they cancel against the right sequence of multiplications.

This approach is justified by the fact that a tautology in the language of (commutative) monoid
objects "remembers" how it was proved: Every use of a (commutative) monoid object axiom inserts a
unitor, associator or commutator, and proving a tautology simply amounts to undoing those moves as
prescribed by the presence of unitors, associators and commutators in its expression.

This simp set is opinionated about its normal form, which is why it cannot be used concurrently with
some of the simp lemmas in the standard simp set:

* It eliminates all mentions of whiskers by rewriting them to tensored homs,
  which goes against `whiskerLeft_id` and `id_whiskerRight`:
  `X ◁ f = 𝟙 X ⊗ₘ f`, `f ▷ X = 𝟙 X ⊗ₘ f`.
  This goes against `whiskerLeft_id` and `id_whiskerRight` in the standard simp set.
* It collapses compositions of tensored homs to the tensored hom of the compositions,
  which goes against `tensor_comp`:
  `(f₁ ⊗ₘ g₁) ≫ (f₂ ⊗ₘ g₂) = (f₁ ≫ f₂) ⊗ₘ (g₁ ≫ g₂)`. TODO: Isn't this direction Just Better?
* It cancels the associators against multiplications,
  which goes against `mul_assoc`:
  `(α_ M M M).hom ≫ (𝟙 M ⊗ₘ μ) ≫ μ = (μ ⊗ₘ 𝟙 M) ≫ μ`,
  `(α_ M M M).inv ≫ (μ ⊗ₘ 𝟙 M) ≫ μ = (𝟙 M ⊗ₘ μ) ≫ μ`
* It unfolds non-primitive coherence isomorphisms, like the tensor strengths `tensorμ`, `tensorδ`.

## mon_tauto_proc
 simproc set for mon_tauto_proc
Simplification procedure

## monad_norm
 Simp set for `functor_norm`
Simp set for `functor_norm`

## monad_norm_proc
 simproc set for monad_norm_proc
Simplification procedure

## mono
 A lemma stating the monotonicity of some function, with respect to appropriate
relations on its domain and range, and possibly with side conditions.

## multigoal
 this tactic acts on multiple goals
The `multigoal` attribute keeps track of tactics that operate on multiple goals,
meaning that `tac` acts differently from `focus tac`. This is used by the
'unnecessary `<;>`' linter to prevent false positives where `tac <;> tac'` cannot
be replaced by `(tac; tac')` because the latter would expose `tac` to a different set of goals.

## mvcgen_simp
 simp theorems internally used by `mvcgen`

## never_extract
 instruct the compiler that function applications using the tagged declaration should not be extracted when they are closed terms, nor common subexpression should be performed. This is useful for declarations that have implicit effects.
Instructs the compiler that function applications using the tagged declaration should not be
extracted when they are closed terms, and that common subexpression elimination should not be
performed.

Ordinarily, the Lean compiler identifies closed terms (without free variables) and extracts them
to top-level definitions. This optimization can prevent unnecessary recomputation of values.

Preventing the extraction of closed terms is useful for declarations that have implicit effects
that should be repeated.

## no_expose
 (module system) Negate previous `[expose]` attribute.
Negates a previous `@[expose]` attribute. This is useful for declaring definitions that shouldn't.
be exposed in a section tagged `@[expose]`

This only has an effect if both the module the definition is defined in and the importing module
have the module system enabled.

## no_fallback
 disables automatic fallback on tactic macro/elab failure
Disables automatic fallback of this tactic macro/elaborator to other macros/elaborators of the same
syntax on failure. An elaborator that does not handle the given syntax should still signal this by
throwing `unsupportedSyntax`, which is not affected by this attribute.

## noinline
 mark definition to never be inlined
Changes the inlining behavior. This attribute comes in several variants:
- `@[inline]`: marks the definition to be inlined when it is appropriate.
- `@[inline_if_reduce]`: marks the definition to be inlined if an application of it after inlining
  and applying reduction isn't a `match` expression. This attribute can be used for inlining
  structurally recursive functions.
- `@[noinline]`: marks the definition to never be inlined.
- `@[always_inline]`: marks the definition to always be inlined.
- `@[macro_inline]`: marks the definition to always be inlined at the beginning of compilation.
  This makes it possible to define functions that evaluate some of their parameters lazily.
  Example:
  ```
  @[macro_inline]
  def test (x y : Nat) : Nat :=
    if x = 42 then x else y

  #eval test 42 (2^1000000000000) -- doesn't compute 2^1000000000000
  ```
  Only non-recursive functions may be marked `@[macro_inline]`.

## nolint
 Do not report this declaration in any of the tests of `#lint`
Defines the user attribute `nolint` for skipping `#lint`

## nontriviality
 The `@[nontriviality]` simp set is used by the `nontriviality` tactic to automatically
discharge theorems about the trivial case (where we know `Subsingleton α` and many theorems
in e.g. groups are trivially true).
The `@[nontriviality]` simp set is used by the `nontriviality` tactic to automatically
discharge theorems about the trivial case (where we know `Subsingleton α` and many theorems
in e.g. groups are trivially true).

## nontriviality_proc
 simproc set for nontriviality_proc
Simplification procedure

## norm_cast
 attribute for norm_cast

## norm_num
 adds a norm_num extension

## nospecialize
 mark definition to never be specialized
Marks a definition to never be specialized during code generation.

## notation_class
 An attribute specifying that this is a notation class. Used by @[simps].
`@[notation_class]` attribute. Note: this is _not_ a `NameMapAttribute` because we key on the
argument of the attribute, not the declaration name.

## oeisTag
 Apply an OEIS identifier to a declaration.

## package_code_quality_check
 Use this declaration as a check in the code quality metrics driver

## parenthesizer
 Register a parenthesizer for a parser.
Registers a parenthesizer for a parser.

`@[parenthesizer k]` registers a declaration of type `Lean.PrettyPrinter.Parenthesizer` to be used
for parenthesizing syntax of kind `k`.

## parity_simps
 Simp attribute for lemmas about `Even`
Simp attribute for lemmas about `Even`

## parity_simps_proc
 simproc set for parity_simps_proc
Simplification procedure

## partial_fixpoint_monotone
 monotonicity theorem
Registers a monotonicity theorem for `partial_fixpoint`.

Monotonicity theorems should have `Lean.Order.monotone ...` as a conclusion. They are used in the
`monotonicity` tactic (scoped in the `Lean.Order` namespace) to automatically prove monotonicity
for functions defined using `partial_fixpoint`.

## pibaseTag
 Apply a π-Base identifier to a declaration.

## pnat_to_nat_coe
 A simp set for the `pnat_to_nat` tactic.
A simp set for the `pnat_to_nat` tactic.

## pnat_to_nat_coe_proc
 simproc set for pnat_to_nat_coe_proc
Simplification procedure

## polynomial_post
 The `polynomial_post` simp attribute uses postprocessing lemmas to turn `algebraMap`s into more specialized functions.
`polynomial_post` marks a theorem to be used by the `polynomial_nf` tactic as a postprocessing
lemma. Used only by polynomial_nf. These serve the purpose of rewriting expressions in `algebra`
normal form into a more readable form. e.g. `a • X` -> `algebraMap _ _ a * X` -> `C a * X`.

## polynomial_pre
 The `polynomial_pre` simp attribute uses preprocessing lemmas to turn specialized functions into `algebraMap`s
`polynomial_pre` marks a theorem to be used by the `polynomial` tactic as a preprocessing lemma.
These serve the purpose of removing any definitions specific to polynomials that `algebra` can't
handle. e.g. `Polynomial.C` and `Polynomial.map`

## positivity
 adds a positivity extension

## ppWithUnivAttr
 

## pp_nodot
 mark declaration to never be pretty printed using field notation
Marks a declaration to never be pretty printed using field notation.

## pp_using_anonymous_constructor
 mark structure to be pretty printed using `⟨a,b,c⟩` notation
Marks a structure to be pretty printed using the anonymous constructor notation (`⟨a, b, c⟩`).

## prec_parser
 parser

## prio_parser
 parser

## pull_end
 The simpset `pull_end` translates algebraic formulations of endomorphisms into the standard
formulation of homomorphisms, so for example `1 : Equiv α α` becomes `Equiv.refl α` and
`a * b` becomes `b.trans a`.

The dual simpset is `push_end`.
The simpset `pull_end` translates algebraic formulations of endomorphisms into the standard
formulation of homomorphisms, so for example `1 : Equiv α α` becomes `Equiv.refl α` and
`a * b` becomes `b.trans a`.

The dual simpset is `push_end`.

## pull_end_proc
 simproc set for pull_end_proc
Simplification procedure

## pushAttr
 attribute for push
The `push` attribute is used to tag lemmas that "push" a constant into an expression.

For example:
```lean
@[push] theorem log_mul (hx : x ≠ 0) (hy : y ≠ 0) : log (x * y) = log x + log y
@[push] theorem log_abs : log |x| = log x

@[push] theorem not_imp (p q : Prop) : ¬(p → q) ↔ p ∧ ¬q
@[push] theorem not_iff (p q : Prop) : ¬(p ↔ q) ↔ (p ∧ ¬q) ∨ (¬p ∧ q)
@[push] theorem not_not (p : Prop) : ¬ ¬p ↔ p
@[push] theorem not_le : ¬a ≤ b ↔ b < a
```

Note that some `push` lemmas don't push the constant away from the head (`log_abs`) and
some `push` lemmas cancel the constant out (`not_not` and `not_le`).
For the other lemmas that are "genuine" `push` lemmas, a `pull` attribute is automatically added
in the reverse direction. To not add a `pull` tag, use `@[push only]`.

To tag the reverse direction of the lemma, use `@[push ←]`.

## push_cast
 The `push_cast` simp attribute uses `norm_cast` lemmas to move casts toward the leaf nodes of the expression.
The `push_cast` simp attribute.

## push_end
 The simpset `push_end` translates the standard formulations of endomorphisms to the
algebraic formulation, so for example `Equiv.refl α` becomes `1 : Equiv α α` and
`b.trans a` becomes `a * b`.

The dual simpset is `pull_end`.
The simpset `push_end` translates the standard formulations of endomorphisms to the
algebraic formulation, so for example `Equiv.refl α` becomes `1 : Equiv α α` and
`b.trans a` becomes `a * b`.

The dual simpset is `pull_end`.

## push_end_proc
 simproc set for push_end_proc
Simplification procedure

## qify_simps
 The simpset `qify_simps` is used by the tactic `qify` to move expressions from `ℕ` or `ℤ` to `ℚ`
which gives a well-behaved division.
The simpset `qify_simps` is used by the tactic `qify` to move expressions from `ℕ` or `ℤ` to `ℚ`
which gives a well-behaved division.

## qify_simps_proc
 simproc set for qify_simps_proc
Simplification procedure

## quot_precheck
 Register a double backtick syntax quotation pre-check.
Registers a double backtick syntax quotation pre-check.

`@[quot_precheck k]` registers a declaration of type `Lean.Elab.Term.Quotation.Precheck` for the
syntax node kind `k`. It should implement eager name analysis on the passed syntax by throwing an
exception on unbound identifiers, and calling `precheck` recursively on nested terms, potentially
with an extended local context (`withNewLocal`). Macros without registered precheck hook are
unfolded, and identifier-less syntax is ultimately assumed to be well-formed.

## rclike_simps
 "Simp attribute for lemmas about `RCLike`"
"Simp attribute for lemmas about `RCLike`"

## rclike_simps_proc
 simproc set for rclike_simps_proc
Simplification procedure

## reassoc
 

## recursor
 user defined recursor, numerical parameter specifies position of the major premise

## reduce_mod_char
 lemmas for preprocessing and cleanup in the `reduce_mod_char` tactic
`@[reduce_mod_char]` is an attribute that tags lemmas for preprocessing and cleanup in the
`reduce_mod_char` tactic

## reducible
 reducible declaration

## refl
 reflexivity relation
Tags reflexivity lemmas to be used by the `rfl` tactic.

A reflexivity lemma should have the conclusion `r x x` where `r` is an arbitrary relation.

It is not possible to tag reflexivity lemmas for `=` using this attribute. These are handled as a
special case in the `rfl` tactic.

## rify_simps
 The simpset `rify_simps` is used by the tactic `rify` to move expressions from `ℕ`, `ℤ`, or
`ℚ` to `ℝ`.
The simpset `rify_simps` is used by the tactic `rify` to move expressions from `ℕ`, `ℤ`, or
`ℚ` to `ℝ`.

## rify_simps_proc
 simproc set for rify_simps_proc
Simplification procedure

## run_builtin_parser_attribute_hooks
 explicitly run hooks normally activated by builtin parser attributes

## run_parser_attribute_hooks
 explicitly run hooks normally activated by parser attributes

## semireducible
 semireducible declaration

## server_rpc_method
 Marks a function as a Lean server RPC method.
    Shorthand for `registerRpcProcedure`.
    The function must have type `α → RequestM (RequestTask β)` with
    `[RpcEncodable α]` and `[RpcEncodable β]`.

## server_rpc_method_cancellable
 Like `server_rpc_method`, but requests for this method can be cancelled. The method should check for that using `IO.checkCanceled`. Cancellable methods are invoked differently from JavaScript: see `callCancellable` in `cancellable.ts`.
Like `server_rpc_method`, but requests for this method can be cancelled.
The method should check for that using `IO.checkCanceled`.
Cancellable methods are invoked differently from JavaScript:
see `callCancellable` in `cancellable.ts`.

## seval
 symbolic evaluator theorem

## sevalprocAttr
 Symbolic evaluator procedure

## sevalprocBuiltinAttr
 Builtin symbolic evaluation procedure

## simp
 simplification theorem

## simprocAttr
 Simplification procedure

## simprocBuiltinAttr
 Builtin simplification procedure

## simps
 Automatically derive lemmas specifying the projections of this declaration.
The `simps` attribute.

## spec
 Marks Hoare triple specifications and simp theorems for use with `vcgen`

## spec_invariant_type
 marks a type as an invariant type for the `mvcgen` tactic

## specialize
 mark definition to always be specialized
Marks a definition to always be specialized during code generation.

Specialization is an optimization in the code generator for generating variants of a function that
are specialized to specific parameter values. This is in particular useful for functions that take
other functions as parameters: Usually when passing functions as parameters, a closure needs to be
allocated that will then be called. Using `@[specialize]` prevents both of these operations by
using the provided function directly in the specialization of the inner function.

`@[specialize]` can take additional arguments for the parameter names or indices (starting at 1) of
the parameters that should be specialized. By default, instance and function parameters are
specialized.

## stacksTag
 Apply a Stacks or Kerodon project tag to a theorem.

## stx_parser
 parser

## suggest_for
 suggest other (incorrect, not-existing) identifiers that someone might use when they actually want this definition

## sym_discharger
 sym_discharger elaborator

## sym_dsimproc
 sym_dsimproc elaborator

## sym_simp
 Sym.simp theorem

## sym_simproc
 sym_simproc elaborator

## symm
 symmetric relation
Tags symmetry lemmas to be used by the `symm` tactic.

A symmetry lemma should be of the form `r x y → r y x` where `r` is an arbitrary relation.

## tactic
 tactic elaborator
Registers a tactic elaborator for the given syntax node kind.

A tactic elaborator should have type `Lean.Elab.Tactic.Tactic` (which is
`Lean.Syntax → Lean.Elab.Tactic.TacticM Unit`), i.e. should take syntax of the given syntax
node kind as a parameter and alter the tactic state.

The `elab_rules` and `elab` commands should usually be preferred over using this attribute
directly.

## tacticAnalysis
 adds a tacticAnalysis pass
Attribute adding a tactic analysis pass from a `Config` structure.

## tactic_alt
 Register a tactic parser as an alternative form of an existing tactic, so they can be grouped together in documentation.

## tactic_code_action
 Declare a new tactic code action, to appear in the code actions on tactics

## tactic_name
 Registers a custom name for a tactic. This custom name should be a prefix of the tactic's syntax, because it is used in completion.

## tactic_parser
 parser

## tactic_tag
 Register a tactic parser as an alternative of an existing tactic, so they can be grouped together in documentation.

## tagged_return
 mark extern definition to always return tagged values
Marks an extern definition to be guaranteed to always return tagged values.
This information is used to optimize reference counting in the compiler.

## term_elab
 term elaborator
Registers a term elaborator for the given syntax node kind.

A term elaborator should have type `Lean.Elab.Term.TermElab` (which is
`Lean.Syntax → Option Lean.Expr → Lean.Elab.Term.TermElabM Lean.Expr`), i.e. should take syntax of
the given syntax node kind and an optional expected type as parameters and produce an expression.

The `elab_rules` and `elab` commands should usually be preferred over using this attribute
directly.

## term_parser
 parser

## to_additive
 Transport multiplicative to additive

## to_additive_do_translate
 Auxiliary attribute for `to_additive` stating that the operations on this type should be translated.

## to_additive_dont_translate
 Auxiliary attribute for `to_additive` stating that the operations on this type should not be translated.

## to_app
 

## to_dual
 Transport to dual

## to_dual_do_translate
 Auxiliary attribute for `to_dual` stating that the operations on this type should be translated.

## to_dual_dont_translate
 Auxiliary attribute for `to_dual` stating that the operations on this type should not be translated.

## to_fun
 generate a copy of a lemma where point-free functions are expanded to their `fun` form

## to_set_notation
 generate the set notation version of an order theoretic lemma.
Generate a variant of a theorem by restricting the order on the specified types to those
that are tagged `@[use_set_notation_for_order]`.

Explicitly, `to_set_notation` inserts a `[UsesSetNotationForOrder α]` type class
assumption for each type `α`.
TODO: it would be nice to be able to restrict which types get the assumption.

This is used to automatically generate theorems like `subset_trans` from `le_trans`.
The theorem name is automatically translated.

## trans
 transitive relation

## try_suggestion
 Register a tactic suggestion generator for try? (runs after built-in tactics)
Register the @[try_suggestion prio] attribute

## try_tactic
 try_tactic elaborator

## typevec
 simp set for the manipulation of typevec and arrow expressions
simp set for the manipulation of typevec and arrow expressions

## typevec_proc
 simproc set for typevec_proc
Simplification procedure

## unbox
 compiler tries to unbox result values if their types are tagged with `[unbox]`
Tags types that the compiler should unbox if they occur in result values.

This attribute currently has no effect.

## unification_hint
 unification hint

## univ_out_params
 universe output parameters for a type class

## unused_variables_ignore_fn
 Marks a function of type `Lean.Linter.IgnoreFunction` for suppressing unused variable warnings
Adds the `@[{builtin_}unused_variables_ignore_fn]` attribute, which is applied
to declarations of type `IgnoreFunction` for use by the unused variables linter.

## use_set_notation_for_order
 use set notation for order operations on this type
The `@[use_set_notation_for_order]` attribute marks that order operations on the given type
should use set-style notation. For example, `⊆` for `≤` and `∪` for `⊔`.
This affects both elaboration and delaboration.

## variable_alias
 Attribute to record aliases for the `variable?` command.
Attribute to record aliases for the `variable?` command. Aliases are structures that have no
fields, and additional typeclasses are recorded as _arguments_ to the structure.

Example:
```lean
@[variable_alias]
structure VectorSpace (k V : Type*)
  [Field k] [AddCommGroup V] [Module k V]
```
Then `variable? [VectorSpace k V]` ensures that these three typeclasses are present in
the current scope. Notice that it's looking at the arguments to the `VectorSpace` type
constructor. You should not have any fields in `variable_alias` structures.

Notice that `VectorSpace` is not a class; the `variable?` command allows non-classes with the
`variable_alias` attribute to use instance binders.

## vcgen_rintro
 register a rule by which `vcgen` destructures a binder while introducing binders

## vcgen_simp
 simp theorems used by vcgen

## weak_specialize
 mark type for weak specialization: instances are only specialized when another argument already triggers specialization
Marks a type for weak specialization: Parameters of this type are only specialized when
another argument already triggers specialization. Unlike `@[nospecialize]`, if specialization
happens for other reasons, parameters of this type will participate in the specialization
rather than being ignored.

## wf_preprocess
 simp lemma used in the preprocessing of well-founded recursive function definitions, in particular to add additional hypotheses to the context. Also see `wfParam`.

## widget_module
 Registers a widget module. Its type must implement Lean.Widget.ToModule.
Registers a widget module. Its type must implement `Lean.Widget.ToModule`.

## wikidataTag
 Apply a Wikidata identifier to a declaration.

## zify_simps
 The simpset `zify_simps` is used by the tactic `zify` to move expressions from `ℕ` to `ℤ`
which gives a well-behaved subtraction.
The simpset `zify_simps` is used by the tactic `zify` to move expressions from `ℕ` to `ℤ`
which gives a well-behaved subtraction.

## zify_simps_proc
 simproc set for zify_simps_proc
Simplification procedure

