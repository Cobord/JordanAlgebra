module

public import JordanDiagram.Diagram.MaximalFinite
public import JordanDiagram.Algebra.TraceForm
public import JordanDiagram.Algebra.StabilizerFinite
public import JordanDiagram.Algebra.DyadicFinite

/-!
# Finite lattice stabilizers from the trace form

For a finite free Jordan algebra `A` over `Z[1/2]` whose trace form `τ(x, y) = tr(L_{x ∘ y})` is
positive on nonzero vectors, `τ` is an invariant positive form for `Aut(A)`. So the stabilizer of
every finitely generated spanning subgroup of `A` is finite, and the maximal finite subgroups of
`Aut(A)` are the maximal such stabilizers (`ZHalf.finite_stabilizer_of_traceForm`,
`ZHalf.maximal_finite_iff_of_traceForm`).

For a diagram with injective terminal maps, `G_F(Z[1/2])` acts faithfully on the terminal algebra
by Jordan automorphisms, so the same holds for `G_F(Z[1/2])` when the trace form of the terminal
algebra is positive (`JordanDiagram.finite_stabilizer_of_traceForm`,
`JordanDiagram.maximal_finite_iff_of_traceForm`).
-/

@[expose] public noncomputable section

open JordanAlgebra

namespace ZHalf

variable (A : Type*) [JordanAlgebra ZHalf A]

/-- The trace form with rational values, as a biadditive form. -/
def traceFormRat : A →+ A →+ ℚ where
  toFun x := toRat.toAddMonoidHom.comp (traceForm ZHalf A x).toAddMonoidHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

variable {A}

theorem traceFormRat_apply (x y : A) : traceFormRat A x y = toRat (traceForm ZHalf A x y) := rfl

/-- **Finite lattice stabilizers from the trace form.** -/
theorem finite_stabilizer_of_traceForm [Module.Free ZHalf A]
    (hpos : ∀ x : A, x ≠ 0 → 0 < toRat (traceForm ZHalf A x x)) {L : Submodule ℤ A}
    (hL : IsFGSpanning L) : Finite (stabilizer (jordanAut ZHalf A).subtype L) :=
  finite_stabilizer_of_form Subtype.val_injective (traceFormRat A) hpos
    (fun g x y => congrArg toRat (traceForm_jordanAut g x y)) hL

/-- **Maximal finite subgroups from the trace form**: they are the maximal lattice stabilizers. -/
theorem maximal_finite_iff_of_traceForm [Module.Free ZHalf A] [Module.Finite ZHalf A]
    (hpos : ∀ x : A, x ≠ 0 → 0 < toRat (traceForm ZHalf A x x)) (K : Subgroup (jordanAut ZHalf A)) :
    Maximal (fun K : Subgroup (jordanAut ZHalf A) => Finite K) K ↔
      Maximal (fun K : Subgroup (jordanAut ZHalf A) =>
        ∃ L, IsFGSpanning L ∧ K = stabilizer (jordanAut ZHalf A).subtype L) K :=
  maximal_finite_iff_of_form Subtype.val_injective (traceFormRat A) hpos
    (fun g x y => congrArg toRat (traceForm_jordanAut g x y)) K

end ZHalf

namespace JordanDiagram

universe v w w'

open CategoryTheory TerminallyPointed ZHalf

variable {I : Type w} [Category.{w'} I] [TerminallyPointed I] (F : JordanDiagram.{0, v} ZHalf I)

theorem traceForm_terminalRep (g : F.autGroup) (x y : F.TerminalJordanAlgebra) :
    traceForm ZHalf F.TerminalJordanAlgebra (F.terminalRep g x) (F.terminalRep g y) =
      traceForm ZHalf F.TerminalJordanAlgebra x y :=
  traceForm_jordanAut (ev F g) x y

variable {F}

/-- **Finite lattice stabilizers in a diagram group from the trace form**: for injective terminal
maps and a terminal algebra whose trace form is positive on nonzero vectors, the stabilizer in
`G_F(Z[1/2])` of every finitely generated spanning subgroup of the terminal algebra is finite. -/
theorem finite_stabilizer_of_traceForm [Module.Free ZHalf F.TerminalJordanAlgebra]
    (hν : ∀ i, Function.Injective (F.ν i))
    (hpos : ∀ x : F.TerminalJordanAlgebra, x ≠ 0 →
      0 < toRat (traceForm ZHalf F.TerminalJordanAlgebra x x))
    {L : Submodule ℤ F.TerminalJordanAlgebra} (hL : IsFGSpanning L) :
    Finite (stabilizer F.terminalRep L) :=
  finite_stabilizer_of_form (F.terminalRep_injective hν) (traceFormRat _) hpos
    (fun g x y => congrArg toRat (F.traceForm_terminalRep g x y)) hL

/-- **Maximal finite subgroups of a diagram group from the trace form**: under the same
hypotheses, the maximal finite subgroups of `G_F(Z[1/2])` are the maximal lattice stabilizers. -/
theorem maximal_finite_iff_of_traceForm [Module.Free ZHalf F.TerminalJordanAlgebra]
    [Module.Finite ZHalf F.TerminalJordanAlgebra] (hν : ∀ i, Function.Injective (F.ν i))
    (hpos : ∀ x : F.TerminalJordanAlgebra, x ≠ 0 →
      0 < toRat (traceForm ZHalf F.TerminalJordanAlgebra x x)) (K : Subgroup F.autGroup) :
    Maximal (fun K : Subgroup F.autGroup => Finite K) K ↔
      Maximal (fun K : Subgroup F.autGroup =>
        ∃ L, IsFGSpanning L ∧ K = stabilizer F.terminalRep L) K :=
  maximal_finite_iff_of_form (F.terminalRep_injective hν) (traceFormRat _) hpos
    (fun g x y => congrArg toRat (F.traceForm_terminalRep g x y)) K

end JordanDiagram
