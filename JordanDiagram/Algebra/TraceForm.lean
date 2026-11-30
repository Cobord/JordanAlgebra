module

public import JordanDiagram.Algebra.BaseChange
public import Jordan.FormallyReal
public import Mathlib.LinearAlgebra.Trace

/-!
# The trace form of a Jordan algebra

For a Jordan algebra `A` over `R`, the trace form is `τ(x, y) = tr(L_{x ∘ y})` (`traceForm`), with
`L_z` left multiplication by `z`: the product `mul : A → End(A)` followed by `trace ∘ mul`. It is
symmetric (`traceForm_comm`).

* `traceForm_jordanAut`: `τ` is invariant under every Jordan automorphism, since
  `L_{g z} = g L_z g⁻¹`.
* `traceForm_tmul`: for `A` finite free, the trace form of `S ⊗ A` over `S` is the scalar extension
  of `τ`. So `τ` is invariant under `Aut(S ⊗ A)` for every `S` in the sense that the scalar extension
  of `τ` is.
* `isFormallyReal_of_traceForm_pos`: over an ordered ring, a Jordan algebra whose trace form is
  positive on nonzero vectors is formally real, because `∑ τ(xᵢ, xᵢ) = tr(L_{∑ xᵢ²})`.
-/

@[expose] public noncomputable section

open TensorProduct

namespace JordanAlgebra

variable (R : Type*) [CommRing R] (A : Type*) [JordanAlgebra R A]

/-- The trace form `τ(x, y) = tr(L_{x ∘ y})`: the product `mul : A → End(A)`, followed by the
composite `trace ∘ mul : A → R`, `z ↦ tr(L_z)`. -/
def traceForm : LinearMap.BilinForm R A :=
  LinearMap.llcomp R A A R (LinearMap.trace R A ∘ₗ LinearMap.mul R A) ∘ₗ LinearMap.mul R A

variable {R A}

theorem traceForm_apply (x y : A) :
    traceForm R A x y = LinearMap.trace R A (LinearMap.mulLeft R (x * y)) := rfl

theorem traceForm_comm (x y : A) : traceForm R A x y = traceForm R A y x := by
  rw [traceForm_apply, traceForm_apply, jordan_mul_comm]

/-- Left multiplication by `g z` is `L_z` conjugated by `g`. -/
theorem mulLeft_jordanAut (g : jordanAut R A) (z : A) :
    LinearMap.mulLeft R (g z) = (g : A ≃ₗ[R] A).conj (LinearMap.mulLeft R z) := by
  ext w
  simp only [LinearMap.mulLeft_apply, LinearEquiv.conj_apply, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply]
  conv_lhs => rw [← (g : A ≃ₗ[R] A).apply_symm_apply w]
  exact (g.2 z _).symm

/-- **Invariance**: the trace form is invariant under every Jordan automorphism. -/
theorem traceForm_jordanAut (g : jordanAut R A) (x y : A) :
    traceForm R A (g x) (g y) = traceForm R A x y := by
  rw [traceForm_apply, traceForm_apply, ← g.2 x y, mulLeft_jordanAut, LinearMap.trace_conj']

section BaseChange

variable [Invertible (2 : R)] (S : Type*) [CommRing S] [Algebra R S]

theorem mulLeft_tmul (s : S) (c : A) :
    LinearMap.mulLeft S (s ⊗ₜ[R] c : S ⊗[R] A) = s • (LinearMap.mulLeft R c).baseChange S := by
  ext b
  simp [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul, smul_tmul']

/-- **Scalar extension**: for `A` finite free, the trace form of `S ⊗ A` is the scalar extension
of the trace form of `A`. -/
theorem traceForm_tmul [Module.Free R A] [Module.Finite R A] (s t : S) (a b : A) :
    traceForm S (S ⊗[R] A) (s ⊗ₜ a) (t ⊗ₜ b) = s * t * algebraMap R S (traceForm R A a b) := by
  rw [traceForm_apply, Algebra.TensorProduct.tmul_mul_tmul, mulLeft_tmul, map_smul,
    LinearMap.trace_baseChange, smul_eq_mul]
  rfl

end BaseChange

/-- **Positivity gives formal reality**: over an ordered ring, if `τ(x, x) > 0` for every nonzero
`x`, then `A` is formally real. -/
theorem isFormallyReal_of_traceForm_pos {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedAddMonoid R] [JordanAlgebra R A]
    (hpos : ∀ x : A, x ≠ 0 → 0 < traceForm R A x x) : IsFormallyReal R A := by
  refine ⟨fun {ι} _ x hx i => ?_⟩
  by_contra hi
  set f := LinearMap.trace R A ∘ₗ LinearMap.mul R A
  have hsum : ∑ j, traceForm R A (x j) (x j) = 0 := by
    change ∑ j, f (x j * x j) = 0
    rw [← map_sum, hx, map_zero]
  have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ traceForm R A (x j) (x j) := fun j _ => by
    by_cases hj : x j = 0
    · rw [hj, map_zero]
    · exact (hpos _ hj).le
  have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum i (Finset.mem_univ i)
  exact (hpos _ hi).ne' this

end JordanAlgebra
