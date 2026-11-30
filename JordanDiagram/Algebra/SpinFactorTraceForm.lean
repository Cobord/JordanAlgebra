module

public import JordanDiagram.Algebra.TraceForm
public import Jordan.SpinFactor
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Trace

/-!
# The trace form of a spin factor

For the spin factor of a symmetric form `B` on a finite free module `V` of rank `n`, left
multiplication is `L_{(v, r)}(w, s) = (r w + s v, r s + B(v, w))`. Its diagonal part is `r` times the
identity, and its off-diagonal parts `s ↦ s v` and `w ↦ B(v, w)` have trace `0`. So
`tr L_{(v, r)} = (n + 1) r` (`trace_mulLeft`), and the trace form is `(n + 1)` times the scalar part
of the product, `τ((v, r), (w, s)) = (n + 1) (r s + B(v, w))` (`traceForm_eq`).

Over an ordered ring the trace form is positive on nonzero vectors exactly when `B` is
(`traceForm_pos_iff`).
-/

@[expose] public noncomputable section

open Module

namespace SpinFactor

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (B : LinearMap.BilinForm R V)

instance [Module.Free R V] : Module.Free R (SpinFactor R V B) :=
  inferInstanceAs (Module.Free R (V × R))

instance [Module.Finite R V] : Module.Finite R (SpinFactor R V B) :=
  inferInstanceAs (Module.Finite R (V × R))

/-- The identification of the spin factor with `V × R` as a module. -/
def toProd : SpinFactor R V B ≃ₗ[R] V × R := LinearEquiv.refl R (V × R)

variable [Nontrivial R] [Module.Free R V] [Module.Finite R V]

/-- `tr L_{(v, r)} = (n + 1) r`. -/
theorem trace_mulLeft (z : SpinFactor R V B) :
    LinearMap.trace R (SpinFactor R V B) (LinearMap.mulLeft R z) =
      ((finrank R V : R) + 1) * z.2 := by
  rw [← LinearMap.trace_conj' (LinearMap.mulLeft R z) (toProd B)]
  have h : (toProd B).conj (LinearMap.mulLeft R z) =
      z.2 • LinearMap.id + (LinearMap.inl R V R ∘ₗ LinearMap.smulRight LinearMap.id z.1) ∘ₗ
        LinearMap.snd R V R + (LinearMap.inr R V R ∘ₗ B z.1) ∘ₗ LinearMap.fst R V R := by
    refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · change (z * (show SpinFactor R V B from x)).1 = _
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply,
        LinearMap.smulRight_apply, LinearMap.inl_apply, LinearMap.inr_apply, Prod.fst_add,
        Prod.smul_fst, add_zero]
      exact mul_fst B z x
    · change (z * (show SpinFactor R V B from x)).2 = _
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply,
        LinearMap.smulRight_apply, LinearMap.inl_apply, LinearMap.inr_apply, Prod.snd_add,
        Prod.smul_snd, smul_eq_mul]
      exact (mul_snd B z x).trans (by rw [add_zero, add_comm])
  rw [h, map_add, map_add, map_smul, LinearMap.trace_id,
    LinearMap.trace_comp_comm' (LinearMap.snd R V R),
    LinearMap.trace_comp_comm' (LinearMap.fst R V R)]
  simp only [← LinearMap.comp_assoc, LinearMap.snd_comp_inl, LinearMap.fst_comp_inr,
    LinearMap.zero_comp, map_zero, add_zero, Module.finrank_prod, Module.finrank_self,
    smul_eq_mul]
  push_cast
  ring

variable {B} (hB : B.IsSymm)

/-- **The trace form of a spin factor**: `τ((v, r), (w, s)) = (n + 1) (r s + B(v, w))`. -/
theorem traceForm_eq (z w : SpinFactor R V B) :
    letI := jordanAlgebra B hB
    JordanAlgebra.traceForm R (SpinFactor R V B) z w =
      ((finrank R V : R) + 1) * (B z.1 w.1 + z.2 * w.2) := by
  let := jordanAlgebra B hB
  rw [JordanAlgebra.traceForm_apply, trace_mulLeft]
  rfl

omit [Nontrivial R] in
/-- **Positivity of the trace form of a spin factor**: over an ordered ring, the trace form is
positive on nonzero vectors exactly when `B` is. -/
theorem traceForm_pos_iff [LinearOrder R] [IsStrictOrderedRing R] :
    letI := jordanAlgebra B hB
    (∀ z : SpinFactor R V B, z ≠ 0 → 0 < JordanAlgebra.traceForm R (SpinFactor R V B) z z) ↔
      ∀ v : V, v ≠ 0 → 0 < B v v := by
  let := jordanAlgebra B hB
  have hn : (0 : R) < (finrank R V : R) + 1 := by positivity
  simp only [traceForm_eq hB]
  constructor
  · intro h v hv
    have := h (mk B v 0) (fun h0 => hv (congrArg Prod.fst h0))
    simp only [mk_fst, mk_snd, mul_zero, add_zero] at this
    exact pos_of_mul_pos_right this hn.le
  · intro h z hz
    refine mul_pos hn ?_
    by_cases hv : z.1 = 0
    · have hr : z.2 ≠ 0 := fun hr => hz (Prod.ext hv hr)
      rw [hv, map_zero, zero_add]
      exact mul_self_pos.2 hr
    · exact add_pos_of_pos_of_nonneg (h _ hv) (mul_self_nonneg _)

end SpinFactor
