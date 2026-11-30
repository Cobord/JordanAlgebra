module

public import JordanDiagram

/-!
# Challenge: trusted statements of the main results of `JordanDiagram`

This file is the **trusted specification** checked by `comparator` (see `README.md` in this
folder). Every theorem here is stated with `sorry`; `JordanDiagramCheck/Solution.lean` must prove
exactly the same statements, using only the axioms `propext`, `Quot.sound`, `Classical.choice`.

The statements use the definitions of the `JordanDiagram` library (diagrams, `autGroup`,
`derAlgebra`, `ev`, …), which are part of the trusted import closure. Where possible a result is
stated in elementary terms rather than through a library construction: the description of
spin-factor automorphisms, for instance, is "every automorphism of `J(V, B)` has the form
`(v, r) ↦ (g v, r)` for an isometry `g`", which does not depend on how `autEquivOrthogonal` is
built.

Review this file, not `Solution.lean`: if these statements say what is intended, a passing
`comparator` run certifies the formalization of them.
-/

@[expose] public section

-- The `sorry`s below are the intended placeholders of the challenge; silence their warnings.
set_option warn.sorry false

universe u u' v w w'

open CategoryTheory TerminallyPointed JordanAlgebra TensorProduct

namespace JordanDiagramCheck

section Diagram

variable {R : Type u} [CommRing R] {I : Type w} [Category.{w'} I] [TerminallyPointed I]

/-- **Terminal determination**. If the terminal maps are injective, terminal
evaluation `G_F(R) → Aut(J)` is injective with image the intersection of the stabilizers of the
images `Aᵢ = νᵢ(F(i))`. -/
theorem terminal_determination (F : JordanDiagram.{u, v} R I)
    (hν : ∀ i, Function.Injective (F.ν i)) :
    Function.Injective (JordanDiagram.ev F) ∧
      ∀ h : jordanAut R F.TerminalJordanAlgebra, h ∈ (JordanDiagram.ev F).range ↔
        ∀ i, h '' F.image i = F.image i := by
  sorry

/-- **Terminal determination for derivations**. If the terminal maps are injective, terminal
evaluation on compatible derivations is injective with image `{D : D(Aᵢ) ⊆ Aᵢ for every i}`. -/
theorem compatible_derivations (F : JordanDiagram.{u, v} R I)
    (hν : ∀ i, Function.Injective (F.ν i)) :
    Function.Injective (JordanDiagram.evDer F) ∧
      Set.range (JordanDiagram.evDer F) =
        {d : JordanDerivation R F.TerminalJordanAlgebra | ∀ i, ∀ y ∈ F.image i, d y ∈ F.image i} := by
  sorry

/-- **Wedges**. For a wedge `I⁺ = I₁⁺ ∪ I₂⁺`, restriction to the two halves is
injective with image the pairs agreeing at the terminal dot. -/
theorem wedge (F : JordanDiagram.{u, v} R I) {P₁ P₂ : ObjectProperty I}
    (hW : JordanDiagram.IsWedge P₁ P₂) :
    Function.Injective (JordanDiagram.wedgeHom (F := F) P₁ P₂) ∧
      Set.range (JordanDiagram.wedgeHom (F := F) P₁ P₂) =
        {p | p.1.1 ⟨top, hW.top₁⟩ = p.2.1 ⟨top, hW.top₂⟩} := by
  sorry

/-- **Terminal determination for isomorphisms**. If the terminal maps of
`F` and `F'` are injective, isomorphisms `F ≅ F'` correspond to Jordan isomorphisms `J ≃ J'`
carrying every `Aᵢ` onto `A'ᵢ`. -/
theorem iso_terminal_determination (F F' : JordanDiagram.{u, v} R I)
    (hν : ∀ i, Function.Injective (F.ν i)) (hν' : ∀ i, Function.Injective (F'.ν i)) :
    Nonempty (JordanDiagram.DiagramIso F F' ≃
      {h : F.TerminalJordanAlgebra ≃ⱼ[R] F'.TerminalJordanAlgebra // ∀ i, h '' F.image i = F'.image i}) := by
  sorry

/-- **Finite detector criterion** for generating configurations. A finite, `G_F(R)`-stable,
Jordan-generating subset `X` of the terminal algebra bounds `|G_F(R)|` by `|X|!`. -/
theorem finite_detector (F : JordanDiagram.{u, v} R I)
    (hν : ∀ i, Function.Injective (F.ν i)) {X : Set F.TerminalJordanAlgebra} [Finite X]
    (hX : ∀ g : F.autGroup, ∀ x ∈ X, JordanDiagram.ev F g x ∈ X)
    (hgen : NonUnitalAlgebra.adjoin R X = ⊤) :
    Finite F.autGroup ∧ Nat.card F.autGroup ≤ (Nat.card X).factorial := by
  sorry

end Diagram

section ScalarExtension

variable {R : Type u} [CommRing R] [Invertible (2 : R)] {A : Type v} [JordanAlgebra R A]
variable (S : Type u') [CommRing S] [Algebra R S]

/-- **Scalar extension**. With `2` invertible in `R`, the product on `S ⊗[R] A` is
commutative and satisfies the Jordan identity. Stated for Mathlib's product on the tensor
product, independently of the library's `JordanAlgebra` instance. -/
theorem scalar_extension (x y : S ⊗[R] A) :
    x * y = y * x ∧ x * x * (x * y) = x * (x * x * y) := by
  sorry

end ScalarExtension

section Functor

variable {R : Type u} [CommRing R] [Invertible (2 : R)] {I : Type w} [Category.{w'} I]
variable (F : JordanDiagram.{u, v} R I)
variable {S T U : Type u'} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
  [CommRing U] [Algebra R U]

/-- **Functor laws for `G_F`**, and compatibility with `G_F(R) → G_F(S)`. -/
theorem autMap_functor (φ : S →ₐ[R] T) (χ : T →ₐ[R] U) :
    JordanDiagram.autMap F (AlgHom.id R S) = MonoidHom.id _ ∧
      JordanDiagram.autMap F (χ.comp φ) =
        (JordanDiagram.autMap F χ).comp (JordanDiagram.autMap F φ) ∧
      (JordanDiagram.autMap F φ).comp (JordanDiagram.autBaseChange S F) =
        JordanDiagram.autBaseChange T F := by
  sorry

/-- **Products of base rings**: `G_F` turns a product of base rings into a product of groups,
`(G_F(fst), G_F(snd)) : G_F(S × S') → G_F(S) × G_F(S')` being bijective. -/
theorem product_base_rings (S S' : Type u') [CommRing S] [Algebra R S] [CommRing S']
    [Algebra R S'] :
    Function.Bijective ((JordanDiagram.autMap F (AlgHom.fst R S S')).prod
      (JordanDiagram.autMap F (AlgHom.snd R S S'))) := by
  sorry

/-- **Specialization from power series**. Let every node of `F` be finite free and `S` be
torsion-free. For the constant-term map `S⟦X⟧ → S`, the kernel of `G_F(S⟦X⟧) → G_F(S)` is
torsion-free, so every finite subgroup of `G_F(S⟦X⟧)` embeds in `G_F(S)`; and the map is split
by the inclusion of constant series. -/
theorem power_series_specialization (S : Type u') [CommRing S] [Algebra R S]
    [IsAddTorsionFree S] [∀ i, Module.Free R (F.obj i)] [∀ i, Module.Finite R (F.obj i)] :
    (∀ g : (F.baseChange (PowerSeries S)).autGroup,
      JordanDiagram.autMap F (JordanDiagram.constCoeffAlg (R := R) S) g = 1 →
        ∀ k ≠ 0, g ^ k = 1 → g = 1) ∧
    (∀ H : Subgroup (F.baseChange (PowerSeries S)).autGroup, Finite H →
      Set.InjOn (JordanDiagram.autMap F (JordanDiagram.constCoeffAlg (R := R) S)) H) ∧
    (JordanDiagram.autMap F (JordanDiagram.constCoeffAlg (R := R) S)).comp
      (JordanDiagram.autMap F (JordanDiagram.constAlg S)) = MonoidHom.id _ := by
  sorry

/-- **Functor laws for `g_F`**, with brackets preserved. -/
theorem derMap_functor (φ : S →ₐ[R] T) (χ : T →ₐ[R] U) :
    JordanDiagram.derMap F (AlgHom.id R S) = LieRingHom.id ∧
      JordanDiagram.derMap F (χ.comp φ) =
        (JordanDiagram.derMap F χ).comp (JordanDiagram.derMap F φ) ∧
      ∀ D E, JordanDiagram.derMap F φ ⁅D, E⁆ =
        ⁅JordanDiagram.derMap F φ D, JordanDiagram.derMap F φ E⁆ := by
  sorry

/-- **Injectivity of the comparison map**. If every `F(i) → S ⊗ F(i)` is injective, so is
`G_F(R) → G_F(S)`. -/
theorem comparison_injective
    (h : ∀ i, Function.Injective (fun a : F.obj i => (1 : S) ⊗ₜ[R] a)) :
    Function.Injective (JordanDiagram.autBaseChange S F) := by
  sorry

/-- **Image of the comparison map**. If every `a ↦ 1 ⊗ a` is injective, the image of
`G_F(R) → G_F(S)` is the set of automorphisms preserving every `1 ⊗ F(i)`. -/
theorem comparison_image
    (h : ∀ i, Function.Injective (fun a : F.obj i => (1 : S) ⊗ₜ[R] a)) :
    Set.range (JordanDiagram.autBaseChange S F) =
      {g | ∀ i, g.1 i '' Set.range (fun a : F.obj i => (1 : S) ⊗ₜ[R] a) =
        Set.range (fun a : F.obj i => (1 : S) ⊗ₜ[R] a)} := by
  sorry

/-- **Finite subgroups embed under the comparison map**. If every `F(i) → S ⊗ F(i)` is injective,
every subgroup `H` of `G_F(R)`, finite ones in particular, is isomorphic to its image in `G_F(S)`,
which has the same order. -/
theorem comparison_subgroups
    (h : ∀ i, Function.Injective (fun a : F.obj i => (1 : S) ⊗ₜ[R] a)) (H : Subgroup F.autGroup) :
    Nonempty (H ≃* H.map (JordanDiagram.autBaseChange S F)) ∧
      Nat.card (H.map (JordanDiagram.autBaseChange S F)) = Nat.card H := by
  sorry

/-- **Square-zero automorphisms and their commutators**. For a diagram `G` over `K`, `e ∈ K` with
`e² = 0` and a compatible derivation `D`, the family `x ↦ x + e Dᵢ(x)` is a diagram automorphism;
for `e² = e'² = 0` the commutator of `1 + e D` and `1 + e' D'` is `1 + e e' [D, D']`. -/
theorem square_zero_automorphisms {K : Type u} [CommRing K] (G : JordanDiagram.{u, v} K I) :
    (∀ e : K, e * e = 0 → ∀ D : G.derAlgebra,
      ∃ g : G.autGroup, ∀ i x, g.1 i x = x + e • D.1 i x) ∧
    (∀ e e' : K, e * e = 0 → e' * e' = 0 → ∀ (D D' : G.derAlgebra) (g g' : G.autGroup),
      (∀ i x, g.1 i x = x + e • D.1 i x) → (∀ i x, g'.1 i x = x + e' • D'.1 i x) →
        ∀ i x, (g * g' * g⁻¹ * g'⁻¹).1 i x = x + (e * e') • (⁅D, D'⁆ : G.derAlgebra).1 i x) := by
  sorry

/-- **The Lie algebra of `G_F` via dual numbers**. `D ↦ 1 + ε D` is an isomorphism of abelian
groups from `g_F(S)` onto the kernel of the reduction `G_F(S[ε]) → G_F(S)`, `ε ↦ 0`, where `D` is
extended `S[ε]`-linearly. -/
theorem lie_algebra_dual_numbers (S : Type u') [CommRing S] [Algebra R S] :
    ∃ e : (F.baseChange S).derAlgebra ≃+
        Additive (JordanDiagram.autMap F (TrivSqZeroExt.fstHom R S S)).ker,
      ∀ D i x, (e D).toMul.1.1 i x =
        x + (DualNumber.eps : DualNumber S) •
          (JordanDiagram.derMap F (TrivSqZeroExt.inlAlgHom R S S) D).1 i x := by
  sorry

end Functor

section Family

variable {R : Type u} [CommRing R] {I : Type w} [Category.{w'} I]

/-- **`G_F` and `g_F` for families of diagrams over varying base rings**. For a family with
coherent base-change maps `β_φ`, `G_F(φ)(g)` is characterized by `G_F(φ)(g) ∘ β_φ = β_φ ∘ g` (and
likewise for `g_F`), and `G_F`, `g_F` satisfy the functor laws. -/
theorem family_functor (F : JordanDiagram.DiagramFamily.{u, u', v} R I)
    {S T U : CommAlgCat.{u'} R} (φ : S ⟶ T) (χ : T ⟶ U) :
    (∀ g i x, (F.autMap φ g).1 i (F.β φ i x) = F.β φ i (g.1 i x)) ∧
      (∀ D i x, (F.derMap φ D).1 i (F.β φ i x) = F.β φ i (D.1 i x)) ∧
      F.autMap (𝟙 S) = MonoidHom.id _ ∧ F.autMap (φ ≫ χ) = (F.autMap χ).comp (F.autMap φ) ∧
      F.derMap (𝟙 S) = LieRingHom.id ∧ F.derMap (φ ≫ χ) = (F.derMap χ).comp (F.derMap φ) := by
  sorry

/-- **The family of scalar extensions** `S ↦ S ⊗[R] F` of one diagram, with `β_φ = φ ⊗ 1`, has
the `G_F` and `g_F` of scalar extension. -/
theorem baseChangeFamily_functor [Invertible (2 : R)] (F : JordanDiagram.{u, v} R I)
    {S T : CommAlgCat.{u'} R} (φ : S ⟶ T) :
    (JordanDiagram.baseChangeFamily F).autMap φ = JordanDiagram.autMap F φ.hom ∧
      (JordanDiagram.baseChangeFamily F).derMap φ = JordanDiagram.derMap F φ.hom := by
  sorry

/-- **Every family is a scalar extension of its fiber over the base**: the coherence map along
`ι_S : R → S` identifies `F_S` with `S ⊗[R] F_R`, as diagrams, via `1 ⊗ a ↦ β_{ι_S}(a)`. -/
theorem family_base [Invertible (2 : R)] (F : JordanDiagram.DiagramFamily.{u, u, max u v} R I)
    (S : CommAlgCat.{u} R) :
    ∃ θ : JordanDiagram.DiagramIso ((F.base).baseChange S) (F.obj S),
      ∀ i a, θ.app i ((1 : S) ⊗ₜ[R] a) = F.β (JordanDiagram.unitHom R S) i a := by
  sorry

/-- **Ordered scalars and injective morphisms**: an injective morphism of ordered scalars carries
the positives of the source onto a coinitial subset of the positives of the target. -/
theorem ordered_coinitial [LinearOrder R] [Invertible (2 : R)]
    {A B : JordanDiagram.OrdScalar.{u, u'} R} (f : A ⟶ B) (hf : Function.Injective f.hom)
    (s : B) (hs : 0 < s) : ∃ r : A, 0 < r ∧ 0 < f.hom r ∧ f.hom r < s := by
  sorry

/-- **Power series as ordered scalars**. In the lowest-coefficient order on `A⟦t⟧`, `t` is a
positive infinitesimal. The constant-term map `A⟦t⟧ → A` is a morphism of ordered scalars, while
(for `2` invertible) there is no morphism `A → A⟦t⟧`: `A` is not initial. -/
theorem ordered_power_series {A : Type u} [CommRing A] [LinearOrder A] [IsStrictOrderedRing A]
    [Invertible (2 : A)] :
    (0 : PowerSeriesLC A) < JordanDiagram.PowerSeriesLC.t ∧
      (∀ a : A, 0 < a → JordanDiagram.PowerSeriesLC.t < algebraMap A (PowerSeriesLC A) a) ∧
      (∃ f : JordanDiagram.PowerSeriesLC.ordScalar A ⟶ JordanDiagram.PowerSeriesLC.baseObj A,
        ∀ x, f.hom x = PowerSeries.constantCoeff (PowerSeriesLC.toPowerSeries A x)) ∧
      IsEmpty (JordanDiagram.PowerSeriesLC.baseObj A ⟶ JordanDiagram.PowerSeriesLC.ordScalar A) := by
  sorry

/-- **Ordered scalars**. `G_F` and `g_F` restricted to the ordered scalar category act on a
continuous order-preserving morphism through its underlying algebra homomorphism. -/
theorem ordered_restriction [LinearOrder R] [Invertible (2 : R)] (F : JordanDiagram.{u, v} R I)
    {A B : JordanDiagram.OrdScalar.{u, u'} R} (f : A ⟶ B) :
    (JordanDiagram.orderedAutFunctor F).map f = GrpCat.ofHom (JordanDiagram.autMap F f.hom) ∧
      (JordanDiagram.orderedDerFunctor F).map f =
        LieRingCat.ofHom (JordanDiagram.derMap F f.hom) := by
  sorry

end Family

section SpinFactor

variable {R : Type u} [CommRing R] [Invertible (2 : R)] {V : Type v} [AddCommGroup V]
  [Module R V] [Module.Free R V] (B : LinearMap.BilinForm R V) [Fact B.IsSymm]

open SpinFactor in
/-- **Spin-factor automorphisms**. For `V` free and `B` any symmetric bilinear form, every Jordan
automorphism of the spin factor `J(V, B) = V × R` is `(v, r) ↦ (g v, r)` for an isometry `g`. -/
theorem spinFactor_aut (a : jordanAut R (SpinFactor R V B)) :
    ∃ g : V ≃ₗ[R] V, (∀ v w, B (g v) (g w) = B v w) ∧ ∀ z : SpinFactor R V B,
      a z = SpinFactor.mk B (g z.1) z.2 := by
  sorry

open SpinFactor in
/-- **Spin-factor derivations**. Every derivation of `J(V, B)` is `(v, r) ↦ (X v, 0)` for a
`B`-skew `X`. -/
theorem spinFactor_der (d : JordanDerivation R (SpinFactor R V B)) :
    ∃ X : V →ₗ[R] V, (∀ v w, B (X v) w + B v (X w) = 0) ∧ ∀ z : SpinFactor R V B,
      d z = SpinFactor.mk B (X z.1) 0 := by
  sorry

end SpinFactor

open SpinFactor in
/-- **Orthogonal splitting** (one nonsingular member). For a symmetric form `B` nonsingular on
`W`, the stabilizer of `W` in `O(V, B)` is `O(W, B) × O(W⊥, B)`. No freeness or
`2`-invertibility needed. -/
theorem orthogonal_splitting {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
    (B : LinearMap.BilinForm R V) (hB : B.IsSymm) (W : Submodule R V)
    (hW : IsNonsingularOn B W) :
    Nonempty (stabSub B W ≃*
      orthogonalGroup (B.restrict W) × orthogonalGroup (B.restrict (B.orthogonal W))) := by
  sorry

open SpinFactor in
/-- **Orthogonal flags**. Let `V = ⨁ⱼ Uⱼ` be an internal direct sum of mutually `B`-orthogonal
submodules, indexed by a finite linear order, with `B` nondegenerate on each piece. The stabilizer
in `O(V, B)` of the flag `W_j = ⨆_{i ≤ j} Uᵢ` is `∏ⱼ O(Uⱼ, B)`, by restriction to the pieces. -/
theorem orthogonal_flag {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
    {ι : Type w} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (B : LinearMap.BilinForm R V) (U : ι → Submodule R V) (hU : DirectSum.IsInternal U)
    (hO : ∀ i j, i ≠ j → ∀ u ∈ U i, ∀ w ∈ U j, B u w = 0)
    (hN : ∀ i, ∀ u ∈ U i, (∀ w ∈ U i, B u w = 0) → u = 0) :
    ∃ e : stabFamily B (fun j => ⨆ i : {i : ι // i ≤ j}, U i) ≃*
        ∀ j, orthogonalGroup (B.restrict (U j)),
      ∀ g j (u : U j), ((e g j : U j ≃ₗ[R] U j) u : V) =
        ((g : orthogonalGroup B) : V ≃ₗ[R] V) u := by
  sorry

/-- **Isomorphism of orthogonal flags**. Two orthogonal decompositions with nondegenerate pieces,
indexed by the same finite linear order, have isometric flags (an isometry `V ≃ V'` carrying
every `W_j = ⨆_{i ≤ j} Uᵢ` onto `W'_j`) exactly when the pieces `Uᵢ`, `U'ᵢ` are pairwise
isometric. -/
theorem orthogonal_flag_iso {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
    {V' : Type v} [AddCommGroup V'] [Module R V'] {ι : Type w} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] (B : LinearMap.BilinForm R V) (B' : LinearMap.BilinForm R V')
    (U : ι → Submodule R V) (U' : ι → Submodule R V') (hU : DirectSum.IsInternal U)
    (hU' : DirectSum.IsInternal U')
    (hO : ∀ i j, i ≠ j → ∀ u ∈ U i, ∀ w ∈ U j, B u w = 0)
    (hO' : ∀ i j, i ≠ j → ∀ u ∈ U' i, ∀ w ∈ U' j, B' u w = 0)
    (hN : ∀ i, ∀ u ∈ U i, (∀ w ∈ U i, B u w = 0) → u = 0)
    (hN' : ∀ i, ∀ u ∈ U' i, (∀ w ∈ U' i, B' u w = 0) → u = 0) :
    (∃ g : V ≃ₗ[R] V', (∀ v w, B' (g v) (g w) = B v w) ∧
        ∀ j v, g v ∈ (⨆ i : {i : ι // i ≤ j}, U' i) ↔ v ∈ ⨆ i : {i : ι // i ≤ j}, U i) ↔
      ∀ i, ∃ g : U i ≃ₗ[R] U' i, ∀ x y, B' (g x) (g y) = B x y := by
  sorry

/-- **Orthogonal flags, Lie algebra**. For `V = ⨁ⱼ Uⱼ` with mutually orthogonal pieces on which
`B` is nondegenerate, restriction identifies the `B`-skew endomorphisms preserving the flag
`W_j = ⨆_{i ≤ j} Uᵢ` with the families of `B`-skew endomorphisms of the pieces. -/
theorem orthogonal_flag_lie {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
    {ι : Type w} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (B : LinearMap.BilinForm R V) (U : ι → Submodule R V) (hU : DirectSum.IsInternal U)
    (hO : ∀ i j, i ≠ j → ∀ u ∈ U i, ∀ w ∈ U j, B u w = 0)
    (hN : ∀ i, ∀ u ∈ U i, (∀ w ∈ U i, B u w = 0) → u = 0) :
    ∃ e : {X : V →ₗ[R] V // (∀ v w, B (X v) w + B v (X w) = 0) ∧
        ∀ j, ∀ v ∈ (⨆ i : {i : ι // i ≤ j}, U i), X v ∈ ⨆ i : {i : ι // i ≤ j}, U i} ≃
        ∀ j, {Y : U j →ₗ[R] U j // ∀ x y : U j, B (Y x) y + B x (Y y) = 0},
      ∀ X j (u : U j), ((e X j).1 u : V) = X.1 u := by
  sorry

/-- **The shape-twisted group**. For a diagram over a preorder, the twisted automorphisms
(a shape automorphism `σ` with compatible Jordan isomorphisms `F(i) ≃ F(σ i)`) form a group `G̃_F`,
and `1 → G_F → G̃_F → Aut(I)` is exact: viewing diagram automorphisms as twisted automorphisms
over the identity is injective, with image the kernel of the shape map. -/
theorem twisted_exact_sequence {R : Type u} [CommRing R] {I : Type w} [Preorder I]
    (F : JordanDiagram.{u, v} R I) :
    Function.Injective (JordanDiagram.TwistedAut.ofAut F) ∧
      (JordanDiagram.TwistedAut.ofAut F).range = (JordanDiagram.TwistedAut.shapeHom F).ker := by
  sorry

/-- **The wreath product**. For `U` free with a symmetric form, `2` invertible and `κ` finite,
let `F` be the spin-factor diagram over `κ` incomparable points below a top, with the `k`-th copy
of `U` at node `k` and `κ → U` (orthogonal sum form) at the top. Its shape-twisted group is
`O(U)^κ ⋊ Perm κ`, and the shape map is the permutation part. -/
theorem wreath_product {R : Type u} [CommRing R] [Invertible (2 : R)] {U : Type u}
    [AddCommGroup U] [Module R U] [Module.Free R U] (BU : LinearMap.BilinForm R U)
    [Fact BU.IsSymm] (κ : Type u) [Fintype κ] [DecidableEq κ] :
    ∃ e : JordanDiagram.TwistedAut (JordanDiagram.wreathDiagram BU κ) ≃*
        (κ → SpinFactor.orthogonalGroup BU) ⋊[JordanDiagram.permAct BU κ] Equiv.Perm κ,
      ∀ t, JordanDiagram.TwistedAut.shapeHom _ t = JordanDiagram.permShape (e t).right := by
  sorry

section SpinDiagram

variable {R : Type u} [CommRing R] [Invertible (2 : R)] {V : Type u} [AddCommGroup V]
  [Module R V] (B : LinearMap.BilinForm R V) [Fact B.IsSymm]
  {I : Type w} [Preorder I] [OrderTop I] (W : I →o Submodule R V) [Module.Free R (W ⊤)]

open SpinFactor in
/-- **Spin-factor diagram automorphisms**. The automorphism group of the spin-factor diagram of
`(V, B, W)` is the stabilizer of the pieces `Wᵢ` in the orthogonal group of the terminal module. -/
theorem spin_diagram_group :
    Nonempty ((JordanDiagram.spinDiagram B W).autGroup ≃* JordanDiagram.orthStab B W) := by
  sorry

end SpinDiagram

/-- **The dyadic base ring**: a unital map `Z[1/2] → R` is unique, and exists exactly when `2` is a
unit in `R`. So `Z[1/2]`-algebras are the commutative rings in which `2` is invertible, and ring
maps between them automatically commute with the structure maps. -/
theorem zHalf_hom (R : Type u) [CommRing R] :
    Subsingleton (Localization.Away (2 : ℤ) →+* R) ∧
      (Nonempty (Localization.Away (2 : ℤ) →+* R) ↔ IsUnit (2 : R)) := by
  sorry

/-- **Norm coefficients of the generalized octonions**: the norm of the Cayley–Dickson algebra
with generators squaring to `a, b, c` (in Lean `Octonion R a b (-c)`) is diagonal in the standard
basis with coefficients `1, -a, -b, ab, -c, ac, bc, -abc`. -/
theorem octonion_norm_coefficients {R : Type u} [CommRing R] [StarRing R] [TrivialStar R]
    {a b c : R} (x : Octonion R a b (-c)) :
    x * star x = Octonion.scalarEmbed (∑ i : Fin 8,
      ![1, -a, -b, a * b, -c, a * c, b * c, -(a * b * c)] i *
        ![x.1.re, x.1.imI, x.1.imJ, x.1.imK, x.2.re, x.2.imI, x.2.imJ, x.2.imK] i ^ 2) := by
  sorry

/-- **Positive norm coefficients**: over an ordered ring with `a, b, c < 0`, the eight norm
coefficients `1, -a, -b, ab, -c, ac, bc, -abc` are positive. -/
theorem octonion_norm_coefficients_pos {R : Type u} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b c : R} (ha : a < 0) (hb : b < 0) (hc : c < 0) (i : Fin 8) :
    0 < ![1, -a, -b, a * b, -c, a * c, b * c, -(a * b * c)] i := by
  sorry

/-- **The shape-twisted group for an arbitrary terminally pointed shape**: twisted automorphisms
`(u, θ)`, `u` a strict automorphism of `I⁺` fixing `+`, form a group, `1 → G_F → G̃_F → Aut(I⁺, +)`
is exact, and when the terminal maps are injective `(u, θ) ↦ (u, θ₊)` identifies `G̃_F` with the
pairs `(u, h)`, `h ∈ Aut(J)`, with `h(Aᵢ) = A_{u(i)}` for every `i`. -/
theorem shape_twisted_group {R : Type u} [CommRing R] {I : Type w} [Category.{w'} I]
    [TerminallyPointed I] (F : JordanDiagram.{u, v} R I) :
    Function.Injective (JordanDiagram.ShapeTwistedAut.ofAut F) ∧
      (JordanDiagram.ShapeTwistedAut.ofAut F).range =
        (JordanDiagram.ShapeTwistedAut.shapeHom F).ker ∧
      (∀ p, p ∈ JordanDiagram.ShapeTwistedAut.terminalPairs F ↔
        ∀ i, p.2 '' F.image i = F.image (p.1.functor.obj i)) ∧
      ((∀ i, Function.Injective (F.ν i)) →
        ∃ e : JordanDiagram.ShapeTwistedAut F ≃* JordanDiagram.ShapeTwistedAut.terminalPairs F,
          ∀ a, (e a : JordanDiagram.ShapeAut I × jordanAut R F.TerminalJordanAlgebra) =
            (a.shape, JordanDiagram.ShapeTwistedAut.topAut a)) := by
  sorry

/-- **Minkowski's lemma, every level `m ≥ 3`**: an integer matrix `g ≡ 1 (mod m)` of finite order
is `1`; so every finite subgroup of `GL_N(ℤ)` embeds in `GL_N(ℤ/m)` under reduction. -/
theorem minkowski {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ} (hm : 3 ≤ m) :
    (∀ g : Matrix n n ℤ, (∀ a b, (m : ℤ) ∣ (g - 1) a b) → ∀ r ≠ 0, g ^ r = 1 → g = 1) ∧
      ∀ H : Subgroup (GL n ℤ), Finite H →
        Set.InjOn (Units.map ((Int.castRingHom (ZMod m)).mapMatrix (m := n)).toMonoidHom :
          GL n ℤ →* GL n (ZMod m)) (H : Set (GL n ℤ)) := by
  sorry

/-- **Formal reality of spin factors over a real closed field**: `J(V, B)` is formally real if
and only if `B` is positive definite. -/
theorem spinFactor_formallyReal_iff {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {V : Type v} [AddCommGroup V] [Module R V]
    (B : LinearMap.BilinForm R V) (hB : B.IsSymm) :
    @IsFormallyReal R (SpinFactor R V B) _ (SpinFactor.jordanAlgebra B hB) ↔
      B.toQuadraticMap.PosDef := by
  sorry

/-- **The ordered fraction field**: a totally ordered commutative ring is a domain, its fraction
field is totally ordered extending the order of `R`, and this is the only order making it a
totally ordered ring in which `R → K` is order-preserving. -/
theorem fraction_field_order (R : Type u) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    IsDomain R ∧ IsStrictOrderedRing (FractionRing R) ∧
      (∀ r s : R, algebraMap R (FractionRing R) r ≤ algebraMap R (FractionRing R) s ↔ r ≤ s) ∧
      ∀ o₁ o₂ : LinearOrder (FractionRing R),
        @IsStrictOrderedRing (FractionRing R) _ o₁.toPartialOrder →
        @IsStrictOrderedRing (FractionRing R) _ o₂.toPartialOrder →
        (∀ r s : R, r ≤ s → o₁.le (algebraMap R _ r) (algebraMap R _ s)) →
        (∀ r s : R, r ≤ s → o₂.le (algebraMap R _ r) (algebraMap R _ s)) →
        ∀ x y, o₁.le x y ↔ o₂.le x y := by
  sorry

/-- **An additive subgroup at the terminal node**: for an additive subgroup `L ⊆ J` and
`Lᵢ = νᵢ⁻¹(L)`, a diagram automorphism preserves `L` at the terminal node exactly when it preserves
every `Lᵢ`; if `L` spans `J` up to powers of `c`, each `Lᵢ` spans `F(i)` likewise; and if `L` is
finitely generated and `νᵢ` injective, `Lᵢ` is finitely generated. -/
theorem subgroup_at_terminal {R : Type u} [CommRing R] {I : Type w} [Category.{w'} I]
    [TerminallyPointed I] (F : JordanDiagram.{u, v} R I) (L : AddSubgroup F.TerminalJordanAlgebra) :
    (∀ g : F.autGroup, g.1 top '' (L : Set F.TerminalJordanAlgebra) = L ↔
      ∀ i, g.1 i '' (L.comap (F.ν i : F.obj i →+ F.TerminalJordanAlgebra) : Set (F.obj i)) =
        L.comap (F.ν i : F.obj i →+ F.TerminalJordanAlgebra)) ∧
      (∀ c : ℕ, (∀ y : F.TerminalJordanAlgebra, ∃ k : ℕ, (c ^ k) • y ∈ L) →
        ∀ i (x : F.obj i), ∃ k : ℕ, (c ^ k) • x ∈ L.comap (F.ν i : F.obj i →+ F.TerminalJordanAlgebra)) ∧
      (Module.Finite ℤ L → ∀ i, Function.Injective (F.ν i) →
        Module.Finite ℤ (L.comap (F.ν i : F.obj i →+ F.TerminalJordanAlgebra))) := by
  sorry

/-- **Nonsingularity of the octonion norm**: the polar form of the norm of `O_R(a, b, c)` (in the
library's convention `Octonion R a b (-c)`) identifies the module with its dual exactly when
`a`, `b`, `c` are units. -/
theorem octonion_nonsingular {R : Type u} [CommRing R] [Invertible (2 : R)] [StarRing R]
    [TrivialStar R] (a b c : R) :
    Function.Bijective (Octonion.innerProduct : LinearMap.BilinForm R (Octonion R a b (-c))) ↔
      IsUnit a ∧ IsUnit b ∧ IsUnit c := by
  sorry

/-- **Two-by-two Hermitian matrices are spin factors**, over every Cayley–Dickson stage. The map
`!![ρ + α, x; x̄, ρ - α] ↦ ((x, α), ρ)` from Hermitian `2 × 2` matrices over `C₃ = Octonion R a b c`
to the spin factor of `B((x, α), (y, β)) = n(x, y) + αβ` (`n` the polar form of the norm) is
`R`-linear and multiplicative. The stages `Cₖ` (spanned by the first `2ᵏ` basis vectors) contain
`1` and are closed under the product and the conjugation, and a matrix has all its entries in `Cₖ`
exactly when the vector part of its image lies in `Cₖ`, so the map restricts to
`H₂(Cₖ) ≅ J(Cₖ ⊕ R)`. -/
theorem hermitian_two {R : Type u} [CommRing R] [Invertible (2 : R)] [StarRing R] [TrivialStar R]
    (a b c : R) :
    (∀ M : HermitianOctonionMatrix (R := R) (a := a) (b := b) (c := c) (n := Fin 2),
      Octonion.ofSymmetricMatricesTwo M = SpinFactor.mk _
        (M.val 0 1, ⅟(2 : R) * ((M.val 0 0).1.re - (M.val 1 1).1.re))
        (⅟(2 : R) * ((M.val 0 0).1.re + (M.val 1 1).1.re))) ∧
    (∀ (r : R) (M : HermitianOctonionMatrix (R := R) (a := a) (b := b) (c := c) (n := Fin 2)),
      Octonion.ofSymmetricMatricesTwo (r • M) = r • Octonion.ofSymmetricMatricesTwo M) ∧
    (∀ M N : HermitianOctonionMatrix (R := R) (a := a) (b := b) (c := c) (n := Fin 2),
      Octonion.ofSymmetricMatricesTwo (M * N) =
        Octonion.ofSymmetricMatricesTwo M * Octonion.ofSymmetricMatricesTwo N) ∧
    Function.Bijective
      (Octonion.ofSymmetricMatricesTwo (R := R) (a := a) (b := b) (c := c)) ∧
    (∀ (x y : Octonion R a b c) (α β : R),
      Octonion.hermitianTwoBilin (x, α) (y, β) = Octonion.innerProduct x y + α * β) ∧
    (∀ k : ℕ, (1 : Octonion R a b c) ∈ Octonion.cdStage k ∧
      (∀ x ∈ Octonion.cdStage (a := a) (b := b) (c := c) k, ∀ y ∈ Octonion.cdStage k,
        x * y ∈ Octonion.cdStage k) ∧
      ∀ x ∈ Octonion.cdStage (a := a) (b := b) (c := c) k, star x ∈ Octonion.cdStage k) ∧
    ∀ (k : ℕ) (M : HermitianOctonionMatrix (R := R) (a := a) (b := b) (c := c) (n := Fin 2)),
      (∀ i j, M.val i j ∈ Octonion.cdStage k) ↔
        (Octonion.ofSymmetricMatricesTwo M).1.1 ∈ Octonion.cdStage k := by
  sorry

/-- **Finite subgroups preserve finitely generated spanning subgroups.** Let a group `G` act
faithfully on a finite free `Z[1/2]`-module `M` of rank `n`. Every finite subgroup preserves some
finitely generated additive subgroup `L ⊆ M` with `Z[1/2] L = M`, has order at most `3^(n²)`, and
lies in a maximal finite subgroup. If the stabilizer of every such `L` is finite, the maximal finite
subgroups are the maximal members among these stabilizers. -/
theorem finite_subgroups {M : Type u} [AddCommGroup M] [Module ZHalf M] [Module.Finite ZHalf M]
    [Module.Free ZHalf M] {G : Type v} [Group G] (ρ : G →* (M ≃ₗ[ZHalf] M))
    (hρ : Function.Injective ρ) :
    (∀ H : Subgroup G, Finite H →
      (∃ L : Submodule ℤ M, L.FG ∧ Submodule.span ZHalf (L : Set M) = ⊤ ∧
        ∀ g ∈ H, ∀ x, ρ g x ∈ L ↔ x ∈ L) ∧
      Nat.card H ≤ 3 ^ (Module.finrank ZHalf M * Module.finrank ZHalf M) ∧
      ∃ K : Subgroup G, H ≤ K ∧ Maximal (fun K : Subgroup G => Finite K) K) ∧
    ((∀ L : Submodule ℤ M, L.FG → Submodule.span ZHalf (L : Set M) = ⊤ →
        Finite (ZHalf.stabilizer ρ L)) →
      ∀ K : Subgroup G, Maximal (fun K : Subgroup G => Finite K) K ↔
        Maximal (fun K : Subgroup G => ∃ L : Submodule ℤ M, L.FG ∧
          Submodule.span ZHalf (L : Set M) = ⊤ ∧ K = ZHalf.stabilizer ρ L) K) := by
  sorry

/-- **Finite stabilizers under an invariant positive form**. In the setting of `finite_subgroups`,
suppose `G` preserves a biadditive `ℚ`-valued form `β` on `M` with `β(x, x) > 0` for `x ≠ 0`. Then
the stabilizer of every finitely generated additive subgroup `L` with `Z[1/2] L = M` is finite, so
the maximal finite subgroups are the maximal members among these stabilizers. -/
theorem finite_stabilizers_of_form {M : Type u} [AddCommGroup M] [Module ZHalf M]
    [Module.Finite ZHalf M] [Module.Free ZHalf M] {G : Type v} [Group G]
    (ρ : G →* (M ≃ₗ[ZHalf] M)) (hρ : Function.Injective ρ) (β : M →+ M →+ ℚ)
    (hpos : ∀ x, x ≠ 0 → 0 < β x x) (hinv : ∀ g x y, β (ρ g x) (ρ g y) = β x y) :
    (∀ L : Submodule ℤ M, L.FG → Submodule.span ZHalf (L : Set M) = ⊤ →
        Finite (ZHalf.stabilizer ρ L)) ∧
      ∀ K : Subgroup G, Maximal (fun K : Subgroup G => Finite K) K ↔
        Maximal (fun K : Subgroup G => ∃ L : Submodule ℤ M, L.FG ∧
          Submodule.span ZHalf (L : Set M) = ⊤ ∧ K = ZHalf.stabilizer ρ L) K := by
  sorry

/-- **The trace form**. For a Jordan algebra `A` over `R`, the trace form is
`τ(x, y) = tr(L_{x ∘ y})`. It is invariant under every Jordan automorphism, and for `A` finite free
the trace form of `S ⊗ A` over `S` is the scalar extension of `τ`. -/
theorem trace_form {R : Type u} [CommRing R] [Invertible (2 : R)] {A : Type v} [JordanAlgebra R A]
    [Module.Free R A] [Module.Finite R A] (S : Type u') [CommRing S] [Algebra R S] :
    (∀ x y : A, JordanAlgebra.traceForm R A x y =
        LinearMap.trace R A (LinearMap.mulLeft R (x * y))) ∧
      (∀ (g : JordanAlgebra.jordanAut R A) (x y : A),
        JordanAlgebra.traceForm R A (g x) (g y) = JordanAlgebra.traceForm R A x y) ∧
      ∀ (s t : S) (a b : A), JordanAlgebra.traceForm S (S ⊗[R] A) (s ⊗ₜ a) (t ⊗ₜ b) =
        s * t * algebraMap R S (JordanAlgebra.traceForm R A a b) := by
  sorry

/-- **A positive trace form gives formal reality**. Over an ordered ring, a Jordan algebra whose
trace form is positive on nonzero vectors is formally real. -/
theorem trace_form_formally_real {R : Type u} [CommRing R] [PartialOrder R]
    [IsOrderedAddMonoid R] {A : Type v} [JordanAlgebra R A]
    (hpos : ∀ x : A, x ≠ 0 → 0 < JordanAlgebra.traceForm R A x x) : IsFormallyReal R A := by
  sorry

/-- **Formal reality is positivity of the trace form**. A finite-dimensional Jordan algebra over
`ℝ` is formally real exactly when its trace form `τ(x, y) = tr(L_{x ∘ y})` is positive on nonzero
vectors. -/
theorem formallyReal_iff_traceForm_pos {A : Type v} [JordanAlgebra ℝ A]
    [FiniteDimensional ℝ A] :
    IsFormallyReal ℝ A ↔ ∀ x : A, x ≠ 0 → 0 < JordanAlgebra.traceForm ℝ A x x := by
  sorry

/-- **The trace form of a spin factor**. For a symmetric form `B` on a finite free module `V` of
rank `n`, `tr L_{(v, r)} = (n + 1) r` and `τ((v, r), (w, s)) = (n + 1) (r s + B(v, w))`; over an
ordered ring, `τ` is positive on nonzero vectors exactly when `B` is. -/
theorem spinFactor_trace_form {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {V : Type v} [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (B : LinearMap.BilinForm R V) (hB : B.IsSymm) :
    letI := SpinFactor.jordanAlgebra B hB
    (∀ z : SpinFactor R V B, LinearMap.trace R (SpinFactor R V B) (LinearMap.mulLeft R z) =
        ((Module.finrank R V : R) + 1) * z.2) ∧
      (∀ z w : SpinFactor R V B, JordanAlgebra.traceForm R (SpinFactor R V B) z w =
        ((Module.finrank R V : R) + 1) * (B z.1 w.1 + z.2 * w.2)) ∧
      ((∀ z : SpinFactor R V B, z ≠ 0 → 0 < JordanAlgebra.traceForm R (SpinFactor R V B) z z) ↔
        ∀ v : V, v ≠ 0 → 0 < B v v) := by
  sorry

/-- **Finite lattice stabilizers from the trace form**. For a diagram over `Z[1/2]` with injective
terminal maps and a finite free terminal algebra whose trace form is positive on nonzero vectors,
the stabilizer in `G_F(Z[1/2])` of every finitely generated additive subgroup `L` of the terminal
algebra with `Z[1/2] L = F(+)` is finite, and the maximal finite subgroups are the maximal members
among these stabilizers. -/
theorem trace_form_finite {I : Type w} [Category.{w'} I] [TerminallyPointed I]
    (F : JordanDiagram.{0, v} ZHalf I) [Module.Free ZHalf F.TerminalJordanAlgebra]
    [Module.Finite ZHalf F.TerminalJordanAlgebra] (hν : ∀ i, Function.Injective (F.ν i))
    (hpos : ∀ x : F.TerminalJordanAlgebra, x ≠ 0 →
      0 < ZHalf.toRat (JordanAlgebra.traceForm ZHalf F.TerminalJordanAlgebra x x)) :
    (∀ L : Submodule ℤ F.TerminalJordanAlgebra, L.FG →
        Submodule.span ZHalf (L : Set F.TerminalJordanAlgebra) = ⊤ →
        Finite (ZHalf.stabilizer F.terminalRep L)) ∧
      ∀ K : Subgroup F.autGroup, Maximal (fun K : Subgroup F.autGroup => Finite K) K ↔
        Maximal (fun K : Subgroup F.autGroup => ∃ L : Submodule ℤ F.TerminalJordanAlgebra, L.FG ∧
          Submodule.span ZHalf (L : Set F.TerminalJordanAlgebra) = ⊤ ∧
          K = ZHalf.stabilizer F.terminalRep L) K := by
  sorry

open Matrix in
/-- **Finiteness at `2` for groups preserving a form**. A group acting faithfully on a finite free
`Z[1/2]`-module and preserving a form `β` with `β(x, x) > 0` for `x ≠ 0` (read in `ℚ`) that is
anisotropic over `ℚ₂` (in a basis, `vᵀ G v ≠ 0` for every nonzero `v ∈ ℚ₂^ι`, `G` the Gram matrix)
is finite. -/
theorem finite_at_two {M : Type u} [AddCommMonoid M] [Module ZHalf M] {ι : Type} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ZHalf M) {G : Type v} [Group G] (ρ : G →* (M ≃ₗ[ZHalf] M))
    (hρ : Function.Injective ρ) (β : LinearMap.BilinForm ZHalf M)
    (hinv : ∀ g x y, β (ρ g x) (ρ g y) = β x y) (hpos : ∀ x, x ≠ 0 → 0 < ZHalf.toRat (β x x))
    (h2 : ∀ v : ι → ℚ_[2], v ≠ 0 →
      v ⬝ᵥ (Matrix.of fun i j => ((ZHalf.toRat (β (b i) (b j)) : ℚ) : ℚ_[2])) *ᵥ v ≠ 0) :
    Finite G := by
  sorry

open Matrix in
/-- **Dyadic points of definite spin-factor diagrams**. For a spin-factor diagram over `Z[1/2]` on
`(V, B, W)` with `B(v, v) > 0` for `v ≠ 0`, whose top piece `W ⊤` is free with a form anisotropic
over `ℚ₂`, the diagram group `G_F(Z[1/2])` is finite. -/
theorem spin_diagram_finite_at_two {V : Type} [AddCommGroup V] [Module ZHalf V]
    (B : LinearMap.BilinForm ZHalf V) [Fact B.IsSymm] {I : Type w} [Preorder I] [OrderTop I]
    (W : I →o Submodule ZHalf V) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ZHalf (W ⊤)) (hpos : ∀ v, v ≠ 0 → 0 < ZHalf.toRat (B v v))
    (h2 : ∀ v : ι → ℚ_[2], v ≠ 0 →
      v ⬝ᵥ (Matrix.of fun i j => ((ZHalf.toRat (B (b i) (b j)) : ℚ) : ℚ_[2])) *ᵥ v ≠ 0) :
    Finite (JordanDiagram.spinDiagram B W).autGroup := by
  sorry

open Matrix in
/-- **Orthogonal flags at `2`**. For `V = ⨁ⱼ Uⱼ` over `Z[1/2]` with mutually orthogonal pieces on
which `B` is nondegenerate, `B(v, v) > 0` for `v ≠ 0`, and every piece free with a form anisotropic
over `ℚ₂`, the stabilizer in `O(V, B)(Z[1/2])` of the flag `W_j = ⨆_{i ≤ j} Uᵢ` is finite, although
`B` itself need not be anisotropic over `ℚ₂`. -/
theorem flag_finite_at_two {V : Type} [AddCommGroup V] [Module ZHalf V]
    (B : LinearMap.BilinForm ZHalf V) {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (U : ι → Submodule ZHalf V) (hU : DirectSum.IsInternal U)
    (hO : ∀ i j, i ≠ j → ∀ u ∈ U i, ∀ w ∈ U j, B u w = 0)
    (hN : ∀ i, ∀ u ∈ U i, (∀ w ∈ U i, B u w = 0) → u = 0) {κ : ι → Type} [∀ j, Fintype (κ j)]
    [∀ j, DecidableEq (κ j)] (b : ∀ j, Module.Basis (κ j) ZHalf (U j))
    (hpos : ∀ v, v ≠ 0 → 0 < ZHalf.toRat (B v v))
    (h2 : ∀ j (v : κ j → ℚ_[2]), v ≠ 0 →
      v ⬝ᵥ (Matrix.of fun k k' => ((ZHalf.toRat (B (b j k) (b j k')) : ℚ) : ℚ_[2])) *ᵥ v ≠ 0) :
    Finite (SpinFactor.stabFamily B (fun j => ⨆ i : {i : ι // i ≤ j}, U i)) := by
  sorry

open Matrix in
/-- **Chains with anisotropic pieces at `2`**. For a chain `L₀ ⊆ ⋯ ⊆ Lₙ = V` of finite free
`Z[1/2]`-modules, whose members need not be direct summands, with `B(v, v) > 0` for `v ≠ 0`, the
pieces are `L₀` and `L_{j+1} ∩ L_j^⊥`. If every piece has a basis in which `B` is anisotropic over
`ℚ₂`, the stabilizer in `O(V, B)(Z[1/2])` of every member is finite. -/
theorem chain_finite_at_two {V : Type} [AddCommGroup V] [Module ZHalf V]
    [Module.IsTorsionFree ZHalf V] (B : LinearMap.BilinForm ZHalf V) {n : ℕ}
    (L : Fin (n + 1) → Submodule ZHalf V) (hmono : Monotone L) (htop : L (Fin.last n) = ⊤)
    {κ : Fin (n + 1) → Type} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    (b : ∀ j, Module.Basis (κ j) ZHalf (L j))
    {κ' : Fin (n + 1) → Type} [∀ j, Fintype (κ' j)] [∀ j, DecidableEq (κ' j)]
    (bp : ∀ j, Module.Basis (κ' j) ZHalf (SpinFactor.chainPiece B L j))
    (hpos : ∀ v, v ≠ 0 → 0 < ZHalf.toRat (B v v))
    (h2 : ∀ j (v : κ' j → ℚ_[2]), v ≠ 0 →
      v ⬝ᵥ (Matrix.of fun k k' => ((ZHalf.toRat (B (bp j k) (bp j k')) : ℚ) : ℚ_[2])) *ᵥ v ≠ 0) :
    (∀ v, v ∈ SpinFactor.chainPiece B L 0 ↔ v ∈ L 0) ∧
      (∀ (j : Fin n) v, v ∈ SpinFactor.chainPiece B L j.succ ↔
        v ∈ L j.succ ∧ ∀ w ∈ L j.castSucc, B w v = 0) ∧
      (∀ g, g ∈ SpinFactor.stabChain B L ↔
        ∀ j v, (g : V ≃ₗ[ZHalf] V) v ∈ L j ↔ v ∈ L j) ∧
      Finite (SpinFactor.stabChain B L) := by
  sorry

open Matrix in
/-- **Hermite's finiteness theorem**. For each dimension `n` and determinant `d`, there are
finitely many symmetric integer matrices, positive definite on nonzero rational vectors, such that
every such matrix of determinant `d` is `Pᵀ A P` of one of them for some `P` with determinant
`±1`. -/
theorem hermite_finite (n : ℕ) (d : ℤ) :
    ∃ S : Finset (Matrix (Fin n) (Fin n) ℤ), ∀ A : Matrix (Fin n) (Fin n) ℤ, A.IsSymm →
      (∀ v : Fin n → ℚ, v ≠ 0 → 0 < v ⬝ᵥ (A.map (Int.cast : ℤ → ℚ)) *ᵥ v) → A.det = d →
        ∃ P : Matrix (Fin n) (Fin n) ℤ, IsUnit P.det ∧ Pᵀ * A * P ∈ S := by
  sorry

/-- **The adelic genus of a chain, at the identity class**. Let `E` be a `ℚ`-vector space with a
bilinear form `B`, and let each family `bᵢ` be linearly independent over `ℚ`. The members `Lᵢ` are
the spans of `bᵢ` over `Z[1/2]`, written as the rationals integral at every prime not containing
`2`; these are exactly the images of `ZHalf` in `ℚ`. The genus is `Γ \ G(𝔸_f) / K`, with:
* `G(𝔸_f)` the isometries of `𝔸_f ⊗ E` preserving every `𝔸_f`-span of `bᵢ`;
* `Γ` the base change of the rational isometries preserving every `ℚ`-span;
* `K` the stabilizer of the spans over the adeles integral at every odd prime.

Its mass is `∑ 1 / #(Γ ∩ g K g⁻¹)`. The stabilizer `Γ ∩ K` of the class of `1` has the order of
the automorphism group of the chain, the isometries of `E` preserving every `Lᵢ`. -/
theorem genus_identity_class {E : Type} [AddCommGroup E] [Module ℚ E]
    (B : LinearMap.BilinForm ℚ E) {ι : Type} {κ : ι → Type} [∀ i, Fintype (κ i)]
    (b : ∀ i, κ i → E) (hb : ∀ i, LinearIndependent ℚ (b i)) :
    (∀ q : ℚ, q ∈ AdelicGenus.dyadic ↔ ∀ v : IsDedekindDomain.HeightOneSpectrum ℤ,
        (2 : ℤ) ∉ v.asIdeal → v.valuation ℚ q ≤ 1) ∧
      (∀ q : ℚ, q ∈ AdelicGenus.dyadic ↔ ∃ z : ZHalf, ZHalf.toRat z = q) ∧
      (∀ i, AdelicGenus.member b i = Submodule.span AdelicGenus.dyadic (Set.range (b i))) ∧
      (∀ γ, γ ∈ AdelicGenus.chainAut B b ↔
        (∀ x y, B (γ x) (γ y) = B x y) ∧ ∀ i x, γ x ∈ AdelicGenus.member b i ↔
          x ∈ AdelicGenus.member b i) ∧
      AdelicGenus.genusMass B b =
        DoubleCoset.mass (AdelicGenus.ratImage B b) (AdelicGenus.adelicLevel B b) ∧
      Nat.card (DoubleCoset.classAut (AdelicGenus.ratImage B b) (AdelicGenus.adelicLevel B b) 1) =
        Nat.card (AdelicGenus.chainAut B b) := by
  sorry

/-- **Strong approximation for `ℚ`**. Every finite adele of `ℚ` is a rational number plus an adele
integral at every prime. -/
theorem strong_approximation (a : IsDedekindDomain.FiniteAdeleRing ℤ ℚ) :
    ∃ q : ℚ, ∀ v : IsDedekindDomain.HeightOneSpectrum ℤ,
      a v - algebraMap ℚ (IsDedekindDomain.FiniteAdeleRing ℤ ℚ) q v ∈
        v.adicCompletionIntegers ℚ := by
  sorry

/-- **The classes of the adelic genus are chains**. In the set-up of `genus_identity_class`, an
element `g` of `G(𝔸_f)` gives the chain with members `Lᵢ^g = Wᵢ ∩ g (Ô' Lᵢ)`: the vectors of the
`ℚ`-span `Wᵢ` of `bᵢ` whose image `1 ⊗ x` in `𝔸_f ⊗ E` is carried by `g⁻¹` into the span of `bᵢ`
over the adeles `Ô'` integral at every odd prime. The stabilizer `Γ ∩ g K g⁻¹` of the class of `g`
has the order of the automorphism group of this chain, the isometries of `E` preserving every
`Lᵢ^g`. So the mass of the genus is `∑ 1 / #Aut(Lᵢ^g)`, one chain for each class. -/
theorem genus_classes {E : Type} [AddCommGroup E] [Module ℚ E]
    (B : LinearMap.BilinForm ℚ E) {ι : Type} {κ : ι → Type} [∀ i, Fintype (κ i)]
    (b : ∀ i, κ i → E) :
    (∀ a : IsDedekindDomain.FiniteAdeleRing ℤ ℚ, a ∈ AdelicGenus.dyadicAdeles ↔
        ∀ v : IsDedekindDomain.HeightOneSpectrum ℤ, (2 : ℤ) ∉ v.asIdeal →
          a v ∈ v.adicCompletionIntegers ℚ) ∧
      (∀ x : E, AdelicGenus.toAf x = (1 : IsDedekindDomain.FiniteAdeleRing ℤ ℚ) ⊗ₜ[ℚ] x) ∧
      (∀ i, AdelicGenus.memberSpan b i = Submodule.span ℚ (Set.range (b i))) ∧
      (∀ i, AdelicGenus.adelicMember b i = Submodule.span AdelicGenus.dyadicAdeles
        (Set.range fun k => AdelicGenus.toAf (b i k))) ∧
      (∀ g i x, x ∈ AdelicGenus.classMember b g i ↔
        x ∈ AdelicGenus.memberSpan b i ∧ g.symm (AdelicGenus.toAf x) ∈ AdelicGenus.adelicMember b i) ∧
      (∀ g γ, γ ∈ AdelicGenus.classChainAut B b g ↔
        (∀ x y, B (γ x) (γ y) = B x y) ∧ ∀ i x, γ x ∈ AdelicGenus.classMember b g i ↔
          x ∈ AdelicGenus.classMember b g i) ∧
      (∀ g : AdelicGenus.adelicGroup B b,
        Nat.card (DoubleCoset.classAut (AdelicGenus.ratImage B b) (AdelicGenus.adelicLevel B b) g) =
          Nat.card (AdelicGenus.classChainAut B b g.1)) ∧
      AdelicGenus.genusMass B b = ∑ᶠ c : AdelicGenus.genus B b,
        (Nat.card (AdelicGenus.classChainAut B b c.out.1) : ℚ)⁻¹ := by
  sorry

/-- **The mass under a change of level, and of a product.** The mass of `Γ \ G / K` is
`∑ 1 / #(Γ ∩ g K g⁻¹)` over the classes. For `K' ≤ K` of finite index, with finitely many classes
for `K`, `mass Γ K' = [K : K'] · mass Γ K`. For `Γ₁ × Γ₂` and `K₁ × K₂` in `G₁ × G₂`, with finitely
many classes in each factor, the mass is the product of the masses. -/
theorem mass_change_of_level {G : Type} [Group G] (Γ K K' : Subgroup G) (hle : K' ≤ K)
    [(K'.subgroupOf K).FiniteIndex] [Finite (DoubleCoset.Quotient (Γ : Set G) K)]
    {G₁ G₂ : Type} [Group G₁] [Group G₂] (Γ₁ K₁ : Subgroup G₁) (Γ₂ K₂ : Subgroup G₂)
    [Finite (DoubleCoset.Quotient (Γ₁ : Set G₁) K₁)]
    [Finite (DoubleCoset.Quotient (Γ₂ : Set G₂) K₂)] :
    (∀ (L : Subgroup G) g δ, δ ∈ DoubleCoset.classAut Γ L g ↔ δ ∈ Γ ∧ g⁻¹ * δ * g ∈ L) ∧
      (∀ L : Subgroup G, DoubleCoset.mass Γ L = ∑ᶠ c : DoubleCoset.Quotient (Γ : Set G) L,
        (Nat.card (DoubleCoset.classAut Γ L c.out) : ℚ)⁻¹) ∧
      DoubleCoset.mass Γ K' = (K'.relIndex K : ℚ) * DoubleCoset.mass Γ K ∧
      DoubleCoset.mass (Γ₁.prod Γ₂) (K₁.prod K₂) =
        DoubleCoset.mass Γ₁ K₁ * DoubleCoset.mass Γ₂ K₂ := by
  sorry

open Classical in
/-- **The local correction between two genera.** In the set-up of `genus_identity_class`, take a
second chain `b'` with the same `ℚ`-spans `Wᵢ`. The indicator of a set of primes is the adele
that is `1` there and `0` elsewhere; for an idempotent `e`, `localize e g` acts as `g` on `e M` and
as the identity on `(1 - e) M`, and the local part `K_p` of a level `K` consists of its elements
acting trivially away from `p`. If the genus of `b` has finitely many classes and the levels `K`,
`K'` of `b`, `b'` meet with finite index in each, then for some finite set `S` of primes
`mass(L') · ∏_{p ∈ S} [K'_p : K_p ∩ K'_p] = mass(L) · ∏_{p ∈ S} [K_p : K_p ∩ K'_p]`, every local
index being `1` at the primes outside `S`. -/
theorem genus_local_correction {E : Type} [AddCommGroup E] [Module ℚ E]
    (B : LinearMap.BilinForm ℚ E) {ι : Type} [Finite ι] {κ κ' : ι → Type} [∀ i, Fintype (κ i)]
    [∀ i, Fintype (κ' i)] (b : ∀ i, κ i → E) (b' : ∀ i, κ' i → E)
    (hspan : ∀ i, AdelicGenus.memberSpan b' i = AdelicGenus.memberSpan b i)
    [Finite (AdelicGenus.genus B b)]
    (hfin : (AdelicGenus.adelicStab B b').relIndex (AdelicGenus.adelicStab B b) ≠ 0)
    (hfin' : (AdelicGenus.adelicStab B b).relIndex (AdelicGenus.adelicStab B b') ≠ 0) :
    (∀ S v, AdelicGenus.indicator S v = if v ∈ S then 1 else 0) ∧
      (∀ (e : AdelicGenus.Af) (he : IsIdempotentElem e)
        (g : AdelicGenus.Af ⊗[ℚ] E ≃ₗ[AdelicGenus.Af] AdelicGenus.Af ⊗[ℚ] E) x,
        AdelicGenus.localize e he g x = e • g x + (1 - e) • x) ∧
      (∀ p (K : Subgroup (AdelicGenus.Af ⊗[ℚ] E ≃ₗ[AdelicGenus.Af] AdelicGenus.Af ⊗[ℚ] E)) k,
        k ∈ AdelicGenus.localPart p K ↔ k ∈ K ∧
          AdelicGenus.localize (1 - AdelicGenus.indicator {p})
            (AdelicGenus.isIdempotentElem_indicator {p}).one_sub k = 1) ∧
      ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ),
        (∏ p ∈ S, ((AdelicGenus.adelicStab B b).relIndex
            (AdelicGenus.localPart p (AdelicGenus.adelicStab B b')) : ℚ)) *
            AdelicGenus.genusMass B b' =
          (∏ p ∈ S, ((AdelicGenus.adelicStab B b').relIndex
            (AdelicGenus.localPart p (AdelicGenus.adelicStab B b)) : ℚ)) *
            AdelicGenus.genusMass B b ∧
        ∀ p ∉ S, (AdelicGenus.adelicStab B b').relIndex
            (AdelicGenus.localPart p (AdelicGenus.adelicStab B b)) = 1 ∧
          (AdelicGenus.adelicStab B b).relIndex
            (AdelicGenus.localPart p (AdelicGenus.adelicStab B b')) = 1 := by
  sorry

/-- **Forms of a diagram and Galois cohomology**. For a finite Galois extension `L/k` and a
diagram `F` over `k`, the isomorphism classes of forms of `F` split by `L` (diagrams `F'` over `k`
with `L ⊗ F' ≅ L ⊗ F`) are in bijection with `H¹(Gal(L/k), G_F(L))`, by sending `θ` to the cocycle
`σ ↦ θ (σ ⊗ 1) θ⁻¹ (σ⁻¹ ⊗ 1)`; two forms are isomorphic exactly when their cocycles are
cohomologous. -/
theorem forms_galois_cohomology {k L : Type u} [Field k] [Invertible (2 : k)] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] {I : Type w} [Category.{w'} I]
    (F : JordanDiagram.{u, u} k I) :
    ∃ e : JordanDiagram.FormClass L F ≃ JordanDiagram.H1 L F,
      (∀ E : JordanDiagram.Form L F, e ⟦E⟧ = ⟦E.cocycle⟧) ∧
      (∀ (E : JordanDiagram.Form L F) (σ : L ≃ₐ[k] L) (i : I) (x : L ⊗[k] F.obj i),
        (E.cocycle.toFun σ).1 i x = E.iso.app i
          (TensorProduct.map (σ : L →ₐ[k] L).toLinearMap LinearMap.id ((E.iso.app i).symm
            (TensorProduct.map ((σ⁻¹ : L ≃ₐ[k] L) : L →ₐ[k] L).toLinearMap LinearMap.id x)))) ∧
      ∀ E E' : JordanDiagram.Form L F,
        E.cocycle.Cohomologous E'.cocycle ↔ Nonempty (JordanDiagram.DiagramIso E.diag E'.diag) := by
  sorry

/-- **The diagram group acts faithfully** on the product of the nodes, and on the terminal algebra
when the terminal maps are injective; so `finite_subgroups` applies to it. -/
theorem diagram_faithful {I : Type w} [Category.{w'} I] [TerminallyPointed I]
    (F : JordanDiagram.{0, v} ZHalf I) :
    Function.Injective F.nodesRep ∧
      ((∀ i, Function.Injective (F.ν i)) → Function.Injective F.terminalRep) := by
  sorry

/-- **Restriction along shapes is strictly functorial and commutes strictly with scalar
extension**, and for a fixed base ring its Grothendieck construction is a fibration over `Cat₊`. -/
theorem restriction_strict {R : Type u} [CommRing R] [Invertible (2 : R)] {I : Type w}
    [Category.{w'} I] {I' I'' : Type w} [Category.{w'} I'] [Category.{w'} I''] (p : I'' ⥤ I')
    (p' : I' ⥤ I) (S : Type u) [CommRing S] [Algebra R S] :
    (JordanDiagram.restrictFunctor (𝟭 I) : JordanDiagram.{u, v} R I ⥤ _) = 𝟭 _ ∧
    (JordanDiagram.restrictFunctor (p ⋙ p') : JordanDiagram.{u, v} R I ⥤ _) =
      JordanDiagram.restrictFunctor p' ⋙ JordanDiagram.restrictFunctor p ∧
    (JordanDiagram.restrictFunctor p' ⋙ JordanDiagram.baseChangeFunctor I' S :
        JordanDiagram.{u, u} R I ⥤ _) =
      JordanDiagram.baseChangeFunctor I S ⋙ JordanDiagram.restrictFunctor p' ∧
    (Pseudofunctor.CoGrothendieck.forget
      (JordanDiagram.restrictionFunctor.{u, v, w, w'} R).toPseudofunctor').IsFibered := by
  sorry

/-- **Diagrams over varying shapes and base rings form a pseudofunctor**
`D : Cat₊ᵒᵖ × CAlg_{Z[1/2]} → Cat`, `(I, R) ↦ Fun(I, Jord_R)`, acting on a morphism `(u, f)` by
`diagramMap`: restriction along `u` followed by scalar extension along `f`. -/
theorem diagram_pseudofunctor :
    (∀ X : TPCat.{w, w'}ᵒᵖ × CommAlgCat.{u} ZHalf,
      (JordanDiagram.diagramPseudofunctor.obj ⟨X⟩ : Cat.{max u w, max (u + 1) w w'}) =
        Cat.of (JordanDiagram.{u, u} X.2 X.1.unop.carrier)) ∧
    ∀ {X Y : TPCat.{w, w'}ᵒᵖ × CommAlgCat.{u} ZHalf} (f : X ⟶ Y),
      (JordanDiagram.diagramPseudofunctor.map f.toLoc).toFunctor = JordanDiagram.diagramMap f := by
  sorry

/-- **For a fixed shape, diagrams over varying base rings form an opfibration over
`CAlg_{Z[1/2]}`**: in the Grothendieck construction of scalar extension, every base map out of the
base ring of a diagram has a strongly cocartesian lift. -/
theorem base_change_opfibration (I : Type w) [Category.{w'} I]
    (a : Pseudofunctor.Grothendieck (JordanDiagram.baseChangePseudofunctor.{u, w, w'} I))
    {S : CommAlgCat.{u} ZHalf} (f : a.base ⟶ S) :
    ∃ (b : Pseudofunctor.Grothendieck (JordanDiagram.baseChangePseudofunctor I)) (φ : a ⟶ b),
      (Pseudofunctor.Grothendieck.forget _).IsStronglyCocartesian f φ := by
  sorry

/-- **Representability of the diagram group functor.** For a diagram with finite free nodes,
there is a commutative `k`-algebra `B` whose algebra maps to any `S` are naturally the diagram
automorphisms of `S ⊗ F`; `B` is of finite type when the shape has finitely many objects; and `B`
is a quotient of an algebra `A` whose algebra maps to `S` are the families of linear automorphisms
of the `S ⊗ F(i)`, compatibly with taking the components of a diagram automorphism. So the
diagram group scheme is a closed subgroup scheme of `∏ᵢ GL(F(i))`. -/
theorem diagram_representable {k : Type u} [CommRing k] [Invertible (2 : k)] {I : Type w}
    [Category.{w'} I] (F : JordanDiagram.{u, v} k I) [∀ i, Module.Free k (F.obj i)]
    [∀ i, Module.Finite k (F.obj i)] :
    ∃ (B : Type (max u v w)) (_ : CommRing B) (_ : Algebra k B)
      (e : ∀ (S : Type u') [CommRing S] [Algebra k S], (B →ₐ[k] S) ≃ (F.baseChange S).autGroup),
      (∀ (S T : Type u') [CommRing S] [Algebra k S] [CommRing T] [Algebra k T] (χ : S →ₐ[k] T)
        (f : B →ₐ[k] S), e T (χ.comp f) = JordanDiagram.autMap F χ (e S f)) ∧
      (Finite I → Algebra.FiniteType k B) ∧
      ∃ (A : Type (max u v w)) (_ : CommRing A) (_ : Algebra k A)
        (eGL : ∀ (S : Type u') [CommRing S] [Algebra k S],
          (A →ₐ[k] S) ≃ ∀ i, S ⊗[k] F.obj i ≃ₗ[S] S ⊗[k] F.obj i)
        (π : A →ₐ[k] B), Function.Surjective π ∧
        ∀ (S : Type u') [CommRing S] [Algebra k S] (f : B →ₐ[k] S) (i : I),
          eGL S (f.comp π) i = ((e S f).1 i : S ⊗[k] F.obj i ≃ₗ[S] S ⊗[k] F.obj i) := by
  sorry

open AlgebraicGeometry MonObj in
/-- **The diagram group scheme.** For a diagram with finite free nodes (everything in one universe)
there are `k`-algebras `B`, `A` such that `Spec B` and `Spec A` are group schemes over `Spec k`
whose groups of `T`-points are `G_F(Γ(T))` and `∏ᵢ GL(Γ(T) ⊗ F(i))`, naturally in `T`, together
with a homomorphism of group schemes `Spec B ⟶ Spec A` that is a closed immersion and takes a
diagram automorphism to its components; `B` is of finite type for finitely many objects. -/
theorem diagram_group_scheme {k : Type u} [CommRing k] [Invertible (2 : k)] {I : Type u}
    [Category.{w'} I] (F : JordanDiagram.{u, u} k I) [∀ i, Module.Free k (F.obj i)]
    [∀ i, Module.Finite k (F.obj i)] :
    ∃ (B A : Type u) (_ : CommRing B) (_ : Algebra k B) (_ : CommRing A) (_ : Algebra k A)
      (_ : GrpObj (JordanDiagram.specOver (k := k) B))
      (_ : GrpObj (JordanDiagram.specOver (k := k) A))
      (eB : yonedaGrpObj (JordanDiagram.specOver (k := k) B) ≅ JordanDiagram.pointsFunctor F)
      (eA : yonedaGrpObj (JordanDiagram.specOver (k := k) A) ≅ JordanDiagram.glPoints F)
      (j : JordanDiagram.specOver (k := k) B ⟶ JordanDiagram.specOver A),
      IsMonHom j ∧ IsClosedImmersion j.left ∧
      (∀ (T : Over (JordanDiagram.baseScheme k)) (x : T ⟶ JordanDiagram.specOver (k := k) B),
        (eA.hom.app (Opposite.op T)).hom (x ≫ j) =
          JordanDiagram.components F (JordanDiagram.sectionsAlg T)
            ((eB.hom.app (Opposite.op T)).hom x)) ∧
      (Finite I → Algebra.FiniteType k B) := by
  sorry

end JordanDiagramCheck
