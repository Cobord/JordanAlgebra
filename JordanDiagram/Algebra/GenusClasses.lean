module

public import JordanDiagram.Algebra.AdelicApprox

/-!
# The classes of the adelic genus are chains

Keep the set-up of `AdelicGenus`: a chain of `Z[1/2]`-spans `Lᵢ` of families `bᵢ` inside the
`ℚ`-spans `Wᵢ`, the adelic group `G(𝔸_f)`, its rational points `Γ` and the level `K`, the stabilizer
of every `Ô' Lᵢ`.

An element `g` of `G(𝔸_f)` gives the chain with members `Lᵢ^g = Wᵢ ∩ g (Ô' Lᵢ)` (`classMember`):
the vectors of `Wᵢ` whose image in `𝔸_f ⊗ E` lies in `g (Ô' Lᵢ)`. For `g = 1` this is the original
chain (`classMember_one`).

`card_classAut`: the stabilizer `Γ ∩ g K g⁻¹` of the class of `g` is the automorphism group of the
chain `Lᵢ^g`, the isometries of `E` preserving every `Lᵢ^g` (`classChainAut`).

The inclusion of the automorphisms of `Lᵢ^g` into `Γ ∩ g K g⁻¹` rests on strong approximation
(`exists_sub_mem_dyadicAdeles`): the members `Lᵢ^g` span `g (Ô' Lᵢ)` over `Ô'`
(`mem_classSpan`), and some nonzero integer multiple of every vector of `bᵢ` lies in `Lᵢ^g`
(`exists_smul_mem_classMember`), so the `Lᵢ^g` also span the `Wᵢ` over `ℚ`.

## Sources

* The lattice in the genus attached to an adelic point, and its automorphism group as
  `Γ ∩ g K g⁻¹`: V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press,
  1994, chapter 8; J. W. S. Cassels, *Rational Quadratic Forms*, Academic Press, 1978.
-/

@[expose] public noncomputable section

open IsDedekindDomain TensorProduct

namespace AdelicGenus

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
variable {B : LinearMap.BilinForm ℚ E} {ι : Type*} {κ : ι → Type*} {b : ∀ i, κ i → E}

section Coeff

variable (b)

theorem sum_mem_adelicMember {i : ι} [Fintype (κ i)] (a : κ i → Af)
    (ha : ∀ l, a l ∈ dyadicAdeles) : ∑ l, a l • toAf (b i l) ∈ adelicMember b i :=
  Submodule.sum_mem _ fun l _ =>
    Submodule.smul_mem (adelicMember b i) (⟨a l, ha l⟩ : dyadicAdeles) (Submodule.subset_span ⟨l, rfl⟩)

theorem exists_coeff_of_mem_adelicMember {i : ι} [Fintype (κ i)] {y : Af ⊗[ℚ] E}
    (hy : y ∈ adelicMember b i) :
    ∃ a : κ i → Af, (∀ l, a l ∈ dyadicAdeles) ∧ ∑ l, a l • toAf (b i l) = y := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun dyadicAdeles).1 hy
  exact ⟨fun l => a l, fun l => (a l).2, ha⟩

theorem exists_coeff_of_mem_adelicSpan {i : ι} [Fintype (κ i)] {y : Af ⊗[ℚ] E}
    (hy : y ∈ adelicSpan b i) : ∃ a : κ i → Af, ∑ l, a l • toAf (b i l) = y :=
  (Submodule.mem_span_range_iff_exists_fun Af).1 hy

end Coeff

variable (b) in
/-- The member `Lᵢ^g = Wᵢ ∩ g (Ô' Lᵢ)` of the chain of an adelic point `g`. -/
def classMember (g : Af ⊗[ℚ] E ≃ₗ[Af] Af ⊗[ℚ] E) (i : ι) : Submodule dyadic E where
  carrier := {x | x ∈ memberSpan b i ∧ g.symm (toAf x) ∈ adelicMember b i}
  add_mem' {x y} hx hy :=
    ⟨add_mem hx.1 hy.1, by rw [map_add, map_add]; exact add_mem hx.2 hy.2⟩
  zero_mem' := ⟨zero_mem _, by rw [map_zero, map_zero]; exact zero_mem _⟩
  smul_mem' d x hx := ⟨Submodule.smul_mem _ (d : ℚ) hx.1, by
    have : g.symm (toAf (d • x)) =
        (⟨algebraMap ℚ Af d, algebraMap_mem_dyadicAdeles.2 d.2⟩ : dyadicAdeles) •
          g.symm (toAf x) := by
      change g.symm (toAf ((d : ℚ) • x)) = algebraMap ℚ Af d • g.symm (toAf x)
      rw [toAf_smul, map_smul]
    rw [this]
    exact Submodule.smul_mem _ _ hx.2⟩

theorem mem_classMember {g : Af ⊗[ℚ] E ≃ₗ[Af] Af ⊗[ℚ] E} {i : ι} {x : E} :
    x ∈ classMember b g i ↔ x ∈ memberSpan b i ∧ g.symm (toAf x) ∈ adelicMember b i := Iff.rfl

/-- For `g = 1` the chain of `g` is the original chain. -/
theorem classMember_one (hb : ∀ i, LinearIndependent ℚ (b i)) [∀ i, Fintype (κ i)] (i : ι) :
    classMember b 1 i = member b i := by
  ext x
  exact ⟨fun hx => mem_member_of_toAf_mem (hb i) hx.1 hx.2,
    fun hx => ⟨member_le_memberSpan hx, toAf_mem_adelicMember hx⟩⟩

variable (B b) in
/-- The automorphisms of the chain of `g`: isometries of `E` preserving every `Lᵢ^g`. -/
def classChainAut (g : Af ⊗[ℚ] E ≃ₗ[Af] Af ⊗[ℚ] E) : Subgroup (E ≃ₗ[ℚ] E) :=
  stabSub B fun i => (classMember b g i : Set E)

/-- The `Ô'`-span of the image of `Lᵢ^g`. -/
def classSpan (g : Af ⊗[ℚ] E ≃ₗ[Af] Af ⊗[ℚ] E) (i : ι) : Submodule dyadicAdeles (Af ⊗[ℚ] E) :=
  Submodule.span dyadicAdeles (toAf '' (classMember b g i : Set E))

/-- `g⁻¹` maps the span of `Lᵢ^g` into `Ô' Lᵢ`. -/
theorem symm_mem_of_mem_classSpan {g : Af ⊗[ℚ] E ≃ₗ[Af] Af ⊗[ℚ] E} {i : ι} {y : Af ⊗[ℚ] E}
    (hy : y ∈ classSpan (b := b) g i) : g.symm y ∈ adelicMember b i := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    exact hx.2
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy =>
    have : g.symm (c • y) = c • g.symm y := g.symm.map_smul (c : Af) y
    rw [this]
    exact Submodule.smul_mem _ _ hy

variable [∀ i, Fintype (κ i)]

/-- Some nonzero integer multiple of every vector of `bᵢ` lies in `Lᵢ^g`. -/
theorem exists_smul_mem_classMember {g : Af ⊗[ℚ] E ≃ₗ[Af] Af ⊗[ℚ] E} (hg : g ∈ adelicGroup B b)
    (i : ι) : ∃ N : ℕ, N ≠ 0 ∧ ∀ k, (N : ℚ) • b i k ∈ classMember b g i := by
  have hg' : g⁻¹ ∈ adelicGroup B b := inv_mem hg
  have hc : ∀ k, g.symm (toAf (b i k)) ∈ adelicSpan b i := fun k =>
    (hg'.2 i (toAf (b i k))).2 (Submodule.subset_span ⟨k, rfl⟩)
  choose c hc using fun k => exists_coeff_of_mem_adelicSpan b (hc k)
  obtain ⟨N, hN, hNc⟩ := exists_nat_mul_mem_integralAdeles (Finset.univ : Finset (κ i × κ i))
    fun kl => c kl.1 kl.2
  refine ⟨N, hN, fun k => ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩), ?_⟩⟩
  rw [toAf_smul, map_smul, ← hc k, Finset.smul_sum]
  have e : ∀ l, algebraMap ℚ Af (N : ℚ) • c k l • toAf (b i l) =
      ((N : Af) * c k l) • toAf (b i l) := fun l => by
    rw [smul_smul, map_natCast]
  simp only [e]
  exact sum_mem_adelicMember b _ fun l =>
    integralAdeles_le_dyadicAdeles (hNc (k, l) (Finset.mem_univ _))

/-- **Lattice recovery**: the members `Lᵢ^g` span `g (Ô' Lᵢ)` over `Ô'`. -/
theorem mem_classSpan {g : Af ⊗[ℚ] E ≃ₗ[Af] Af ⊗[ℚ] E} (hg : g ∈ adelicGroup B b) {i : ι}
    {y : Af ⊗[ℚ] E} (hy : g.symm y ∈ adelicMember b i) : y ∈ classSpan (b := b) g i := by
  obtain ⟨N, hN, hNb⟩ := exists_smul_mem_classMember hg i
  set u := algebraMap ℚ Af (N : ℚ)
  set u' := algebraMap ℚ Af (N : ℚ)⁻¹
  have hu : u' * u = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (by exact_mod_cast hN), map_one]
  -- the image of each vector of `bᵢ` lies in the span
  have himg : ∀ k, g (toAf (b i k)) ∈ classSpan (b := b) g i := by
    intro k
    obtain ⟨e, he⟩ := exists_coeff_of_mem_adelicSpan b
      ((hg.2 i (toAf (b i k))).2 (Submodule.subset_span ⟨k, rfl⟩))
    choose q hq using fun l => exists_sub_mem_dyadicAdeles (u' * e l)
    set z : κ i → Af := fun l => u' * e l - algebraMap ℚ Af (q l)
    have hez : ∀ l, e l = algebraMap ℚ Af ((N : ℚ) * q l) + z l * u := fun l => by
      simp only [z, map_mul]
      linear_combination (-(e l)) * hu
    -- the rest `∑ zₗ (N bₗ)` lies in the span
    set R := ∑ l, (⟨z l, hq l⟩ : dyadicAdeles) • toAf ((N : ℚ) • b i l)
    have hR : R ∈ classSpan (b := b) g i :=
      Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hNb l, rfl⟩)
    -- the rational part `w = ∑ N qₗ bₗ`
    set w := ∑ l, ((N : ℚ) * q l) • b i l
    have hsplit : g (toAf (b i k)) = toAf w + R := by
      rw [← he]
      simp only [w, R, map_sum, toAf_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      change _ = _ + z l • (u • toAf (b i l))
      rw [smul_smul, ← add_smul, ← hez l]
    have hw : w ∈ classMember b g i := by
      refine ⟨Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨l, rfl⟩), ?_⟩
      have : toAf w = g (toAf (b i k)) - R := by rw [hsplit, add_sub_cancel_right]
      rw [this, map_sub, LinearEquiv.symm_apply_apply]
      exact sub_mem (Submodule.subset_span ⟨k, rfl⟩) (symm_mem_of_mem_classSpan hR)
    rw [hsplit]
    exact add_mem (Submodule.subset_span ⟨w, hw, rfl⟩) hR
  obtain ⟨a, ha, hay⟩ := exists_coeff_of_mem_adelicMember b hy
  have : y = ∑ l, (⟨a l, ha l⟩ : dyadicAdeles) • g (toAf (b i l)) := by
    rw [← g.apply_symm_apply y, ← hay, map_sum]
    exact Finset.sum_congr rfl fun l _ => g.map_smul (a l) _
  rw [this]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (himg l)

/-- An automorphism of the chain of `g` preserves every `Wᵢ`. -/
theorem classChainAut_le_ratGroup {g : Af ⊗[ℚ] E ≃ₗ[Af] Af ⊗[ℚ] E} (hg : g ∈ adelicGroup B b) :
    classChainAut B b g ≤ ratGroup B b := by
  have key : ∀ γ : E ≃ₗ[ℚ] E, γ ∈ classChainAut B b g → ∀ i y, y ∈ memberSpan b i →
      γ y ∈ memberSpan b i := by
    intro γ hγ i y hy
    obtain ⟨N, hN, hNb⟩ := exists_smul_mem_classMember hg i
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, rfl⟩ := hz
      have h := ((hγ.2 i _).2 (hNb k)).1
      rw [map_smul] at h
      have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
      simpa [smul_smul, inv_mul_cancel₀ hN'] using Submodule.smul_mem _ (N : ℚ)⁻¹ h
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy
  intro γ hγ
  refine ⟨hγ.1, fun i y => ⟨fun h => ?_, key γ hγ i y⟩⟩
  have := key γ⁻¹ (inv_mem hγ) i _ h
  rwa [show γ⁻¹ (γ y) = y from γ.symm_apply_apply y] at this

omit [∀ i, Fintype (κ i)] in
/-- The base change of an automorphism of the chain of `g` maps the span of `Lᵢ^g` into
itself. -/
theorem baseChangeHom_mem_classSpan {g : Af ⊗[ℚ] E ≃ₗ[Af] Af ⊗[ℚ] E} {γ : E ≃ₗ[ℚ] E}
    (hγ : γ ∈ classChainAut B b g) {i : ι} {y : Af ⊗[ℚ] E} (hy : y ∈ classSpan (b := b) g i) :
    baseChangeHom γ y ∈ classSpan (b := b) g i := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    rw [baseChangeHom_toAf]
    exact Submodule.subset_span ⟨γ x, (hγ.2 i x).2 hx, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy =>
    have : baseChangeHom γ (c • y) = c • baseChangeHom γ y :=
      (baseChangeHom γ).map_smul (c : Af) y
    rw [this]
    exact Submodule.smul_mem _ _ hy

/-- The base change of an automorphism of the chain of `g` lies in `g K g⁻¹`. -/
theorem conj_mem_adelicStab {g : Af ⊗[ℚ] E ≃ₗ[Af] Af ⊗[ℚ] E} (hg : g ∈ adelicGroup B b)
    {γ : E ≃ₗ[ℚ] E} (hγ : γ ∈ classChainAut B b g) :
    g⁻¹ * baseChangeHom γ * g ∈ adelicStab B b := by
  have key : ∀ γ : E ≃ₗ[ℚ] E, γ ∈ classChainAut B b g → ∀ i z, z ∈ adelicMember b i →
      (g⁻¹ * baseChangeHom γ * g) z ∈ adelicMember b i := by
    intro γ hγ i z hz
    have hgz : g z ∈ classSpan (b := b) g i :=
      mem_classSpan hg (by rwa [LinearEquiv.symm_apply_apply])
    exact symm_mem_of_mem_classSpan (baseChangeHom_mem_classSpan hγ hgz)
  have hG : g⁻¹ * baseChangeHom γ * g ∈ adelicGroup B b :=
    mul_mem (mul_mem (inv_mem hg)
      (baseChangeHom_mem_adelicGroup (classChainAut_le_ratGroup hg hγ))) hg
  refine ⟨hG.1, fun i z => ⟨fun h => ?_, key γ hγ i z⟩⟩
  have := key γ⁻¹ (inv_mem hγ) i _ h
  have e : (g⁻¹ * baseChangeHom γ⁻¹ * g) ((g⁻¹ * baseChangeHom γ * g) z) = z := by
    rw [← LinearEquiv.mul_apply, map_inv]
    simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, inv_mul_cancel]
    rfl
  rwa [e] at this

omit [∀ i, Fintype (κ i)] in
/-- A rational isometry preserving every `Wᵢ` whose base change lies in `g K g⁻¹` is an
automorphism of the chain of `g`. -/
theorem mem_classChainAut {g : Af ⊗[ℚ] E ≃ₗ[Af] Af ⊗[ℚ] E} {γ : E ≃ₗ[ℚ] E}
    (hγ : γ ∈ ratGroup B b) (hK : g⁻¹ * baseChangeHom γ * g ∈ adelicStab B b) :
    γ ∈ classChainAut B b g := by
  have key : ∀ γ : E ≃ₗ[ℚ] E, γ ∈ ratGroup B b → g⁻¹ * baseChangeHom γ * g ∈ adelicStab B b →
      ∀ i x, x ∈ classMember b g i → γ x ∈ classMember b g i := by
    intro γ hγ hK i x hx
    refine ⟨(hγ.2 i x).2 hx.1, ?_⟩
    have := (hK.2 i _).2 hx.2
    rwa [LinearEquiv.mul_apply, LinearEquiv.mul_apply, LinearEquiv.apply_symm_apply,
      baseChangeHom_toAf] at this
  have hKinv : g⁻¹ * baseChangeHom γ⁻¹ * g ∈ adelicStab B b := by
    have := inv_mem hK
    rwa [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, ← map_inv] at this
  refine ⟨hγ.1, fun i x => ⟨fun h => ?_, key γ hγ hK i x⟩⟩
  have := key γ⁻¹ (inv_mem hγ) hKinv i _ h
  rwa [show γ⁻¹ (γ x) = x from γ.symm_apply_apply x] at this

/-- **The class of `g` in the genus**: the stabilizer `Γ ∩ g K g⁻¹` is the automorphism group of
the chain `Lᵢ^g = Wᵢ ∩ g (Ô' Lᵢ)`. -/
theorem card_classAut (g : adelicGroup B b) :
    Nat.card (DoubleCoset.classAut (ratImage B b) (adelicLevel B b) g) =
      Nat.card (classChainAut B b g.1) := by
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun γ => ⟨⟨baseChangeHom γ.1,
    baseChangeHom_mem_adelicGroup (classChainAut_le_ratGroup g.2 γ.2)⟩, ?_⟩) ⟨?_, ?_⟩)
  · rw [DoubleCoset.mem_classAut]
    exact ⟨Subgroup.mem_subgroupOf.2 ⟨γ.1, classChainAut_le_ratGroup g.2 γ.2, rfl⟩,
      Subgroup.mem_subgroupOf.2 (conj_mem_adelicStab g.2 γ.2)⟩
  · intro γ γ' h
    exact Subtype.ext (baseChangeHom_injective
      (congrArg (fun δ : DoubleCoset.classAut (ratImage B b) (adelicLevel B b) g =>
        ((δ : adelicGroup B b) : Af ⊗[ℚ] E ≃ₗ[Af] Af ⊗[ℚ] E)) h))
  · rintro ⟨δ, hδ⟩
    rw [DoubleCoset.mem_classAut] at hδ
    obtain ⟨hΓ, hK⟩ := hδ
    obtain ⟨γ, hγ, hγδ⟩ := Subgroup.mem_subgroupOf.1 hΓ
    have hK' : g.1⁻¹ * baseChangeHom γ * g.1 ∈ adelicStab B b := by
      rw [hγδ]
      exact Subgroup.mem_subgroupOf.1 hK
    exact ⟨⟨γ, mem_classChainAut hγ hK'⟩, Subtype.ext (Subtype.ext hγδ)⟩

/-- **The mass as a sum over chains**: the mass of the genus is `∑ 1 / #Aut(Lᵢ^g)`, with one chain
`Lᵢ^g` for each class. -/
theorem genusMass_eq :
    genusMass B b = ∑ᶠ c : genus B b, (Nat.card (classChainAut B b c.out.1) : ℚ)⁻¹ := by
  unfold genusMass DoubleCoset.mass DoubleCoset.classSum
  refine finsum_congr fun c => ?_
  rw [card_classAut, Pi.one_apply, mul_one]

end AdelicGenus
