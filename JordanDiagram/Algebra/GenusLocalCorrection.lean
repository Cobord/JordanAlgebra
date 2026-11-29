module

public import JordanDiagram.Algebra.AdelicLocal

/-!
# The local correction between two genera

Keep the set-up of `AdelicGenus`, and take two chains `b`, `b'` in `E` with the same `ℚ`-spans
`Wᵢ`. Their members `Lᵢ`, `L'ᵢ` agree at all but finitely many primes: away from the primes where
some rational coordinate of `b'` in `b`, or of `b` in `b'`, is not integral
(`exists_finset_agree`). So their levels `K`, `K'` inside the same group `G(𝔸_f)`
(`adelicGroup_eq`) agree away from a finite set `S` of primes, and:

* `relIndex_adelicStab_eq_prod`: `[K : K ∩ K']` is the product of the local indices
  `[K_p : K_p ∩ K'_p]` over `p ∈ S`, each equal to `1` for `p ∉ S`;
* `relIndex_mul_genusMass`: when these indices are finite and the genus of `b` has finitely many
  classes, `[K' : K ∩ K'] · mass(L') = [K : K ∩ K'] · mass(L)`.

Together: `mass(L') = mass(L) · ∏_{p ∈ S} [K_p : K_p ∩ K'_p] / [K'_p : K_p ∩ K'_p]`
(`genusMass_local_correction`).
-/

@[expose] public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum TensorProduct

namespace AdelicGenus

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : LinearMap.BilinForm ℚ E} {ι : Type*}
  {κ κ' : ι → Type*} {b : ∀ i, κ i → E} {b' : ∀ i, κ' i → E}

theorem mem_adelicSpan_of_mem_adelicMember {i : ι} {y : Af ⊗[ℚ] E} (hy : y ∈ adelicMember b i) :
    y ∈ adelicSpan b i := by
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul c y _ hy => exact Submodule.smul_mem _ (c : Af) hy

theorem adelicSpan_eq (hspan : ∀ i, memberSpan b' i = memberSpan b i) (i : ι) :
    adelicSpan b' i = adelicSpan b i := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    exact toAf_mem_adelicSpan (hspan i ▸ Submodule.subset_span ⟨k, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    exact toAf_mem_adelicSpan ((hspan i).symm ▸ Submodule.subset_span ⟨k, rfl⟩)

/-- Chains with the same `ℚ`-spans have the same adelic group. -/
theorem adelicGroup_eq (hspan : ∀ i, memberSpan b' i = memberSpan b i) :
    adelicGroup B b' = adelicGroup B b := by
  unfold adelicGroup
  simp only [adelicSpan_eq hspan]

theorem ratGroup_eq (hspan : ∀ i, memberSpan b' i = memberSpan b i) :
    ratGroup B b' = ratGroup B b := by
  unfold ratGroup
  simp only [hspan]

/-- The level lies in the adelic group. -/
theorem adelicStab_le_adelicGroup : adelicStab B b ≤ adelicGroup B b := by
  have key : ∀ g ∈ adelicStab B b, ∀ i y, y ∈ adelicSpan b i → g y ∈ adelicSpan b i := by
    intro g hg i y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      exact mem_adelicSpan_of_mem_adelicMember ((hg.2 i z).2 (Submodule.subset_span hz))
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
  intro g hg
  refine ⟨hg.1, fun i y => ⟨fun h => ?_, key g hg i y⟩⟩
  have := key g⁻¹ (inv_mem hg) i _ h
  rwa [LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply] at this

/-- Away from finitely many primes, the members of `b'` lie in those of `b`. -/
theorem exists_finset_one_sub_smul_mem [Finite ι] [∀ i, Fintype (κ i)] [∀ i, Finite (κ' i)]
    (hspan : ∀ i, memberSpan b' i ≤ memberSpan b i) :
    ∃ S : Finset (HeightOneSpectrum ℤ), ∀ i x, x ∈ adelicMember b' i →
      (1 - indicator S) • x ∈ adelicMember b i := by
  have hc : ∀ i k, ∃ c : κ i → ℚ, ∑ l, c l • b i l = b' i k := fun i k =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hspan i (Submodule.subset_span ⟨k, rfl⟩))
  choose c hc using hc
  have hfin : (⋃ i, ⋃ k, ⋃ l, {v : HeightOneSpectrum ℤ |
      1 < Valued.v (algebraMap ℚ Af (c i k l) v)}).Finite :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun k => Set.finite_iUnion fun l =>
      FiniteAdeleRing.finite_valued_one_lt _
  refine ⟨hfin.toFinset, fun i x hx => ?_⟩
  set e := indicator (hfin.toFinset : Set (HeightOneSpectrum ℤ))
  have hgen : ∀ k, (1 - e) • toAf (b' i k) ∈ adelicMember b i := by
    intro k
    rw [← hc i k, map_sum, Finset.smul_sum]
    have h : ∀ l, (1 - e) • toAf (c i k l • b i l) =
        ((1 - e) * algebraMap ℚ Af (c i k l)) • toAf (b i l) := fun l => by
      rw [toAf_smul, smul_smul]
    simp only [h]
    refine sum_mem_adelicMember b _ fun l => integralAdeles_le_dyadicAdeles
      (one_sub_indicator_mul_mem fun v hv => ?_)
    rw [Set.Finite.coe_toFinset]
    exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨l, hv⟩⟩⟩
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, rfl⟩ := hz
    exact hgen k
  | zero => rw [smul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
  | smul a y _ hy =>
    have : (1 - e) • (a • y) = a • ((1 - e) • y) := smul_comm (1 - e) (a : Af) y
    rw [this]
    exact Submodule.smul_mem _ a hy

theorem one_sub_smul_mem_of_subset {S T : Set (HeightOneSpectrum ℤ)} (hST : S ⊆ T) {i : ι}
    {x : Af ⊗[ℚ] E} (hx : (1 - indicator S) • x ∈ adelicMember b i) :
    (1 - indicator T) • x ∈ adelicMember b i := by
  rw [← one_sub_indicator_mul_of_subset hST, ← smul_smul]
  exact Submodule.smul_mem _ (⟨_, one_sub_indicator_mem T⟩ : dyadicAdeles) hx

/-- **Two chains with the same spans agree away from finitely many primes.** -/
theorem exists_finset_agree [Finite ι] [∀ i, Fintype (κ i)] [∀ i, Fintype (κ' i)]
    (hspan : ∀ i, memberSpan b' i = memberSpan b i) :
    ∃ S : Finset (HeightOneSpectrum ℤ),
      (∀ i x, x ∈ adelicMember b' i → (1 - indicator S) • x ∈ adelicMember b i) ∧
      (∀ i x, x ∈ adelicMember b i → (1 - indicator S) • x ∈ adelicMember b' i) := by
  classical
  obtain ⟨S₁, h₁⟩ := exists_finset_one_sub_smul_mem (b := b) (b' := b') fun i => (hspan i).le
  obtain ⟨S₂, h₂⟩ := exists_finset_one_sub_smul_mem (b := b') (b' := b) fun i => (hspan i).ge
  refine ⟨S₁ ∪ S₂, fun i x hx => ?_, fun i x hx => ?_⟩
  · exact one_sub_smul_mem_of_subset (by simp) (h₁ i x hx)
  · exact one_sub_smul_mem_of_subset (by simp) (h₂ i x hx)

/-- **The index between the levels of two chains with the same spans, as local indices.** There
is a finite set `S` of primes with `[K : K ∩ K'] = ∏_{p ∈ S} [K_p : K_p ∩ K'_p]` and
`[K' : K ∩ K'] = ∏_{p ∈ S} [K'_p : K_p ∩ K'_p]`, all local indices being `1` away from `S`. -/
theorem relIndex_adelicStab_eq_prod [Finite ι] [∀ i, Fintype (κ i)] [∀ i, Fintype (κ' i)]
    (hspan : ∀ i, memberSpan b' i = memberSpan b i) :
    ∃ S : Finset (HeightOneSpectrum ℤ),
      (adelicStab B b').relIndex (adelicStab B b) =
        ∏ p ∈ S, (adelicStab B b').relIndex (localPart p (adelicStab B b)) ∧
      (adelicStab B b).relIndex (adelicStab B b') =
        ∏ p ∈ S, (adelicStab B b).relIndex (localPart p (adelicStab B b')) ∧
      ∀ p ∉ S, (adelicStab B b').relIndex (localPart p (adelicStab B b)) = 1 ∧
        (adelicStab B b).relIndex (localPart p (adelicStab B b')) = 1 := by
  obtain ⟨S, h, h'⟩ := exists_finset_agree hspan
  have hO : ∀ T, indicator T ∈ dyadicAdeles := fun T =>
    integralAdeles_le_dyadicAdeles (indicator_mem_integralAdeles T)
  have hK : ∀ T : Set (HeightOneSpectrum ℤ), ∀ k ∈ adelicStab B b,
      localize (indicator T) (isIdempotentElem_indicator T) k ∈ adelicStab B b :=
    fun T _ hk => localize_mem_stabSub _ (hO T) hk
  have hK' : ∀ T : Set (HeightOneSpectrum ℤ), ∀ k ∈ adelicStab B b',
      localize (indicator T) (isIdempotentElem_indicator T) k ∈ adelicStab B b' :=
    fun T _ hk => localize_mem_stabSub _ (hO T) hk
  have hagree : ∀ k ∈ adelicStab B b,
      localize (indicator S) (isIdempotentElem_indicator _) k = 1 → k ∈ adelicStab B b' :=
    fun _ hk h1 => mem_stabSub_of_agree _ (hO _) h h' hk h1
  have hagree' : ∀ k ∈ adelicStab B b',
      localize (indicator S) (isIdempotentElem_indicator _) k = 1 → k ∈ adelicStab B b :=
    fun _ hk h1 => mem_stabSub_of_agree _ (hO _) h' h hk h1
  exact ⟨S, relIndex_eq_prod_local S hK hK' hagree,
    relIndex_eq_prod_local S hK' hK hagree',
    fun p hp => ⟨relIndex_localPart_eq_one hagree hp, relIndex_localPart_eq_one hagree' hp⟩⟩

theorem mass_subgroupOf_congr {X : Type*} [Group X] {G G' : Subgroup X} (h : G = G')
    (Γ K : Subgroup X) :
    DoubleCoset.mass (Γ.subgroupOf G) (K.subgroupOf G) =
      DoubleCoset.mass (Γ.subgroupOf G') (K.subgroupOf G') := by
  subst h
  rfl

/-- The mass of the genus of `b'`, computed inside the adelic group of `b`. -/
theorem genusMass_eq_of_span (hspan : ∀ i, memberSpan b' i = memberSpan b i) :
    genusMass B b' = DoubleCoset.mass (ratImage B b)
      ((adelicStab B b').subgroupOf (adelicGroup B b)) := by
  unfold genusMass ratImage adelicLevel
  rw [ratGroup_eq hspan]
  exact mass_subgroupOf_congr (adelicGroup_eq hspan) _ _

/-- **The masses of two genera with the same spans.** If the levels `K`, `K'` meet with finite
index in each and the genus of `b` has finitely many classes, then
`[K' : K ∩ K'] · mass(L') = [K : K ∩ K'] · mass(L)`. -/
theorem relIndex_mul_genusMass (hspan : ∀ i, memberSpan b' i = memberSpan b i)
    [Finite (genus B b)] (hfin : (adelicStab B b').relIndex (adelicStab B b) ≠ 0)
    (hfin' : (adelicStab B b).relIndex (adelicStab B b') ≠ 0) :
    ((adelicStab B b).relIndex (adelicStab B b') : ℚ) * genusMass B b' =
      (adelicStab B b').relIndex (adelicStab B b) * genusMass B b := by
  set G := adelicGroup B b
  set K := (adelicStab B b).subgroupOf G
  set K'' := (adelicStab B b').subgroupOf G
  have hle : adelicStab B b ≤ G := adelicStab_le_adelicGroup
  have hle' : adelicStab B b' ≤ G := by
    change adelicStab B b' ≤ adelicGroup B b
    rw [← adelicGroup_eq hspan]
    exact adelicStab_le_adelicGroup
  have e1 : (K ⊓ K'').relIndex K = (adelicStab B b').relIndex (adelicStab B b) := by
    rw [Subgroup.inf_relIndex_left, Subgroup.relIndex_subgroupOf hle]
  have e2 : (K ⊓ K'').relIndex K'' = (adelicStab B b).relIndex (adelicStab B b') := by
    rw [Subgroup.inf_relIndex_right, Subgroup.relIndex_subgroupOf hle']
  have : ((K ⊓ K'').subgroupOf K).FiniteIndex :=
    Subgroup.finiteIndex_iff.2 (by rw [← Subgroup.relIndex, e1]; exact hfin)
  have : ((K ⊓ K'').subgroupOf K'').FiniteIndex :=
    Subgroup.finiteIndex_iff.2 (by rw [← Subgroup.relIndex, e2]; exact hfin')
  have : Finite (DoubleCoset.Quotient ((ratImage B b : Subgroup G) : Set G) K) :=
    ‹Finite (genus B b)›
  have h := DoubleCoset.relIndex_mul_mass (Γ := ratImage B b) (K := K) (K'' := K'')
  rw [e1, e2] at h
  rw [genusMass_eq_of_span hspan]
  exact h

/-- **The local correction.** For two chains with the same spans, with finitely many classes in
the genus of `b` and levels meeting with finite index, there is a finite set `S` of primes with
`mass(L') · ∏_{p ∈ S} [K'_p : K_p ∩ K'_p] = mass(L) · ∏_{p ∈ S} [K_p : K_p ∩ K'_p]`, every local
index being `1` at the primes outside `S`. -/
theorem genusMass_local_correction [Finite ι] [∀ i, Fintype (κ i)] [∀ i, Fintype (κ' i)]
    (hspan : ∀ i, memberSpan b' i = memberSpan b i) [Finite (genus B b)]
    (hfin : (adelicStab B b').relIndex (adelicStab B b) ≠ 0)
    (hfin' : (adelicStab B b).relIndex (adelicStab B b') ≠ 0) :
    ∃ S : Finset (HeightOneSpectrum ℤ),
      (∏ p ∈ S, ((adelicStab B b).relIndex (localPart p (adelicStab B b')) : ℚ)) *
          genusMass B b' =
        (∏ p ∈ S, ((adelicStab B b').relIndex (localPart p (adelicStab B b)) : ℚ)) *
          genusMass B b ∧
      ∀ p ∉ S, (adelicStab B b').relIndex (localPart p (adelicStab B b)) = 1 ∧
        (adelicStab B b).relIndex (localPart p (adelicStab B b')) = 1 := by
  obtain ⟨S, h₁, h₂, h₃⟩ := relIndex_adelicStab_eq_prod (B := B) hspan
  refine ⟨S, ?_, h₃⟩
  have h := relIndex_mul_genusMass hspan hfin hfin'
  rw [h₁, h₂] at h
  push_cast at h
  exact h

end AdelicGenus
