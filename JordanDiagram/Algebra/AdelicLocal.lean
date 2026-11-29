module

public import JordanDiagram.Algebra.GenusClasses
public import JordanDiagram.MathlibMissing.ClassSumIndex

/-!
# Local parts of the level

An idempotent `e` of a commutative ring `A` splits an `A`-module as `e M ⊕ (1 - e) M`. An
automorphism `g` of `M` restricts to the automorphism `localize e g` acting as `g` on `e M` and as
the identity on `(1 - e) M` (`localize`); this is a group homomorphism, and
`localize e g * localize f g = localize (e + f) g` for orthogonal idempotents. The part of a
subgroup `K` at `e` is the subgroup of elements acting trivially on `(1 - e) M` (`part`).

For `A = 𝔸_f` and `e` the indicator of a set of primes, `part e K` is the part of `K` at those
primes. In particular the local level `K_p` is the part of `K` at the indicator of `p`
(`indicator`).

`relIndex_eq_prod_local`: for two levels `K`, `K'` closed under `localize` that agree away from a
finite set `S` of primes, the index `[K : K ∩ K']` is the product over `p ∈ S` of the local indices
`[K_p : K_p ∩ K'_p]`, and the local index at a prime outside `S` is `1`.
-/

@[expose] public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum TensorProduct

namespace AdelicGenus

section Localize

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- The automorphism acting as `g` on `e M` and as the identity on `(1 - e) M`. -/
def localize (e : A) (he : IsIdempotentElem e) : (M ≃ₗ[A] M) →* (M ≃ₗ[A] M) where
  toFun g := LinearEquiv.ofLinearMap (e • g.toLinearMap + (1 - e) • LinearMap.id)
    (e • g.symm.toLinearMap + (1 - e) • LinearMap.id) (by
      ext x
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearEquiv.coe_coe, LinearMap.id_coe, id_eq, map_add, map_smul,
        LinearEquiv.apply_symm_apply, smul_add, smul_smul, he.eq, (he.one_sub).eq,
        he.mul_one_sub_self, he.one_sub_mul_self, zero_smul, add_zero, zero_add]
      rw [← add_smul, add_sub_cancel, one_smul]) (by
      ext x
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearEquiv.coe_coe, LinearMap.id_coe, id_eq, map_add, map_smul,
        LinearEquiv.symm_apply_apply, smul_add, smul_smul, he.eq, (he.one_sub).eq,
        he.mul_one_sub_self, he.one_sub_mul_self, zero_smul, add_zero, zero_add]
      rw [← add_smul, add_sub_cancel, one_smul])
  map_one' := by
    ext x
    change e • x + (1 - e) • x = x
    rw [← add_smul, add_sub_cancel, one_smul]
  map_mul' g h := by
    ext x
    change e • g (h x) + (1 - e) • x =
      e • g (e • h x + (1 - e) • x) + (1 - e) • (e • h x + (1 - e) • x)
    simp only [map_add, map_smul, smul_add, smul_smul, he.eq, (he.one_sub).eq,
      he.mul_one_sub_self, he.one_sub_mul_self, zero_smul, add_zero, zero_add]

variable {e f : A}

theorem localize_apply (he : IsIdempotentElem e) (g : M ≃ₗ[A] M) (x : M) :
    localize e he g x = e • g x + (1 - e) • x := rfl

theorem localize_congr {e' : A} (h : e = e') (he : IsIdempotentElem e) (he' : IsIdempotentElem e') :
    localize (M := M) e he = localize e' he' := by
  subst h
  rfl

theorem localize_one (g : M ≃ₗ[A] M) : localize 1 IsIdempotentElem.one g = g := by
  ext x
  simp [localize_apply]

theorem localize_zero (g : M ≃ₗ[A] M) : localize 0 IsIdempotentElem.zero g = 1 := by
  ext x
  simp [localize_apply]

theorem localize_localize (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (g : M ≃ₗ[A] M) :
    localize e he (localize f hf g) = localize (e * f) (he.mul hf) g := by
  ext x
  simp only [localize_apply, smul_add, smul_smul]
  rw [add_assoc, ← add_smul]
  congr 2
  ring

theorem isIdempotentElem_add (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hef : e * f = 0) :
    IsIdempotentElem (e + f) := by
  have hfe : f * e = 0 := by rw [mul_comm, hef]
  change (e + f) * (e + f) = e + f
  rw [add_mul, mul_add, mul_add, he.eq, hf.eq, hef, hfe, add_zero, zero_add]

/-- For orthogonal idempotents the restrictions multiply to the restriction to the sum. -/
theorem localize_mul_localize (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : e * f = 0) (g : M ≃ₗ[A] M) :
    localize e he g * localize f hf g = localize (e + f) (isIdempotentElem_add he hf hef) g := by
  have hfe : f * e = 0 := by rw [mul_comm, hef]
  have c1 : f * (1 - e) = f := by rw [mul_sub, mul_one, hfe, sub_zero]
  have c2 : (1 - f) * e = e := by rw [sub_mul, one_mul, hfe, sub_zero]
  have c3 : (1 - f) * (1 - e) = 1 - (e + f) := by linear_combination hfe
  ext x
  simp only [LinearEquiv.mul_apply, localize_apply, map_add, map_smul, smul_add, smul_smul, hfe,
    c1, c2, c3, zero_smul, zero_add, add_smul]
  abel

theorem localize_mul_compl (he : IsIdempotentElem e) (g : M ≃ₗ[A] M) :
    localize e he g * localize (1 - e) he.one_sub g = g := by
  rw [localize_mul_localize he he.one_sub he.mul_one_sub_self,
    localize_congr (add_sub_cancel e 1) _ IsIdempotentElem.one, localize_one]

/-- The part of `K` at `e`: the elements acting trivially on `(1 - e) M`. -/
def part (e : A) (he : IsIdempotentElem e) (K : Subgroup (M ≃ₗ[A] M)) : Subgroup (M ≃ₗ[A] M) :=
  K ⊓ (localize (1 - e) he.one_sub).ker

theorem mem_part {he : IsIdempotentElem e} {K : Subgroup (M ≃ₗ[A] M)} {k : M ≃ₗ[A] M} :
    k ∈ part e he K ↔ k ∈ K ∧ localize (1 - e) he.one_sub k = 1 := Iff.rfl

theorem part_congr {e' : A} (h : e = e') (he : IsIdempotentElem e) (he' : IsIdempotentElem e')
    (K : Subgroup (M ≃ₗ[A] M)) : part e he K = part e' he' K := by
  subst h
  rfl

theorem localize_eq_self_of_mem_part {he : IsIdempotentElem e} {K : Subgroup (M ≃ₗ[A] M)}
    {k : M ≃ₗ[A] M} (hk : k ∈ part e he K) : localize e he k = k := by
  conv_rhs => rw [← localize_mul_compl he k, hk.2, mul_one]

/-- `localize e` kills the elements of the part at an orthogonal idempotent. -/
theorem localize_eq_one_of_mem_part (he : IsIdempotentElem e) {hf : IsIdempotentElem f}
    (hef : e * f = 0) {K : Subgroup (M ≃ₗ[A] M)} {k : M ≃ₗ[A] M} (hk : k ∈ part f hf K) :
    localize e he k = 1 := by
  rw [← localize_eq_self_of_mem_part hk, localize_localize,
    localize_congr hef _ IsIdempotentElem.zero, localize_zero]

theorem localize_mem_part (he : IsIdempotentElem e) {K : Subgroup (M ≃ₗ[A] M)}
    (hK : ∀ k ∈ K, localize e he k ∈ K) {k : M ≃ₗ[A] M} (hk : k ∈ K) :
    localize e he k ∈ part e he K := by
  refine ⟨hK k hk, ?_⟩
  change localize (1 - e) he.one_sub (localize e he k) = 1
  rw [localize_localize, localize_congr he.one_sub_mul_self _ IsIdempotentElem.zero, localize_zero]

variable {K K' : Subgroup (M ≃ₗ[A] M)}

/-- **Passing to a part.** If `K` is closed under `localize e` and agrees with `K'` on
`(1 - e) M`, then `[K : K ∩ K']` is the index for the parts at `e`. -/
theorem relIndex_eq_relIndex_part (he : IsIdempotentElem e) (hK : ∀ k ∈ K, localize e he k ∈ K)
    (hagree : ∀ k ∈ K, localize e he k = 1 → k ∈ K') :
    K'.relIndex K = K'.relIndex (part e he K) := by
  let φ : K →* part e he K :=
    { toFun := fun k => ⟨localize e he k, localize_mem_part he hK k.2⟩
      map_one' := by ext1; simp
      map_mul' := fun a b => by ext1; simp }
  have hφ : Function.Surjective φ := fun h =>
    ⟨⟨h, h.2.1⟩, Subtype.ext (localize_eq_self_of_mem_part h.2)⟩
  -- the complementary factor of `k ∈ K` lies in `K'`
  have hc : ∀ k ∈ K, localize (1 - e) he.one_sub k ∈ K' := fun k hk => by
    have h1 : localize (1 - e) he.one_sub k = (localize e he k)⁻¹ * k := by
      rw [eq_inv_mul_iff_mul_eq, localize_mul_compl]
    refine hagree _ ?_ ?_
    · rw [h1]
      exact mul_mem (inv_mem (hK k hk)) hk
    · rw [localize_localize, localize_congr he.mul_one_sub_self _ IsIdempotentElem.zero,
        localize_zero]
  have hcomap : K'.subgroupOf K = (K'.subgroupOf (part e he K)).comap φ := by
    ext k
    simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    change k.1 ∈ K' ↔ localize e he k.1 ∈ K'
    constructor
    · intro h
      have : localize e he k.1 = k.1 * (localize (1 - e) he.one_sub k.1)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, localize_mul_compl]
      rw [this]
      exact mul_mem h (inv_mem (hc k.1 k.2))
    · intro h
      rw [← localize_mul_compl he k.1]
      exact mul_mem h (hc k.1 k.2)
  rw [Subgroup.relIndex, Subgroup.relIndex, hcomap, Subgroup.index_comap_of_surjective _ hφ]

/-- **Orthogonal parts multiply.** For orthogonal idempotents `e`, `f`, with `K` and `K'` closed
under `localize e` and `localize f`, the index for the part at `e + f` is the product of the
indices for the parts at `e` and at `f`. -/
theorem relIndex_part_add (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hef : e * f = 0)
    (hKe : ∀ k ∈ K, localize e he k ∈ K) (hKf : ∀ k ∈ K, localize f hf k ∈ K)
    (hK'e : ∀ k ∈ K', localize e he k ∈ K') (hK'f : ∀ k ∈ K', localize f hf k ∈ K') :
    K'.relIndex (part (e + f) (isIdempotentElem_add he hf hef) K) =
      K'.relIndex (part e he K) * K'.relIndex (part f hf K) := by
  have hfe : f * e = 0 := by rw [mul_comm, hef]
  set hef' := isIdempotentElem_add he hf hef
  have hPe : ∀ k ∈ part (e + f) hef' K, localize e he k ∈ part e he K := fun k hk =>
    localize_mem_part he hKe hk.1
  have hPf : ∀ k ∈ part (e + f) hef' K, localize f hf k ∈ part f hf K := fun k hk =>
    localize_mem_part hf hKf hk.1
  let ψ : part (e + f) hef' K →* part e he K × part f hf K :=
    { toFun := fun k => (⟨_, hPe k k.2⟩, ⟨_, hPf k k.2⟩)
      map_one' := by ext <;> simp
      map_mul' := fun a b => by ext <;> simp }
  have hsplit : ∀ k ∈ part (e + f) hef' K, localize e he k * localize f hf k = k := fun k hk => by
    rw [localize_mul_localize he hf hef, localize_eq_self_of_mem_part hk]
  have hψ : Function.Surjective ψ := by
    rintro ⟨a, b⟩
    have h1 : (1 - (e + f)) * e = 0 := by
      rw [sub_mul, one_mul, add_mul, he.eq, hfe, add_zero, sub_self]
    have h2 : (1 - (e + f)) * f = 0 := by
      rw [sub_mul, one_mul, add_mul, hf.eq, hef, zero_add, sub_self]
    have hab : a.1 * b.1 ∈ part (e + f) hef' K := by
      refine ⟨mul_mem a.2.1 b.2.1, ?_⟩
      change localize (1 - (e + f)) hef'.one_sub (a.1 * b.1) = 1
      rw [map_mul, localize_eq_one_of_mem_part _ h1 a.2, localize_eq_one_of_mem_part _ h2 b.2,
        one_mul]
    refine ⟨⟨_, hab⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change localize e he (a.1 * b.1) = a.1
      rw [map_mul, localize_eq_self_of_mem_part a.2, localize_eq_one_of_mem_part he hef b.2,
        mul_one]
    · change localize f hf (a.1 * b.1) = b.1
      rw [map_mul, localize_eq_self_of_mem_part b.2, localize_eq_one_of_mem_part hf hfe a.2,
        one_mul]
  have hcomap : K'.subgroupOf (part (e + f) hef' K) =
      ((K'.subgroupOf (part e he K)).prod (K'.subgroupOf (part f hf K))).comap ψ := by
    ext k
    simp only [Subgroup.mem_comap, Subgroup.mem_prod, Subgroup.mem_subgroupOf]
    change (k : M ≃ₗ[A] M) ∈ K' ↔ localize e he k ∈ K' ∧ localize f hf k ∈ K'
    refine ⟨fun h => ⟨hK'e _ h, hK'f _ h⟩, fun h => ?_⟩
    rw [← hsplit k k.2]
    exact mul_mem h.1 h.2
  rw [Subgroup.relIndex, hcomap, Subgroup.index_comap_of_surjective _ hψ, Subgroup.index_prod]
  rfl

end Localize

section Indicator

open Classical in
/-- The indicator of a set `S` of primes: the adele that is `1` at the primes of `S` and `0`
elsewhere. -/
def indicator (S : Set (HeightOneSpectrum ℤ)) : Af :=
  ⟨fun v => if v ∈ S then 1 else 0, Filter.Eventually.of_forall fun v => by
    dsimp only
    split_ifs
    · exact one_mem _
    · exact zero_mem _⟩

open Classical in
theorem indicator_apply (S : Set (HeightOneSpectrum ℤ)) (v : HeightOneSpectrum ℤ) :
    indicator S v = if v ∈ S then 1 else 0 := rfl

theorem indicator_mul (S T : Set (HeightOneSpectrum ℤ)) :
    indicator S * indicator T = indicator (S ∩ T) := by
  refine FiniteAdeleRing.ext ℚ fun v => ?_
  change indicator S v * indicator T v = _
  simp only [indicator_apply, Set.mem_inter_iff]
  split_ifs <;> simp_all

theorem isIdempotentElem_indicator (S : Set (HeightOneSpectrum ℤ)) :
    IsIdempotentElem (indicator S) := by
  change indicator S * indicator S = indicator S
  rw [indicator_mul, Set.inter_self]

theorem indicator_empty : indicator ∅ = 0 :=
  FiniteAdeleRing.ext ℚ fun v => by
    simp only [indicator_apply, Set.mem_empty_iff_false, ↓reduceIte]
    rfl

theorem indicator_union {S T : Set (HeightOneSpectrum ℤ)} (h : Disjoint S T) :
    indicator (S ∪ T) = indicator S + indicator T := by
  refine FiniteAdeleRing.ext ℚ fun v => ?_
  change _ = indicator S v + indicator T v
  simp only [indicator_apply, Set.mem_union]
  by_cases hS : v ∈ S
  · have hT : v ∉ T := Set.disjoint_left.1 h hS
    simp [hS, hT]
  · by_cases hT : v ∈ T <;> simp [hS, hT]

theorem indicator_mul_eq_zero {S T : Set (HeightOneSpectrum ℤ)} (h : Disjoint S T) :
    indicator S * indicator T = 0 := by
  rw [indicator_mul, Set.disjoint_iff_inter_eq_empty.1 h, indicator_empty]

theorem indicator_mem_integralAdeles (S : Set (HeightOneSpectrum ℤ)) :
    indicator S ∈ integralAdeles := fun v => by
  rw [indicator_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem one_sub_indicator_mem (S : Set (HeightOneSpectrum ℤ)) : 1 - indicator S ∈ dyadicAdeles :=
  sub_mem (one_mem _) (integralAdeles_le_dyadicAdeles (indicator_mem_integralAdeles S))

/-- Away from a set of primes containing the primes where `a` is not integral, `a` is integral. -/
theorem one_sub_indicator_mul_mem {a : Af} {S : Set (HeightOneSpectrum ℤ)}
    (hS : {v | 1 < Valued.v (a v)} ⊆ S) : (1 - indicator S) * a ∈ integralAdeles := fun v => by
  change (1 - indicator S v) * a v ∈ _
  rw [indicator_apply]
  split_ifs with hv
  · rw [sub_self, zero_mul]
    exact zero_mem _
  · rw [sub_zero, one_mul, mem_adicCompletionIntegers]
    exact not_lt.1 fun h => hv (hS h)

theorem one_sub_indicator_mul_of_subset {S T : Set (HeightOneSpectrum ℤ)} (h : S ⊆ T) :
    (1 - indicator T) * (1 - indicator S) = 1 - indicator T := by
  refine FiniteAdeleRing.ext ℚ fun v => ?_
  change (1 - indicator T v) * (1 - indicator S v) = 1 - indicator T v
  simp only [indicator_apply]
  by_cases hT : v ∈ T
  · simp [hT]
  · have hS : v ∉ S := fun hS => hT (h hS)
    simp [hS, hT]

end Indicator

section LocalIndex

variable {M : Type*} [AddCommGroup M] [Module Af M] {K K' : Subgroup (M ≃ₗ[Af] M)}

/-- The local part `K_p` of `K` at the prime `p`. -/
def localPart (p : HeightOneSpectrum ℤ) (K : Subgroup (M ≃ₗ[Af] M)) : Subgroup (M ≃ₗ[Af] M) :=
  part (indicator {p}) (isIdempotentElem_indicator _) K

/-- The index for the part at a finite set of primes is the product of the local indices. -/
theorem relIndex_part_eq_prod (S : Finset (HeightOneSpectrum ℤ))
    (hK : ∀ T, ∀ k ∈ K, localize (indicator T) (isIdempotentElem_indicator T) k ∈ K)
    (hK' : ∀ T, ∀ k ∈ K', localize (indicator T) (isIdempotentElem_indicator T) k ∈ K') :
    K'.relIndex (part (indicator S) (isIdempotentElem_indicator _) K) =
      ∏ p ∈ S, K'.relIndex (localPart p K) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Subgroup.relIndex_eq_one]
    intro k hk
    have h : localize _ _ k = 1 := hk.2
    rw [localize_congr (by rw [Finset.coe_empty, indicator_empty, sub_zero])
      _ IsIdempotentElem.one, localize_one] at h
    rw [h]
    exact one_mem _
  | insert p S hp ih =>
    have hdisj : Disjoint ({p} : Set (HeightOneSpectrum ℤ)) (S : Set (HeightOneSpectrum ℤ)) :=
      Set.disjoint_singleton_left.2 hp
    rw [Finset.prod_insert hp, ← ih, localPart,
      part_congr (by rw [Finset.coe_insert, Set.insert_eq, indicator_union hdisj]) _
        (isIdempotentElem_add (isIdempotentElem_indicator _) (isIdempotentElem_indicator _)
          (indicator_mul_eq_zero hdisj)),
      relIndex_part_add _ _ (indicator_mul_eq_zero hdisj) (hK _) (hK _) (hK' _) (hK' _)]

/-- **The index as a product of local indices.** For levels `K`, `K'` closed under the restrictions
to sets of primes and agreeing away from a finite set `S` of primes, `[K : K ∩ K']` is the product
of the local indices `[K_p : K_p ∩ K'_p]` over `p ∈ S`. -/
theorem relIndex_eq_prod_local (S : Finset (HeightOneSpectrum ℤ))
    (hK : ∀ T, ∀ k ∈ K, localize (indicator T) (isIdempotentElem_indicator T) k ∈ K)
    (hK' : ∀ T, ∀ k ∈ K', localize (indicator T) (isIdempotentElem_indicator T) k ∈ K')
    (hagree : ∀ k ∈ K, localize (indicator S) (isIdempotentElem_indicator _) k = 1 → k ∈ K') :
    K'.relIndex K = ∏ p ∈ S, K'.relIndex (localPart p K) := by
  rw [relIndex_eq_relIndex_part _ (hK _) hagree, relIndex_part_eq_prod S hK hK']

/-- **The local index is `1` away from `S`.** -/
theorem relIndex_localPart_eq_one {S : Finset (HeightOneSpectrum ℤ)}
    (hagree : ∀ k ∈ K, localize (indicator S) (isIdempotentElem_indicator _) k = 1 → k ∈ K')
    {p : HeightOneSpectrum ℤ} (hp : p ∉ S) : K'.relIndex (localPart p K) = 1 := by
  rw [Subgroup.relIndex_eq_one]
  intro k hk
  refine hagree k hk.1 (localize_eq_one_of_mem_part _ (indicator_mul_eq_zero ?_) hk)
  exact Set.disjoint_singleton_right.2 hp

end LocalIndex

section Lattice

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {ι : Type*}
  {β : LinearMap.BilinForm Af (Af ⊗[ℚ] E)} {Λ Λ' : ι → Submodule dyadicAdeles (Af ⊗[ℚ] E)}

/-- The stabilizer of a family of `Ô'`-modules is closed under restriction to the part at an
idempotent of `Ô'`. -/
theorem localize_mem_stabSub {e : Af} (he : IsIdempotentElem e) (heO : e ∈ dyadicAdeles)
    {g : Af ⊗[ℚ] E ≃ₗ[Af] Af ⊗[ℚ] E} (hg : g ∈ stabSub β fun i => (Λ i : Set (Af ⊗[ℚ] E))) :
    localize e he g ∈ stabSub β fun i => (Λ i : Set (Af ⊗[ℚ] E)) := by
  have heO' : 1 - e ∈ dyadicAdeles := sub_mem (one_mem _) heO
  have key : ∀ g ∈ stabSub β (fun i => (Λ i : Set (Af ⊗[ℚ] E))), ∀ i x, x ∈ Λ i →
      localize e he g x ∈ Λ i := by
    intro g hg i x hx
    rw [localize_apply]
    exact add_mem (Submodule.smul_mem (Λ i) (⟨e, heO⟩ : dyadicAdeles) ((hg.2 i x).2 hx))
      (Submodule.smul_mem (Λ i) (⟨1 - e, heO'⟩ : dyadicAdeles) hx)
  refine ⟨fun x y => ?_, fun i x => ⟨fun h => ?_, key g hg i x⟩⟩
  · rw [localize_apply, localize_apply]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hg.1]
    linear_combination (2 * β x y - β (g x) y - β x (g y)) * he.eq
  · have := key g⁻¹ (inv_mem hg) i _ h
    rwa [map_inv, LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply] at this

/-- **Agreement away from `e`.** If `(1 - e)` carries `Λ'` into `Λ` and `Λ` into `Λ'`, then an
element of the stabilizer of `Λ` acting trivially on `e M` stabilizes `Λ'`. -/
theorem mem_stabSub_of_agree {e : Af} (he : IsIdempotentElem e) (heO : e ∈ dyadicAdeles)
    (h : ∀ i x, x ∈ Λ' i → (1 - e) • x ∈ Λ i) (h' : ∀ i x, x ∈ Λ i → (1 - e) • x ∈ Λ' i)
    {k : Af ⊗[ℚ] E ≃ₗ[Af] Af ⊗[ℚ] E} (hk : k ∈ stabSub β fun i => (Λ i : Set (Af ⊗[ℚ] E)))
    (h1 : localize e he k = 1) : k ∈ stabSub β fun i => (Λ' i : Set (Af ⊗[ℚ] E)) := by
  have key : ∀ k ∈ stabSub β (fun i => (Λ i : Set (Af ⊗[ℚ] E))), localize e he k = 1 →
      ∀ i x, x ∈ Λ' i → k x ∈ Λ' i := by
    intro k hk h1 i x hx
    have hx1 : e • k x + (1 - e) • x = x := by
      have := DFunLike.congr_fun h1 x
      rwa [localize_apply] at this
    have hex : e • k x = e • x := by
      have := congrArg (e • ·) hx1
      simpa only [smul_add, smul_smul, he.eq, he.mul_one_sub_self, zero_smul, add_zero]
        using this
    have hsplit : k x = e • x + (1 - e) • k ((1 - e) • x) := by
      rw [map_smul, smul_smul, (he.one_sub).eq, ← hex, ← add_smul, add_sub_cancel, one_smul]
    rw [hsplit]
    exact add_mem (Submodule.smul_mem (Λ' i) (⟨e, heO⟩ : dyadicAdeles) hx)
      (h' i _ ((hk.2 i _).2 (h i x hx)))
  refine ⟨hk.1, fun i x => ⟨fun hx => ?_, key k hk h1 i x⟩⟩
  have h1' : localize e he k⁻¹ = 1 := by rw [map_inv, h1, inv_one]
  have := key k⁻¹ (inv_mem hk) h1' i _ hx
  rwa [LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply] at this

end Lattice

end AdelicGenus
