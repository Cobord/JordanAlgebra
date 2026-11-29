module

public import JordanDiagram.MathlibMissing.ClassSum
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic

/-!
# The mass under a change of level

For subgroups `K' ≤ K` of `G` with `[K : K']` finite and finitely many classes `Γ \ G / K`, the
mass changes by the index: `mass Γ K' = [K : K'] · mass Γ K` (`DoubleCoset.mass_of_le`).

The classes of `Γ \ G / K'` over the class of `g` in `Γ \ G / K` are the orbits of
`H = K ∩ g⁻¹ Γ g` on `K / K'`, the orbit of `k K'` giving the class of `g k`
(`DoubleCoset.fiberMap`). The stabilizer of `k K'` in `H` is `Γ ∩ (g k) K' (g k)⁻¹` after
conjugating by `g`, and `H` is `Γ ∩ g K g⁻¹`. Summing `1 / #stabilizer = #orbit / #H` over the orbits
gives `[K : K'] / #(Γ ∩ g K g⁻¹)`. An infinite stabilizer gives `0` on both sides.

For two levels `K`, `K''` meeting with finite index in both,
`[K'' : K ∩ K''] · mass Γ K'' = [K : K ∩ K''] · mass Γ K` (`DoubleCoset.relIndex_mul_mass`).

For `Γ₁ × Γ₂` and `K₁ × K₂` in `G₁ × G₂`, the mass is the product of the masses
(`DoubleCoset.mass_prod`).
-/

@[expose] public noncomputable section

namespace DoubleCoset

variable {G : Type*} [Group G] {Γ K K' : Subgroup G}

/-- The map `Γ \ G / K' → Γ \ G / K` for `K' ≤ K`. -/
def proj (Γ K K' : Subgroup G) (c : Quotient (Γ : Set G) K') : Quotient (Γ : Set G) K :=
  mk Γ K c.out

theorem proj_mk (hle : K' ≤ K) (g : G) : proj Γ K K' (mk Γ K' g) = mk Γ K g := by
  obtain ⟨γ, hγ, k, hk, h⟩ := eq.1 (out_eq' (mk Γ K' g)).symm
  unfold proj
  rw [h]
  exact eq.2 ⟨γ⁻¹, inv_mem hγ, k⁻¹, inv_mem (hle hk), by group⟩

/-- `K ∩ g⁻¹ Γ g`, as a subgroup of `K`. -/
def conjStab (Γ K : Subgroup G) (g : G) : Subgroup K :=
  (Γ.comap (MulAut.conj g).toMonoidHom).subgroupOf K

theorem mem_conjStab {g : G} {h : K} : h ∈ conjStab Γ K g ↔ g * h * g⁻¹ ∈ Γ := by
  simp [conjStab, Subgroup.mem_subgroupOf]

/-- `K ∩ g⁻¹ Γ g` is `Γ ∩ g K g⁻¹`, conjugated by `g`. -/
theorem card_conjStab (g : G) : Nat.card (conjStab Γ K g) = Nat.card (classAut Γ K g) := by
  refine Nat.card_congr
    { toFun := fun h => ⟨g * h.1.1 * g⁻¹, mem_conjStab.1 h.2, by simp [mul_assoc]⟩
      invFun := fun δ => ⟨⟨g⁻¹ * δ.1 * g, δ.2.2⟩, mem_conjStab.2 (by
        simpa [mul_assoc] using δ.2.1)⟩
      left_inv := fun h => by ext; simp [mul_assoc]
      right_inv := fun δ => by ext; simp [mul_assoc] }

variable (Γ K K') in
/-- The class of `g k` in `Γ \ G / K'`, for a coset `k K'` of `K' ∩ K` in `K`. -/
def fiberMap (g : G) (x : K ⧸ K'.subgroupOf K) : Quotient (Γ : Set G) K' :=
  mk Γ K' (g * (x.out : K))

theorem fiberMap_mk (g : G) (k : K) :
    fiberMap Γ K K' g (k : K ⧸ K'.subgroupOf K) = mk Γ K' (g * k) := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (K'.subgroupOf K) k
  unfold fiberMap
  rw [hh]
  exact (eq.2 ⟨1, one_mem _, ((h : K) : G), Subgroup.mem_subgroupOf.1 h.2, by
    simp [mul_assoc]⟩).symm

theorem fiberMap_smul (g : G) (h : conjStab Γ K g) (x : K ⧸ K'.subgroupOf K) :
    fiberMap Γ K K' g (h • x) = fiberMap Γ K K' g x := by
  induction x using QuotientGroup.induction_on with
  | H k =>
    rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, fiberMap_mk, fiberMap_mk]
    refine (eq.2 ⟨g * h.1 * g⁻¹, mem_conjStab.1 h.2, 1, one_mem _, ?_⟩).symm
    simp [mul_assoc]

theorem mem_orbit_of_fiberMap_eq (hle : K' ≤ K) (g : G) {x y : K ⧸ K'.subgroupOf K}
    (hxy : fiberMap Γ K K' g x = fiberMap Γ K K' g y) :
    y ∈ MulAction.orbit (conjStab Γ K g) x := by
  induction x using QuotientGroup.induction_on with
  | H k₁ =>
  induction y using QuotientGroup.induction_on with
  | H k₂ =>
    rw [fiberMap_mk, fiberMap_mk] at hxy
    obtain ⟨γ, hγ, k', hk', h⟩ := eq.1 hxy
    -- `k₂ = (g⁻¹ γ g) k₁ k'`
    have hK : g⁻¹ * γ * g ∈ K := by
      have e : g⁻¹ * γ * g = (k₂ : G) * k'⁻¹ * (k₁ : G)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
        calc g⁻¹ * γ * g * k₁ * k' = g⁻¹ * (γ * (g * k₁) * k') := by group
          _ = k₂ := by rw [← h]; group
      rw [e]
      exact mul_mem (mul_mem k₂.2 (inv_mem (hle hk'))) (inv_mem k₁.2)
    let h₀ : conjStab Γ K g := ⟨⟨g⁻¹ * γ * g, hK⟩, mem_conjStab.2 (by simpa [mul_assoc] using hγ)⟩
    refine ⟨h₀, ?_⟩
    change h₀ • (k₁ : K ⧸ K'.subgroupOf K) = k₂
    rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, QuotientGroup.eq,
      Subgroup.mem_subgroupOf]
    have e : ((((⟨g⁻¹ * γ * g, hK⟩ : K) • k₁)⁻¹ * k₂ : K) : G) = k' := by
      simp only [smul_eq_mul, Subgroup.coe_mul, Subgroup.coe_inv]
      have hk₂ : (k₂ : G) = g⁻¹ * (γ * (g * k₁) * k') := by rw [← h]; group
      rw [hk₂]
      group
    rw [e]
    exact hk'

theorem mem_stabilizer_iff {g : G} {k : K} {h : conjStab Γ K g} :
    h ∈ MulAction.stabilizer (conjStab Γ K g) (k : K ⧸ K'.subgroupOf K) ↔
      (k : G)⁻¹ * h * k ∈ K' := by
  rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, MulAction.Quotient.smul_mk,
    QuotientGroup.eq, Subgroup.mem_subgroupOf, ← inv_mem_iff]
  simp [mul_assoc]

/-- The stabilizer of `k K'` in `K ∩ g⁻¹ Γ g` is `Γ ∩ (g k) K' (g k)⁻¹`, conjugated by `g`. -/
theorem card_stabilizer (hle : K' ≤ K) (g : G) (k : K) :
    Nat.card (MulAction.stabilizer (conjStab Γ K g) (k : K ⧸ K'.subgroupOf K)) =
      Nat.card (classAut Γ K' (g * k)) := by
  have hK : ∀ δ : G, (g * k)⁻¹ * δ * (g * k) ∈ K' → g⁻¹ * δ * g ∈ K := fun δ hδ => by
    have e : g⁻¹ * δ * g = k * ((g * k)⁻¹ * δ * (g * k)) * (k : G)⁻¹ := by group
    rw [e]
    exact mul_mem (mul_mem k.2 (hle hδ)) (inv_mem k.2)
  refine Nat.card_congr
    { toFun := fun h => ⟨g * h.1.1 * g⁻¹, mem_conjStab.1 h.1.2, by
        have := mem_stabilizer_iff.1 h.2
        convert this using 1
        group⟩
      invFun := fun δ => ⟨⟨⟨g⁻¹ * δ.1 * g, hK δ.1 δ.2.2⟩, mem_conjStab.2 (by
        simpa [mul_assoc] using δ.2.1)⟩, mem_stabilizer_iff.2 (by
          convert δ.2.2 using 1
          simp only
          group)⟩
      left_inv := fun h => by ext; simp [mul_assoc]
      right_inv := fun δ => by ext; simp [mul_assoc] }

/-- Orbit–stabilizer with rational values, for a finite set: `1 / #stabilizer = #orbit / #group`.
Both sides vanish for an infinite group. -/
theorem inv_card_stabilizer {H X : Type*} [Group H] [MulAction H X] [Finite X] (x : X) :
    (Nat.card (MulAction.stabilizer H x) : ℚ)⁻¹ =
      Nat.card (MulAction.orbit H x) / Nat.card H := by
  have h1 := (MulAction.stabilizer H x).card_mul_index
  rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq] at h1
  have ho : Nat.card (MulAction.orbit H x) ≠ 0 :=
    Nat.card_ne_zero.2 ⟨⟨⟨x, MulAction.mem_orbit_self x⟩⟩, inferInstance⟩
  rw [← h1]
  push_cast
  rcases eq_or_ne (Nat.card (MulAction.stabilizer H x)) 0 with hs | hs
  · rw [hs, Nat.cast_zero, inv_zero, zero_mul, div_zero]
  · have hoq : (Nat.card (MulAction.orbit H x) : ℚ) ≠ 0 := by exact_mod_cast ho
    rw [mul_comm, ← div_div, div_self hoq, one_div]

theorem fiberMap_eq_of_mem_orbit (g : G) {x y : K ⧸ K'.subgroupOf K}
    (h : y ∈ MulAction.orbit (conjStab Γ K g) x) : fiberMap Γ K K' g y = fiberMap Γ K K' g x := by
  obtain ⟨h, rfl⟩ := h
  exact fiberMap_smul g h x

theorem proj_fiberMap (hle : K' ≤ K) (g : G) (x : K ⧸ K'.subgroupOf K) :
    proj Γ K K' (fiberMap Γ K K' g x) = mk Γ K g := by
  induction x using QuotientGroup.induction_on with
  | H k =>
    rw [fiberMap_mk, proj_mk hle]
    exact (eq.2 ⟨1, one_mem _, (k : G), k.2, by simp⟩).symm

/-- Every class of `Γ \ G / K'` over the class `c` is the class of `g k` for the representative
`g` of `c` and some `k ∈ K`. -/
theorem exists_fiberMap_eq (c' : Quotient (Γ : Set G) K') :
    ∃ k : K, fiberMap Γ K K' (proj Γ K K' c').out (k : K ⧸ K'.subgroupOf K) = c' := by
  have h : mk Γ K (proj Γ K K' c').out = mk Γ K c'.out := out_eq' _
  obtain ⟨γ, hγ, k, hk, hout⟩ := eq.1 h
  refine ⟨⟨k, hk⟩, ?_⟩
  rw [fiberMap_mk]
  refine Eq.trans ?_ (out_eq' c')
  exact eq.2 ⟨γ, hγ, 1, one_mem _, by rw [hout]; group⟩

/-- **The classes over one class.** Summing `1 / #(Γ ∩ g K' g⁻¹)` over the classes of `Γ \ G / K'`
above the class `c` of `Γ \ G / K` gives `[K : K'] / #(Γ ∩ g K g⁻¹)`. -/
theorem sum_fiber (hle : K' ≤ K) [(K'.subgroupOf K).FiniteIndex] (c : Quotient (Γ : Set G) K)
    [Fintype {c' // proj Γ K K' c' = c}] :
    ∑ c' : {c' // proj Γ K K' c' = c}, (Nat.card (classAut Γ K' c'.1.out) : ℚ)⁻¹ =
      (K'.relIndex K : ℚ) * (Nat.card (classAut Γ K c.out) : ℚ)⁻¹ := by
  classical
  set g := c.out
  let H := conjStab Γ K g
  let X := K ⧸ K'.subgroupOf K
  let Ω := MulAction.orbitRel.Quotient H X
  let : Fintype Ω := Fintype.ofFinite Ω
  have hproj : ∀ x : X, proj Γ K K' (fiberMap Γ K K' g x) = c := fun x => by
    rw [proj_fiberMap hle, out_eq']
  let e : Ω → {c' // proj Γ K K' c' = c} := fun ω => ⟨fiberMap Γ K K' g ω.out, hproj _⟩
  have he : Function.Bijective e := by
    refine ⟨fun ω₁ ω₂ h => ?_, fun c' => ?_⟩
    · have h' : fiberMap Γ K K' g ω₂.out = fiberMap Γ K K' g ω₁.out :=
        (congrArg Subtype.val h).symm
      exact Quotient.out_equiv_out.1
        (MulAction.orbitRel_apply.2 (mem_orbit_of_fiberMap_eq hle g h'))
    · obtain ⟨k, hk⟩ := exists_fiberMap_eq c'.1
      rw [c'.2] at hk
      refine ⟨Quotient.mk'' (k : X), Subtype.ext ?_⟩
      change fiberMap Γ K K' g _ = c'.1
      rw [← hk]
      exact fiberMap_eq_of_mem_orbit g (MulAction.orbitRel_apply.1 (Quotient.mk_out (k : X)))
  rw [← Fintype.sum_bijective e he (fun ω => (Nat.card (classAut Γ K' (e ω).1.out) : ℚ)⁻¹) _
    (fun _ => rfl)]
  have hterm : ∀ ω : Ω, (Nat.card (classAut Γ K' (e ω).1.out) : ℚ)⁻¹ =
      Nat.card (MulAction.orbit H ω.out) / Nat.card H := by
    intro ω
    have hω : ((ω.out.out : K) : X) = ω.out := QuotientGroup.out_eq' _
    rw [← inv_card_stabilizer, ← hω, card_stabilizer hle]
    congr 2
    exact card_classAut_of_mk_eq (out_eq' _)
  simp only [hterm]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, card_conjStab]
  congr 1
  have hX : Nat.card X = ∑ ω : Ω, Nat.card (MulAction.orbit H ω.out) := by
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits H X), Nat.card_sigma]
  rw [show K'.relIndex K = Nat.card X from rfl, hX]
  push_cast
  rfl

variable (Γ K K') in
/-- Finitely many classes for `K` give finitely many for `K'` when `K ∩ K'` has finite index
in `K`. -/
theorem finite_quotient_of_finiteIndex [(K'.subgroupOf K).FiniteIndex]
    [Finite (Quotient (Γ : Set G) K)] : Finite (Quotient (Γ : Set G) K') :=
  Finite.of_surjective (fun p : Quotient (Γ : Set G) K × (K ⧸ K'.subgroupOf K) =>
    fiberMap Γ K K' p.1.out p.2) fun c' => by
      obtain ⟨k, hk⟩ := exists_fiberMap_eq (K := K) c'
      exact ⟨(proj Γ K K' c', k), hk⟩

/-- Finitely many classes for `K'` give finitely many for a larger `K`. -/
theorem finite_quotient_of_ge (hle : K' ≤ K) [Finite (Quotient (Γ : Set G) K')] :
    Finite (Quotient (Γ : Set G) K) :=
  Finite.of_surjective (proj Γ K K') fun c => by
    refine ⟨mk Γ K' c.out, ?_⟩
    rw [proj_mk hle, out_eq']

/-- **The mass under a change of level**: for `K' ≤ K` of finite index and finitely many classes
`Γ \ G / K`, `mass Γ K' = [K : K'] · mass Γ K`. -/
theorem mass_of_le (hle : K' ≤ K) [(K'.subgroupOf K).FiniteIndex]
    [Finite (Quotient (Γ : Set G) K)] :
    mass Γ K' = (K'.relIndex K : ℚ) * mass Γ K := by
  classical
  have := finite_quotient_of_finiteIndex Γ K K'
  let := Fintype.ofFinite (Quotient (Γ : Set G) K)
  let := Fintype.ofFinite (Quotient (Γ : Set G) K')
  unfold mass classSum
  simp only [Pi.one_apply, mul_one]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Fintype.sum_fiberwise (proj Γ K K'), Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => sum_fiber hle c

/-- **Commensurable levels**: for levels `K`, `K''` whose intersection `M` has finite index in
both, and finitely many classes for `K`, `[K'' : M] · mass Γ K'' = [K : M] · mass Γ K`. -/
theorem relIndex_mul_mass {K'' : Subgroup G} [((K ⊓ K'').subgroupOf K).FiniteIndex]
    [((K ⊓ K'').subgroupOf K'').FiniteIndex] [Finite (Quotient (Γ : Set G) K)] :
    ((K ⊓ K'').relIndex K'' : ℚ) * mass Γ K'' = ((K ⊓ K'').relIndex K : ℚ) * mass Γ K := by
  have := finite_quotient_of_finiteIndex Γ K (K ⊓ K'')
  have := finite_quotient_of_ge (Γ := Γ) (inf_le_right : K ⊓ K'' ≤ K'')
  rw [← mass_of_le inf_le_left, ← mass_of_le inf_le_right]

section Prod

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂] {Γ₁ K₁ : Subgroup G₁} {Γ₂ K₂ : Subgroup G₂}

theorem classAut_prod (g : G₁ × G₂) :
    classAut (Γ₁.prod Γ₂) (K₁.prod K₂) g = (classAut Γ₁ K₁ g.1).prod (classAut Γ₂ K₂ g.2) := by
  ext δ
  simp only [mem_classAut, Subgroup.mem_prod, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv,
    Prod.snd_inv]
  tauto

theorem mk_prod_eq_iff {a b : G₁ × G₂} :
    mk (Γ₁.prod Γ₂) (K₁.prod K₂) a = mk (Γ₁.prod Γ₂) (K₁.prod K₂) b ↔
      mk Γ₁ K₁ a.1 = mk Γ₁ K₁ b.1 ∧ mk Γ₂ K₂ a.2 = mk Γ₂ K₂ b.2 := by
  simp only [eq, Subgroup.mem_prod, Prod.exists, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul]
  constructor
  · rintro ⟨γ₁, γ₂, ⟨h₁, h₂⟩, k₁, k₂, ⟨hk₁, hk₂⟩, e₁, e₂⟩
    exact ⟨⟨γ₁, h₁, k₁, hk₁, e₁⟩, γ₂, h₂, k₂, hk₂, e₂⟩
  · rintro ⟨⟨γ₁, h₁, k₁, hk₁, e₁⟩, γ₂, h₂, k₂, hk₂, e₂⟩
    exact ⟨γ₁, γ₂, ⟨h₁, h₂⟩, k₁, k₂, ⟨hk₁, hk₂⟩, e₁, e₂⟩

/-- **The mass of a product**: for `Γ = Γ₁ × Γ₂` and `K = K₁ × K₂` in `G₁ × G₂`, with finitely many
classes in each factor, the mass is the product of the masses. -/
theorem mass_prod [Finite (Quotient (Γ₁ : Set G₁) K₁)] [Finite (Quotient (Γ₂ : Set G₂) K₂)] :
    mass (Γ₁.prod Γ₂) (K₁.prod K₂) = mass Γ₁ K₁ * mass Γ₂ K₂ := by
  classical
  let Q₁ := Quotient (Γ₁ : Set G₁) K₁
  let Q₂ := Quotient (Γ₂ : Set G₂) K₂
  let Q := Quotient ((Γ₁.prod Γ₂ : Subgroup (G₁ × G₂)) : Set (G₁ × G₂)) (K₁.prod K₂)
  let e : Q₁ × Q₂ → Q := fun c => mk (Γ₁.prod Γ₂) (K₁.prod K₂) (c.1.out, c.2.out)
  have he : Function.Bijective e := by
    refine ⟨fun c d h => ?_, fun c => ?_⟩
    · obtain ⟨h₁, h₂⟩ := mk_prod_eq_iff.1 h
      rw [out_eq', out_eq'] at h₁ h₂
      exact Prod.ext h₁ h₂
    · refine ⟨(mk Γ₁ K₁ c.out.1, mk Γ₂ K₂ c.out.2), ?_⟩
      refine (mk_prod_eq_iff.2 ⟨?_, ?_⟩).trans (out_eq' c)
      · exact out_eq' _
      · exact out_eq' _
  have : Finite Q := Finite.of_surjective e he.2
  let := Fintype.ofFinite Q₁
  let := Fintype.ofFinite Q₂
  let := Fintype.ofFinite Q
  unfold mass classSum
  simp only [Pi.one_apply, mul_one]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Fintype.sum_bijective e he (fun c => (Nat.card (classAut (Γ₁.prod Γ₂) (K₁.prod K₂)
      (e c).out) : ℚ)⁻¹) _ (fun _ => rfl), Fintype.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
  rw [card_classAut_of_mk_eq (out_eq' _), classAut_prod,
    Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Nat.cast_mul, mul_inv]

end Prod

end DoubleCoset
