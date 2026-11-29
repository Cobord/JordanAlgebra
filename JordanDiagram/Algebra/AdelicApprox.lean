module

public import JordanDiagram.Algebra.AdelicGenus

/-!
# Strong approximation for the finite adeles of `ℚ`

Every finite adele of `ℚ` is a rational number plus an adele integral at every prime:
`𝔸_f = ℚ + Ẑ` (`exists_sub_mem_integralAdeles`). In particular `𝔸_f = ℚ + Ô'`, with `Ô'` the adeles
integral at every odd prime (`exists_sub_mem_dyadicAdeles`).

The proof is local-to-global. At one prime `p`, the rationals are dense in `ℚ_p` and `ℤ_p` is open,
so an element of `ℚ_p` is a rational `r = m / (p^e n')` up to `ℤ_p`, with `p ∤ n'`. Writing
`1 = p^e A + n' B`, the part `m B / p^e` of `r` agrees with `r` up to `ℤ_p` and is integral at every
other prime (`exists_local`). An adele is integral away from finitely many primes; the sum of these
local corrections over them is the rational number.

## Sources

* J. W. S. Cassels, *Rational Quadratic Forms*, Academic Press, 1978 (strong approximation for `ℚ`).
* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press, 1994,
  chapter 7.
-/

@[expose] public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace AdelicGenus

/-- The finite adeles integral at every prime, `Ẑ`. -/
def integralAdeles : Subring Af where
  carrier := {a | ∀ v : HeightOneSpectrum ℤ, a v ∈ v.adicCompletionIntegers ℚ}
  mul_mem' {a b} ha hb v := by
    change a v * b v ∈ _
    exact mul_mem (ha v) (hb v)
  one_mem' v := by
    change (1 : v.adicCompletion ℚ) ∈ _
    exact one_mem _
  add_mem' {a b} ha hb v := by
    change a v + b v ∈ _
    exact add_mem (ha v) (hb v)
  zero_mem' v := by
    change (0 : v.adicCompletion ℚ) ∈ _
    exact zero_mem _
  neg_mem' {a} ha v := by
    change -a v ∈ _
    exact neg_mem (ha v)

theorem integralAdeles_le_dyadicAdeles : integralAdeles ≤ dyadicAdeles :=
  fun _ ha v _ => ha v

/-- A rational number lies in `ℤ_v` exactly when its valuation at `v` is at most `1`. -/
theorem algebraMap_mem_integers_iff (v : HeightOneSpectrum ℤ) (q : ℚ) :
    algebraMap ℚ Af q v ∈ v.adicCompletionIntegers ℚ ↔ v.valuation ℚ q ≤ 1 := by
  rw [mem_adicCompletionIntegers, FiniteAdeleRing.algebraMap_apply,
    valuedAdicCompletion_eq_valuation']

theorem valuation_intCast_le_one (w : HeightOneSpectrum ℤ) (z : ℤ) :
    w.valuation ℚ (z : ℚ) ≤ 1 := by
  rw [valuation_intCast]
  exact intValuation_le_one w z

theorem valuation_intCast_eq_one (w : HeightOneSpectrum ℤ) {z : ℤ} (hz : z ∉ w.asIdeal) :
    w.valuation ℚ (z : ℚ) = 1 := by
  rw [valuation_intCast, intValuation_eq_one_iff]
  exact hz

/-- The generator of a height-one prime of `ℤ` lies in no other height-one prime. -/
theorem not_mem_of_ne {p : ℕ} (hp : p.Prime) {w : HeightOneSpectrum ℤ}
    (hw : w ≠ primeSpectrum p hp) : (p : ℤ) ∉ w.asIdeal := by
  intro h
  apply hw
  refine HeightOneSpectrum.ext ?_
  have hle : (primeSpectrum p hp).asIdeal ≤ w.asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).2 h
  exact ((primeSpectrum p hp).isMaximal.eq_of_le w.isPrime.ne_top hle).symm

/-- Every height-one prime of `ℤ` is the prime of a prime number. -/
theorem exists_eq_primeSpectrum (v : HeightOneSpectrum ℤ) :
    ∃ (p : ℕ) (hp : p.Prime), v = primeSpectrum p hp := by
  obtain ⟨g, hg⟩ := (Submodule.IsPrincipal.principal v.asIdeal)
  have hg' : v.asIdeal = Ideal.span {g} := hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact v.ne_bot (by simpa using hg')
  have hprime : Prime g := (Ideal.span_singleton_prime hg0).1 (hg' ▸ v.isPrime)
  refine ⟨g.natAbs, Int.prime_iff_natAbs_prime.1 hprime, HeightOneSpectrum.ext ?_⟩
  change v.asIdeal = Ideal.span {((g.natAbs : ℕ) : ℤ)}
  rw [hg', Ideal.span_singleton_eq_span_singleton]
  exact Int.associated_natAbs g

/-- **Local correction.** An element of `ℚ_v` agrees up to `ℤ_v` with a rational number integral at
every other prime. -/
theorem exists_local (v : HeightOneSpectrum ℤ) (x : v.adicCompletion ℚ) :
    ∃ q : ℚ, x - algebraMap ℚ Af q v ∈ v.adicCompletionIntegers ℚ ∧
      ∀ w, w ≠ v → w.valuation ℚ q ≤ 1 := by
  -- a rational `r` with `x - r ∈ ℤ_v`
  obtain ⟨r, hr⟩ : ∃ r : ℚ, x - algebraMap ℚ Af r v ∈ v.adicCompletionIntegers ℚ := by
    have hopen : IsOpen {y : v.adicCompletion ℚ | x - y ∈ v.adicCompletionIntegers ℚ} :=
      (Valued.isOpen_valuationSubring _).preimage (continuous_const.sub continuous_id)
    obtain ⟨r, hr⟩ := (denseRange_algebraMap ℚ v).exists_mem_open hopen ⟨x, by simp⟩
    exact ⟨r, by rw [FiniteAdeleRing.algebraMap_apply]; exact hr⟩
  obtain ⟨p, hp, rfl⟩ := exists_eq_primeSpectrum v
  set e := r.den.factorization p
  set n' := r.den / p ^ e
  have hden : (r.den : ℤ) = (p : ℤ) ^ e * n' := by
    have := Nat.ordProj_mul_ordCompl_eq_self r.den p
    exact_mod_cast this.symm
  have hcop : Nat.Coprime p n' := Nat.coprime_ordCompl hp r.den_nz
  have hbez : ((p ^ e : ℕ) : ℤ) * Int.gcdA (p ^ e : ℕ) n' + (n' : ℤ) * Int.gcdB (p ^ e : ℕ) n' = 1 := by
    have h := Int.gcd_eq_gcd_ab ((p ^ e : ℕ) : ℤ) (n' : ℤ)
    rw [Int.gcd_natCast_natCast, Nat.Coprime.pow_left e hcop] at h
    exact_mod_cast h.symm
  set A := Int.gcdA (p ^ e : ℕ) n'
  set B := Int.gcdB (p ^ e : ℕ) n'
  have hp0 : ((p : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hn0 : ((n' : ℤ) : ℚ) ≠ 0 := by
    have : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_nz
    rw [hden] at this
    exact_mod_cast right_ne_zero_of_mul this
  -- the split `r = m A / n' + m B / p^e`
  have hsplit : r = r.num * A / n' + r.num * B / (p : ℚ) ^ e := by
    have hr : r = r.num / ((p : ℚ) ^ e * n') := by
      have h : (r.den : ℚ) = (p : ℚ) ^ e * n' := by exact_mod_cast hden
      rw [← h]
      exact (Rat.num_div_den r).symm
    have hb : ((p : ℚ) ^ e * A + n' * B) = 1 := by exact_mod_cast hbez
    have hn0' : (n' : ℚ) ≠ 0 := by exact_mod_cast hn0
    have hp0' : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
    nth_rewrite 1 [hr]
    field_simp
    linear_combination (-(r.num : ℚ)) * hb
  have hpv : ∀ w : HeightOneSpectrum ℤ, w ≠ primeSpectrum p hp → w.valuation ℚ ((p : ℚ) ^ e) = 1 := by
    intro w hw
    rw [map_pow, ← Int.cast_natCast, valuation_intCast_eq_one w (not_mem_of_ne hp hw), one_pow]
  have hnv : (primeSpectrum p hp).valuation ℚ (n' : ℚ) = 1 := by
    rw [← Int.cast_natCast]
    refine valuation_intCast_eq_one _ fun h => ?_
    have h' : (p : ℤ) ∣ n' := Ideal.mem_span_singleton.1 h
    exact hp.ne_one (Nat.Coprime.eq_one_of_dvd hcop (by exact_mod_cast h'))
  refine ⟨r.num * B / (p : ℚ) ^ e, ?_, fun w hw => ?_⟩
  · have hdiff : x - algebraMap ℚ Af (r.num * B / (p : ℚ) ^ e) (primeSpectrum p hp) =
        (x - algebraMap ℚ Af r (primeSpectrum p hp)) +
          algebraMap ℚ Af (r.num * A / n') (primeSpectrum p hp) := by
      rw [eq_sub_of_add_eq hsplit.symm, map_sub]
      change _ = _ + (algebraMap ℚ Af r (primeSpectrum p hp) -
        algebraMap ℚ Af (r.num * B / (p : ℚ) ^ e) (primeSpectrum p hp))
      abel
    rw [hdiff]
    refine add_mem hr ((algebraMap_mem_integers_iff _ _).2 ?_)
    rw [map_div₀, hnv, div_one, ← Int.cast_mul]
    exact valuation_intCast_le_one _ _
  · rw [map_div₀, hpv w hw, div_one, ← Int.cast_mul]
    exact valuation_intCast_le_one _ _

/-- **Strong approximation for `ℚ`**: every finite adele is a rational number plus an adele
integral at every prime, `𝔸_f = ℚ + Ẑ`. -/
theorem exists_sub_mem_integralAdeles (a : Af) :
    ∃ q : ℚ, a - algebraMap ℚ Af q ∈ integralAdeles := by
  classical
  set S := (FiniteAdeleRing.finite_valued_one_lt a).toFinset
  choose c hc hc' using fun v => exists_local v (a v)
  -- the corrections at the other primes of `S` are integral at `w`
  have hrest : ∀ (w : HeightOneSpectrum ℤ) (T : Finset (HeightOneSpectrum ℤ)), w ∉ T →
      algebraMap ℚ Af (∑ v ∈ T, c v) w ∈ w.adicCompletionIntegers ℚ := by
    intro w T hw
    rw [algebraMap_mem_integers_iff]
    exact Valuation.map_sum_le _ fun v hv => hc' v w fun h => hw (h ▸ hv)
  refine ⟨∑ v ∈ S, c v, fun w => ?_⟩
  change a w - algebraMap ℚ Af (∑ v ∈ S, c v) w ∈ _
  by_cases hw : w ∈ S
  · rw [← Finset.add_sum_erase S c hw, map_add]
    change a w - (algebraMap ℚ Af (c w) w + algebraMap ℚ Af (∑ v ∈ S.erase w, c v) w) ∈ _
    rw [← sub_sub]
    exact sub_mem (hc w) (hrest w _ (Finset.notMem_erase w S))
  · have haw : a w ∈ w.adicCompletionIntegers ℚ := by
      rw [mem_adicCompletionIntegers]
      simpa [S] using hw
    exact sub_mem haw (hrest w S hw)

/-- **Bounded denominators**: a finite family of finite adeles becomes integral at every prime after
multiplying by a nonzero integer. -/
theorem exists_nat_mul_mem_integralAdeles {τ : Type*} (T : Finset τ) (a : τ → Af) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ t ∈ T, (N : Af) * a t ∈ integralAdeles := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert t T ht ih =>
    obtain ⟨N, hN, hT⟩ := ih
    obtain ⟨q, hq⟩ := exists_sub_mem_integralAdeles (a t)
    have hden : (q.den : Af) * a t ∈ integralAdeles := by
      have e : (q.den : Af) * a t =
          (q.num : Af) + (q.den : Af) * (a t - algebraMap ℚ Af q) := by
        rw [mul_sub, ← map_natCast (algebraMap ℚ Af), ← map_mul, Rat.den_mul_eq_num,
          map_intCast]
        ring
      rw [e]
      exact add_mem (intCast_mem _ _) (mul_mem (natCast_mem _ _) hq)
    refine ⟨N * q.den, mul_ne_zero hN q.den_nz, fun s hs => ?_⟩
    rcases Finset.mem_insert.1 hs with rfl | hs
    · rw [Nat.cast_mul, mul_assoc]
      exact mul_mem (natCast_mem _ _) hden
    · rw [Nat.cast_mul, mul_comm (N : Af), mul_assoc]
      exact mul_mem (natCast_mem _ _) (hT s hs)

/-- `𝔸_f = ℚ + Ô'`: every finite adele is a rational number plus an adele integral at every odd
prime. -/
theorem exists_sub_mem_dyadicAdeles (a : Af) :
    ∃ q : ℚ, a - algebraMap ℚ Af q ∈ dyadicAdeles := by
  obtain ⟨q, hq⟩ := exists_sub_mem_integralAdeles a
  exact ⟨q, integralAdeles_le_dyadicAdeles hq⟩

end AdelicGenus
