module

public import SelmerCompanions.Defs
public import SelmerCompanions.Hessian
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.Tactic.ReduceModChar

/-!
# Kodaira Types, Ellipticity, and Shared Table 1 Arithmetic Helpers

This file proves ellipticity of `E_{q,t}` and `H_{q,t}` for all `q ∈ Table1Q` with
`(q, t) ≠ (12, 0)`, computes the Kodaira reduction symbols of `E_{q,t}` and `H_{q,t}` at `2`
(`kodaira_check_two_strong` and `Impl.lem_kodaira_check`, Lemma 4.1) and at primes `p ≥ 5`
dividing `q` (`kodaira_check_odd_prime_dvd_q`), and exports shared rational/adic arithmetic
helpers used by `Isogeny` and `MainSelmer`.
-/

public section

noncomputable section

open TauCeti
open scoped NumberField WeierstrassCurve Classical

namespace SelmerCompanions

/-! ## Ellipticity of `E_{q,t}` and `H_{q,t}` -/

/-- Discriminant relation between `H_{q,t}` and `E_{q,t}` over `ℚ` (valid for all `q, t`). -/
theorem Δ_H_qt (q t : ℚ) :
    (H_qt q t).Δ = -27 / q ^ 6 * (q - 9) ^ 6 * (E_qt q t).Δ := by
  rw [Δ_E_qt]
  simp only [H_qt, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  field_simp
  ring

private lemma sub_mul_sq_ne_zero_of_emod {p q a b c : ℤ} (hq : q = p * b) (h : a % p ≠ 0) :
    a - q * c ^ 2 ≠ 0 := by
  intro h0
  apply h
  have ha : a = p * (b * c ^ 2) := by rw [hq] at h0; linarith
  rw [ha, Int.mul_emod_right]

/-- Nonvanishing of the integer discriminant factor `4(q - 9)³ - q(2q - 27 + 81qt)²` for
Table 1 parameters `(q, t) ≠ (12, 0)`. -/
theorem E_qt_factor_ne_zero (q t : ℤ) (hq : q ∈ Table1Q) (hne : (q, t) ≠ (12, 0)) :
    4 * (q - 9) ^ 3 - q * (2 * q - 27 + 81 * q * t) ^ 2 ≠ 0 := by
  simp only [Table1Q, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sub_mul_sq_ne_zero_of_emod (p := 5) (b := -3) rfl (by norm_num)
  · nlinarith [sq_nonneg (2 * 1 - 27 + 81 * 1 * t)]
  · nlinarith [sq_nonneg (2 * 5 - 27 + 81 * 5 * t)]
  · exact sub_mul_sq_ne_zero_of_emod (p := 13) (b := 1) rfl (by norm_num)
  · exact sub_mul_sq_ne_zero_of_emod (p := 17) (b := 1) rfl (by norm_num)
  · exact sub_mul_sq_ne_zero_of_emod (p := 7) (b := 3) rfl (by norm_num)
  · nlinarith [sq_nonneg (2 * 3 - 27 + 81 * 3 * t)]
  · nlinarith [sq_nonneg (2 * 7 - 27 + 81 * 7 * t)]
  · exact sub_mul_sq_ne_zero_of_emod (p := 11) (b := 1) rfl (by norm_num)
  · nlinarith [sq_nonneg (2 * 8 - 27 + 81 * 8 * t)]
  · exact sub_mul_sq_ne_zero_of_emod (p := 5) (b := 2) rfl (by norm_num)
  · have ht : t ≠ 0 := fun ht ↦ hne (by simp [ht])
    intro h
    have h1 : 108 * ((324 * t - 1) ^ 2 - 1) = 0 := by linear_combination -h
    have h2 : (324 * t - 1) ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp h2 with h' | h' <;> omega

/-- Rational nonvanishing of the discriminant factor `4(q - 9)³ - q(2q - 27 + 81qt)²`. -/
theorem E_qt_factor_ne_zero_rat {q t : ℤ} (hq : q ∈ Table1Q) (hne : (q, t) ≠ (12, 0)) :
    (4 * ((q : ℚ) - 9) ^ 3 - (q : ℚ) * (2 * q - 27 + 81 * q * t) ^ 2) ≠ 0 := by
  exact_mod_cast E_qt_factor_ne_zero q t hq hne

/-- Every `q ∈ Table1Q` is nonzero. -/
theorem q_ne_zero_of_table1Q {q : ℤ} (hq : q ∈ Table1Q) : q ≠ 0 := by
  intro h0
  subst h0
  revert hq
  decide

/-- Every `q ∈ Table1Q` satisfies `q ≠ 9`. -/
theorem q_ne_nine_of_table1Q {q : ℤ} (hq : q ∈ Table1Q) : q ≠ 9 := by
  intro h9
  subst h9
  revert hq
  decide

/-- Any `(q, t)` satisfying `Table1Condition` has `q ∈ Table1Q`. -/
theorem table1Q_of_table1Condition {q t : ℤ} (hq : Table1Condition q t) : q ∈ Table1Q := by
  rcases hq with ⟨h, _⟩ | ⟨h, _⟩ | h <;>
    · simp only [Table1Q, Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- `E_{q,t}` is an elliptic curve over `ℚ` for every `q ∈ Table1Q` and `(q, t) ≠ (12, 0)`. -/
theorem isElliptic_E_qt_of_table1Q (q t : ℤ) (hq : q ∈ Table1Q) (hne : (q, t) ≠ (12, 0)) :
    (E_qt q t).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, Δ_E_qt]
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast q_ne_zero_of_table1Q hq
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 9 hq0))
    (E_qt_factor_ne_zero_rat hq hne)

/-- `H_{q,t}` is an elliptic curve over `ℚ` for every `q ∈ Table1Q` and `(q, t) ≠ (12, 0)`. -/
theorem isElliptic_H_qt_of_table1Q (q t : ℤ) (hq : q ∈ Table1Q) (hne : (q, t) ≠ (12, 0)) :
    (H_qt q t).IsElliptic := by
  have : (E_qt q t).IsElliptic := isElliptic_E_qt_of_table1Q q t hq hne
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast q_ne_zero_of_table1Q hq
  have hq9 : (q : ℚ) - 9 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast q_ne_nine_of_table1Q hq)
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, Δ_H_qt]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero 6 hq0))
    (pow_ne_zero 6 hq9)) (E_qt q t).isUnit_Δ.ne_zero

/-! ## Height-One Primes of `𝓞 ℚ` and Uniformisers -/

private lemma natCast_mem_asIdeal_rat_iff
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (n : ℕ) :
    (n : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal ↔
      Rat.HeightOneSpectrum.natGenerator v ∣ n := by
  rw [Rat.HeightOneSpectrum.natGenerator_dvd_iff,
    ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)),
    Ideal.apply_mem_of_equiv_iff]

private lemma asIdeal_eq_span_natGenerator_rat
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    v.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.natGenerator v : ℕ) : 𝓞 ℚ)} := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  ext x
  rw [← Ideal.apply_mem_of_equiv_iff (f := e) (I := v.asIdeal) (x := x),
    ← Rat.HeightOneSpectrum.span_natGenerator v, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨e.symm k, ?_⟩
    apply e.injective
    simpa [e, map_mul, map_natCast] using hk
  · rintro ⟨y, rfl⟩
    exact ⟨e y, by simp [e, map_natCast]⟩

/-- Every height-one prime ideal of `𝓞 ℚ` contains a rational prime `p`. -/
theorem exists_prime_mem_asIdeal_rat
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    ∃ p : ℕ, p.Prime ∧ (p : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal := by
  refine ⟨Rat.HeightOneSpectrum.natGenerator v, Rat.HeightOneSpectrum.prime_natGenerator v, ?_⟩
  exact (natCast_mem_asIdeal_rat_iff v _).mpr dvd_rfl

/-- A rational prime `p` belonging to a height-one prime ideal `v` of `𝓞 ℚ` is irreducible
(a uniformiser) in `v.adicCompletionIntegers ℚ`. -/
theorem irreducible_prime_adicCompletionIntegers_rat
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (p : ℕ) (hp : p.Prime) (hv : (p : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal) :
    Irreducible (p : v.adicCompletionIntegers ℚ) := by
  have hgen : Rat.HeightOneSpectrum.natGenerator v = p := by
    rw [natCast_mem_asIdeal_rat_iff] at hv
    exact (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator v) hp).mp hv
  have hspan : v.asIdeal = Ideal.span {(p : NumberField.RingOfIntegers ℚ)} := by
    rw [asIdeal_eq_span_natGenerator_rat, hgen]
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
    ← v.map_asIdeal_adicCompletionIntegers (K := ℚ), hspan, Ideal.map_span,
    Set.image_singleton, map_natCast]

/-! ## Odd-Stage Tate Normal Forms and `Iₙ*` -/

/-- If a curve `W` over `K` is isomorphic to an equation `W'` over `R` in the stage-1 normal form
`IsTateOddStage ϖ 0 W'`, then `W.reductionSymbol R = .IStar (n + 1)` for some `n : ℕ`. -/
theorem reductionSymbol_eq_IStar_add_one_of_isTateOddStage_zero
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [PerfectField (IsLocalRing.ResidueField R)]
    {ϖ : R} (hϖ : Irreducible ϖ)
    {W : WeierstrassCurve K} [W.IsElliptic]
    {W' : WeierstrassCurve R} (D : WeierstrassCurve.VariableChange K)
    (hD : D • W = W'.baseChange K)
    (hodd : WeierstrassCurve.IsTateOddStage ϖ 0 W') :
    ∃ n : ℕ, W.reductionSymbol R = .IStar (n + 1) := by
  have hW'E : (W'.baseChange K).IsElliptic := hD ▸ inferInstance
  have hΔ : W'.Δ ≠ 0 := by
    intro h0
    have hΔK : (W'.baseChange K).Δ = 0 := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, h0, map_zero]
    have _ := hW'E
    exact (W'.baseChange K).isUnit_Δ.ne_zero hΔK
  obtain ⟨h₁, h₂, h₂', h₃, h₄, h₆⟩ := WeierstrassCurve.isTateOddStage_iff.1 hodd
  obtain ⟨r, t, k, g₁, g₂, g₂', h_odd | h_even⟩ :=
    WeierstrassCurve.exists_variableChange_not_pow_dvd_b₆_or_discrim hϖ W' hΔ h₁ h₂ h₂'
      h₃ h₄ h₆
  · set C : WeierstrassCurve.VariableChange R := ⟨1, r, 0, t⟩
    have hCD : (C.baseChange K * D) • W = (C • W').baseChange K := by
      rw [mul_smul, hD, WeierstrassCurve.baseChange_smul_baseChange]
    have hterm : (C • W').IsTateTerminal ϖ (.IStar (2 * k + 1)) := by
      rw [WeierstrassCurve.isTateTerminal_IStar_add_one]
      exact .inl ⟨k, rfl, WeierstrassCurve.isTateOddStage_iff.2
        ⟨g₁, g₂, g₂', h_odd.1, h_odd.2.1, h_odd.2.2.1⟩, h_odd.2.2.2.1⟩
    exact ⟨2 * k, WeierstrassCurve.reductionSymbol_eq_of_isTateTerminal (C.baseChange K * D)
      hCD hϖ hterm⟩
  · set C : WeierstrassCurve.VariableChange R := ⟨1, r, 0, t⟩
    have hCD : (C.baseChange K * D) • W = (C • W').baseChange K := by
      rw [mul_smul, hD, WeierstrassCurve.baseChange_smul_baseChange]
    have hterm : (C • W').IsTateTerminal ϖ (.IStar (2 * k + 2)) := by
      rw [WeierstrassCurve.isTateTerminal_IStar_add_one]
      exact .inr ⟨k, rfl, WeierstrassCurve.isTateEvenStage_iff.2
        ⟨g₁, g₂, g₂', h_even.1, h_even.2.1, h_even.2.2.1⟩, h_even.2.2.2.1⟩
    exact ⟨2 * k + 1, WeierstrassCurve.reductionSymbol_eq_of_isTateTerminal (C.baseChange K * D)
      hCD hϖ hterm⟩

/-! ## Integral Model Transfer and Adic Arithmetic Helpers -/

/-- For a prime `p` that is not a unit in `R`, divisibility of `(x : R)` by `(p : R)`
is equivalent to `(p : ℤ) ∣ x`. -/
theorem dvd_intCast_iff_of_prime {p : ℕ} (hp : p.Prime) {R : Type*} [CommRing R]
    (hu : ¬ IsUnit (p : R)) (x : ℤ) : (p : R) ∣ (x : R) ↔ (p : ℤ) ∣ x := by
  refine ⟨fun h ↦ not_not.1 fun hpx ↦ hu ?_,
    fun h ↦ by simpa using map_dvd (Int.castRingHom R) h⟩
  have hcop : IsCoprime ((p : ℤ) : R) (x : R) :=
    ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hpx).intCast
  exact hcop.isUnit_of_dvd' (by simp) h

/-- Prime-power divisibility `(p : R)^n ∣ (x : R)` lifts to `(p : ℤ)^n ∣ x` when `(p : R)` is
regular and non-unit. -/
theorem pow_dvd_intCast_iff_of_prime {p : ℕ} (hp : p.Prime) {R : Type*} [CommRing R]
    (h₀ : IsRegular (p : R)) (hu : ¬ IsUnit (p : R)) (n : ℕ) (x : ℤ) :
    (p : R) ^ n ∣ (x : R) ↔ (p : ℤ) ^ n ∣ x := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using map_dvd (Int.castRingHom R) h⟩
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨y, rfl⟩ := ih x ((pow_dvd_pow _ n.le_succ).trans h)
    rw [pow_succ, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      (h₀.left.pow n).dvd_cancel_left, dvd_intCast_iff_of_prime hp hu] at h
    exact pow_succ (p : ℤ) n ▸ mul_dvd_mul_left _ h

/-- An integer `b` not divisible by `p` becomes a unit in `v.adicCompletionIntegers ℚ` when
`p ∈ v.asIdeal`. -/
theorem isUnit_intCast_of_not_dvd
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) {p : ℕ} (hp : p.Prime)
    (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) {b : ℤ} (hnb : ¬ (p : ℤ) ∣ b) :
    IsUnit (b : v.adicCompletionIntegers ℚ) := by
  set R := v.adicCompletionIntegers ℚ
  have hirr : Irreducible (p : R) := irreducible_prime_adicCompletionIntegers_rat v p hp hv
  have hcop : IsCoprime ((p : ℤ) : R) (b : R) := by
    simpa using ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hnb).intCast
  rcases hcop with ⟨u, w, huw⟩
  by_contra hnu
  have hp_mem : (p : R) ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal _).mpr hirr.not_isUnit
  have hb_mem : (b : R) ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal _).mpr hnu
  have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [← huw]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ u hp_mem) (Ideal.mul_mem_left _ w hb_mem)
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- A rational number `a / b` is `v`-integral when `p ∤ b` for `p ∈ v.asIdeal`. -/
theorem isInteger_rat_div_of_not_dvd
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 ℚ) ∈ v.asIdeal)
    {a b : ℤ} (hb : (b : ℚ) ≠ 0) (hnb : ¬ (p : ℤ) ∣ b) :
    IsLocalization.IsInteger (v.adicCompletionIntegers ℚ)
      (algebraMap ℚ (v.adicCompletion ℚ) ((a : ℚ) / (b : ℚ))) := by
  set R := v.adicCompletionIntegers ℚ
  set K := v.adicCompletion ℚ
  obtain ⟨u, hu⟩ := isUnit_intCast_of_not_dvd v hp hv hnb
  refine ⟨(a : R) * (↑u⁻¹ : R), ?_⟩
  have hbu : algebraMap R K (b : R) = algebraMap R K (u : R) := by rw [hu]
  have hu_mul : algebraMap R K (u : R) * algebraMap R K (↑u⁻¹ : R) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hbK : algebraMap ℚ K (b : ℚ) ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hb
  have hcast : ∀ n : ℤ, algebraMap R K (n : R) = algebraMap ℚ K (n : ℚ) := fun n ↦ by simp
  rw [map_mul, hcast a, map_div₀, eq_div_iff hbK, mul_assoc, ← hcast b, hbu,
    mul_comm (algebraMap R K (↑u⁻¹ : R)), hu_mul, mul_one]

/-- A rational number `a / b` is not `v`-integral when `p ∤ a` and `p ∣ b` for
`p ∈ v.asIdeal`. -/
theorem not_isInteger_rat_div_of_dvd_not_dvd
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 ℚ) ∈ v.asIdeal)
    {a b : ℤ} (hb : (b : ℚ) ≠ 0) (hna : ¬ (p : ℤ) ∣ a) (hdb : (p : ℤ) ∣ b) :
    ¬ IsLocalization.IsInteger (v.adicCompletionIntegers ℚ)
      (algebraMap ℚ (v.adicCompletion ℚ) ((a : ℚ) / (b : ℚ))) := by
  set R := v.adicCompletionIntegers ℚ
  set K := v.adicCompletion ℚ
  rintro ⟨r, hr⟩
  have hirr : Irreducible (p : R) := irreducible_prime_adicCompletionIntegers_rat v p hp hv
  have hcast : ∀ n : ℤ, algebraMap R K (n : R) = algebraMap ℚ K (n : ℚ) := fun n ↦ by simp
  have hmul : algebraMap R K ((b : R) * r) = algebraMap R K (a : R) := by
    rw [map_mul, hr, hcast b, hcast a, ← map_mul]
    congr 1
    exact mul_div_cancel₀ (a : ℚ) hb
  have heq : (b : R) * r = (a : R) := FaithfulSMul.algebraMap_injective R K hmul
  have hdvd : (p : R) ∣ (a : R) := by
    have hpb : (p : R) ∣ (b : R) := by simpa using map_dvd (Int.castRingHom R) hdb
    rcases hpb with ⟨c, hc⟩
    exact ⟨c * r, by rw [← heq, hc, mul_assoc]⟩
  exact hna ((dvd_intCast_iff_of_prime hp hirr.not_isUnit a).mp hdvd)

/-- An elliptic curve over `ℚ` with `j = a / b` and `p ∤ b` has potential good reduction at
`v` containing `p`. -/
theorem hasPotentialGoodReduction_rat_div_of_not_dvd
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) {a b : ℤ} (hb : (b : ℚ) ≠ 0)
    (hnb : ¬ (p : ℤ) ∣ b) (hj : W.j = (a : ℚ) / (b : ℚ)) :
    (W⁄(v.adicCompletion ℚ)).HasPotentialGoodReduction (v.adicCompletionIntegers ℚ) := by
  rw [WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j]
  change IsLocalization.IsInteger (v.adicCompletionIntegers ℚ)
    ((W.map (algebraMap ℚ (v.adicCompletion ℚ))).j)
  rw [WeierstrassCurve.map_j, hj]
  exact isInteger_rat_div_of_not_dvd v hp hv hb hnb

/-- An elliptic curve over `ℚ` with `j = a / b`, `p ∤ a`, and `p ∣ b` does not have potential
good reduction at `v` containing `p`. -/
theorem not_hasPotentialGoodReduction_rat_div_of_dvd_not_dvd
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 ℚ) ∈ v.asIdeal)
    {a b : ℤ} (hb : (b : ℚ) ≠ 0) (hna : ¬ (p : ℤ) ∣ a) (hdb : (p : ℤ) ∣ b)
    (hj : W.j = (a : ℚ) / (b : ℚ)) :
    ¬ (W⁄(v.adicCompletion ℚ)).HasPotentialGoodReduction (v.adicCompletionIntegers ℚ) := by
  rw [WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j]
  change ¬ IsLocalization.IsInteger (v.adicCompletionIntegers ℚ)
    ((W.map (algebraMap ℚ (v.adicCompletion ℚ))).j)
  rw [WeierstrassCurve.map_j, hj]
  exact not_isInteger_rat_div_of_dvd_not_dvd v hp hv hb hna hdb

/-- Base-changing an integer Weierstrass curve to `ℚ` and then `ℚ_v` agrees with mapping to
`ℤ_v` and base-changing to `ℚ_v`. -/
theorem baseChange_baseChange_int_eq (W₀ : WeierstrassCurve ℤ)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    (W₀.baseChange ℚ).baseChange (v.adicCompletion ℚ) =
      (W₀.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).baseChange
        (v.adicCompletion ℚ) := by
  ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]

private lemma baseChange_adicCompletion_smul_of_int_model
    (W : WeierstrassCurve ℚ)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    {p : ℕ} (hp : p.Prime) (hv : (p : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal)
    (C : WeierstrassCurve.VariableChange ℚ) (W₀ : WeierstrassCurve ℤ)
    (hC : C • W = W₀.baseChange ℚ) :
    Irreducible (p : v.adicCompletionIntegers ℚ) ∧
      (∀ (n : ℕ) (x : ℤ),
        (p : v.adicCompletionIntegers ℚ) ^ n ∣ (x : v.adicCompletionIntegers ℚ) ↔
          (p : ℤ) ^ n ∣ x) ∧
      C.baseChange (v.adicCompletion ℚ) • (W⁄(v.adicCompletion ℚ)) =
        (W₀.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).baseChange
          (v.adicCompletion ℚ) := by
  have hϖ := irreducible_prime_adicCompletionIntegers_rat v p hp hv
  have hdvd := pow_dvd_intCast_iff_of_prime hp (.of_ne_zero hϖ.ne_zero) hϖ.not_isUnit
  have hD : C.baseChange (v.adicCompletion ℚ) • (W⁄(v.adicCompletion ℚ)) =
      (W₀.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).baseChange
        (v.adicCompletion ℚ) := by
    rw [WeierstrassCurve.baseChange_smul_baseChange, hC, baseChange_baseChange_int_eq]
  exact ⟨hϖ, hdvd, hD⟩

/-- An integral Weierstrass model of `W` in Tate terminal form at `(p : ℤ)` determines the
reduction symbol of `W` over `ℚ_v`. -/
theorem reductionSymbol_eq_of_int_model
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    {p : ℕ} (hp : p.Prime) (hv : (p : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal)
    (C : WeierstrassCurve.VariableChange ℚ) (W₀ : WeierstrassCurve ℤ)
    (hC : C • W = W₀.baseChange ℚ) {s : ReductionSymbol}
    (hterm : W₀.IsTateTerminal (p : ℤ) s) :
    (W⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ) = s := by
  obtain ⟨hϖ, hdvd, hD⟩ := baseChange_adicCompletion_smul_of_int_model W v hp hv C W₀ hC
  have htermR : (W₀.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).IsTateTerminal
      (p : v.adicCompletionIntegers ℚ) s := by
    rw [← map_natCast (Int.castRingHom (v.adicCompletionIntegers ℚ)) p,
      WeierstrassCurve.isTateTerminal_map_iff _ fun n x ↦ by simpa using hdvd n x]
    exact hterm
  exact WeierstrassCurve.reductionSymbol_eq_of_isTateTerminal
    (C.baseChange (v.adicCompletion ℚ)) hD hϖ htermR

/-- An elliptic curve `W / ℚ` equal to `W₀.baseChange ℚ` for an integral curve `W₀` with
`p ∤ W₀.Δ` has good reduction (`I₀`) at `p`. -/
theorem reductionSymbol_I_zero_of_int_not_dvd_Δ
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 ℚ) ∈ v.asIdeal)
    (W₀ : WeierstrassCurve ℤ) (hW : W = W₀.baseChange ℚ)
    (hndvd : ¬ (p : ℤ) ∣ W₀.Δ) :
    (W⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ) = .I 0 := by
  refine reductionSymbol_eq_of_int_model W v hp hv 1 W₀ (by rw [one_smul, hW]) ?_
  rw [WeierstrassCurve.isTateTerminal_I_zero]
  exact hndvd

private lemma isTateOddStage_map_iff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {ϖ : R} (hf : ∀ (n : ℕ) (x : R), f ϖ ^ n ∣ f x ↔ ϖ ^ n ∣ x) {k : ℕ}
    {W : WeierstrassCurve R} :
    WeierstrassCurve.IsTateOddStage (f ϖ) k (W.map f) ↔
      WeierstrassCurve.IsTateOddStage ϖ k W := by
  have hf₁ (x : R) : f ϖ ∣ f x ↔ ϖ ∣ x := by simpa using hf 1 x
  simp [WeierstrassCurve.isTateOddStage_iff, hf, hf₁]

private lemma reductionSymbol_eq_IStar_add_one_of_int_oddStage_zero
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    {p : ℕ} (hp : p.Prime) (hv : (p : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal)
    (C : WeierstrassCurve.VariableChange ℚ) (W₀ : WeierstrassCurve ℤ)
    (hC : C • W = W₀.baseChange ℚ)
    (hodd : WeierstrassCurve.IsTateOddStage (p : ℤ) 0 W₀) :
    ∃ n : ℕ, (W⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ) =
      .IStar (n + 1) := by
  obtain ⟨hϖ, hdvd, hD⟩ := baseChange_adicCompletion_smul_of_int_model W v hp hv C W₀ hC
  have hoddR : WeierstrassCurve.IsTateOddStage (p : v.adicCompletionIntegers ℚ) 0
      (W₀.map (Int.castRingHom (v.adicCompletionIntegers ℚ))) := by
    rw [← map_natCast (Int.castRingHom (v.adicCompletionIntegers ℚ)) p,
      isTateOddStage_map_iff _ fun n x ↦ by simpa using hdvd n x]
    exact hodd
  exact reductionSymbol_eq_IStar_add_one_of_isTateOddStage_zero hϖ
    (C.baseChange (v.adicCompletion ℚ)) hD hoddR

/-! ## Integral Table 1 Models, Prime Divisibility, and `j(E_{q,t})` at `3` -/

/-- Integral Weierstrass model `y² = x³ + q²x² + 3q³x + 3q⁶t` of `E_{q,t}`. -/
@[expose] def E_qt_int (q t : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, q ^ 2, 0, 3 * q ^ 3, 3 * q ^ 6 * t⟩

/-- Integral Weierstrass model `y² = x³ + q(27 - 2q - 81qt)x² + q(q - 9)³x` of `H_{q,t}`. -/
@[expose] def H_qt_int (q t : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, q * (27 - 2 * q - 81 * q * t), 0, q * (q - 9) ^ 3, 0⟩

/-- `E_{q,t}` is the base change of `E_qt_int q t` to `ℚ`. -/
theorem E_qt_eq_baseChange (q t : ℤ) : E_qt q t = (E_qt_int q t).baseChange ℚ := by
  ext <;> simp [E_qt, E_qt_int, WeierstrassCurve.baseChange, WeierstrassCurve.map]

/-- `H_{q,t}` is the base change of `H_qt_int q t` to `ℚ`. -/
theorem H_qt_eq_baseChange (q t : ℤ) : H_qt q t = (H_qt_int q t).baseChange ℚ := by
  ext <;> simp [H_qt, H_qt_int, WeierstrassCurve.baseChange, WeierstrassCurve.map]

/-- No prime `p ≥ 5` divides `2^a * 3^b`. -/
theorem not_dvd_two_pow_mul_three_pow {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (a b : ℕ) :
    ¬ (p : ℤ) ∣ (2 : ℤ) ^ a * (3 : ℤ) ^ b := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2 : ¬ (p : ℤ) ∣ 2 := fun h ↦ by
    have : p ≤ 2 := by exact_mod_cast Int.le_of_dvd (by norm_num) h
    omega
  have h3 : ¬ (p : ℤ) ∣ 3 := fun h ↦ by
    have : p ≤ 3 := by exact_mod_cast Int.le_of_dvd (by norm_num) h
    omega
  intro hd
  rcases hp_int.dvd_or_dvd hd with h2a | h3b
  · exact h2 (hp_int.dvd_of_dvd_pow h2a)
  · exact h3 (hp_int.dvd_of_dvd_pow h3b)

/-- For every `q ∈ Table1Q` and prime `p ≥ 5`, `p ∤ (q - 9)`. -/
theorem not_dvd_sub_nine_of_table1Q {q : ℤ} (hq : q ∈ Table1Q) {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) : ¬ (p : ℤ) ∣ (q - 9) := by
  have h24 : q - 9 ∣ 24 := by
    have hq_mem : q ∈ ({-15, 1, 5, 13, 17, 21, 3, 7, 11, 8, 10, 12} : Finset ℤ) := hq
    fin_cases hq_mem <;> decide
  intro hd
  exact not_dvd_two_pow_mul_three_pow hp hp5 3 1 (hd.trans h24)

/-- For every `q ∈ Table1Q` and prime `p ≥ 5`, `p ∤ 6912 * (q - 9)^3`. -/
theorem not_dvd_6912_mul_sub_nine_cube {q : ℤ} (hq : q ∈ Table1Q) {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) : ¬ (p : ℤ) ∣ (6912 * (q - 9) ^ 3) := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro hd
  rcases hp_int.dvd_or_dvd hd with h6912 | hcube
  · exact not_dvd_two_pow_mul_three_pow hp hp5 8 3 (by simpa using h6912)
  · exact not_dvd_sub_nine_of_table1Q hq hp hp5 (hp_int.dvd_of_dvd_pow hcube)

/-- Rational `3`-adic form `j(E_{q,t}) = a / (3b)` with `IsCoprime 3 a` for `q ∈ Table1Q`
and `(q, t) ≠ (12, 0)`. -/
theorem j_E_qt_three_form (q t : ℤ) (hq : q ∈ Table1Q) (hne : (q, t) ≠ (12, 0))
    [(E_qt q t).IsElliptic] :
    ∃ a b : ℤ, IsCoprime (3 : ℤ) a ∧ (3 * b : ℚ) ≠ 0 ∧
      (E_qt q t).j = (a : ℚ) / (3 * b : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast q_ne_zero_of_table1Q hq
  have hden0 := E_qt_factor_ne_zero_rat hq hne
  have hndvd_pow : ∀ {c : ℤ}, ¬ (3 : ℤ) ∣ c → IsCoprime (3 : ℤ) (256 * c ^ 3) :=
    fun hc ↦ by
    refine Int.prime_three.coprime_iff_not_dvd.mpr fun h ↦ ?_
    rcases Int.prime_three.dvd_or_dvd h with h256 | hc3
    · exact absurd h256 (by decide)
    · exact hc (Int.prime_three.dvd_of_dvd_pow hc3)
  have hj := j_E_qt (q := (q : ℚ)) (t := (t : ℚ)) hq0
  by_cases h3q : (3 : ℤ) ∣ q
  · have hq_mem : q ∈ ({-15, 1, 5, 13, 17, 21, 3, 7, 11, 8, 10, 12} : Finset ℤ) := hq
    have hmod9 : (q - 12) % 9 = 0 := by fin_cases hq_mem <;> omega
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, q = 3 * (3 * k + 4) := ⟨(q - 12) / 9, by omega⟩
    let m : ℤ := 3 * k + 4
    let b : ℤ := k - 4 * m ^ 3 * t + 18 * m ^ 2 * t - 81 * m ^ 3 * t ^ 2
    have hcop := hndvd_pow (c := 3 * k + 1) fun ⟨r, hr⟩ ↦ by omega
    have hden_eq :
        4 * ((3 * (3 * k + 4) : ℚ) - 9) ^ 3 -
            (3 * (3 * k + 4) : ℚ) *
              (2 * (3 * (3 * k + 4)) - 27 + 81 * (3 * (3 * k + 4)) * t) ^ 2 =
          729 * (3 * (b : ℚ)) := by
      simp only [b, m]
      push_cast
      ring
    have hnum_eq : (6912 * ((3 * (3 * k + 4) : ℚ) - 9) ^ 3) =
        729 * ((256 * (3 * k + 1) ^ 3 : ℤ) : ℚ) := by
      push_cast
      ring
    have hb0 : (3 * b : ℚ) ≠ 0 := fun hb0 ↦ by
      apply hden0
      push_cast at hden_eq hb0 ⊢
      rw [hden_eq, hb0, mul_zero]
    refine ⟨256 * (3 * k + 1) ^ 3, b, hcop, hb0, ?_⟩
    rw [hj]
    push_cast at hden_eq hnum_eq hb0 ⊢
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (by norm_num)]
  · let b : ℤ := 3 * (q - 12) - 4 * q ^ 3 * t + 54 * q ^ 2 * t - 81 * q ^ 3 * t ^ 2
    have hcop := hndvd_pow (c := q - 9) fun ⟨r, hr⟩ ↦ h3q ⟨r + 3, by omega⟩
    have hden_eq :
        4 * ((q : ℚ) - 9) ^ 3 - q * (2 * q - 27 + 81 * q * t) ^ 2 = 27 * (3 * (b : ℚ)) := by
      simp only [b]
      push_cast
      ring
    have hnum_eq : (6912 * ((q : ℚ) - 9) ^ 3) = 27 * ((256 * (q - 9) ^ 3 : ℤ) : ℚ) := by
      push_cast
      ring
    have hb0 : (3 * b : ℚ) ≠ 0 := fun hb0 ↦ hden0 (by rw [hden_eq, hb0, mul_zero])
    refine ⟨256 * (q - 9) ^ 3, b, hcop, hb0, ?_⟩
    rw [hj, hnum_eq, hden_eq, mul_div_mul_left _ _ (by norm_num)]

/-! ## Odd Primes `p ≥ 5` Dividing `q` -/

private lemma table1Q_prime_check :
    ∀ q ∈ Table1Q, ∀ p ∈ Finset.Icc (5 : ℕ) 21, (p : ℤ) ∣ q →
      ¬ (p : ℤ) ^ 2 ∣ q ∧ ¬ (p : ℤ) ∣ q - 9 := by
  decide

private lemma table1Q_natAbs_le : ∀ q ∈ Table1Q, q.natAbs ≤ 21 := by
  decide

private lemma not_sq_dvd_q_and_not_dvd_sub_nine_of_table1Q {q : ℤ} (hq : q ∈ Table1Q)
    {p : ℕ} (hp5 : 5 ≤ p) (hdvd : (p : ℤ) ∣ q) :
    ¬ (p : ℤ) ^ 2 ∣ q ∧ ¬ (p : ℤ) ∣ q - 9 := by
  have hp_le : p ≤ 21 := by
    have hq_ne : q ≠ 0 := q_ne_zero_of_table1Q hq
    have h1 : p ∣ q.natAbs := Int.ofNat_dvd_left.mp hdvd
    have h2 : p ≤ q.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hq_ne) h1
    have hq_abs : q.natAbs ≤ 21 := table1Q_natAbs_le q hq
    omega
  exact table1Q_prime_check q hq p (Finset.mem_Icc.mpr ⟨hp5, hp_le⟩) hdvd

/-- For every `q ∈ Table1Q` with `(q, t) ≠ (12, 0)` and every prime `p ≥ 5` dividing `q`,
`E_{q,t}` has Kodaira type `III*` and `H_{q,t}` has Kodaira type `III` at `p`. -/
theorem kodaira_check_odd_prime_dvd_q (q t : ℤ) (hq : q ∈ Table1Q) (hne : (q, t) ≠ (12, 0))
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hdvd : (p : ℤ) ∣ q)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : (p : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal) :
    letI := isElliptic_E_qt_of_table1Q q t hq hne
    letI := isElliptic_H_qt_of_table1Q q t hq hne
    ((E_qt q t)⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ) =
      .IIIStar ∧
    ((H_qt q t)⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ) =
      .III := by
  have : (E_qt q t).IsElliptic := isElliptic_E_qt_of_table1Q q t hq hne
  have : (H_qt q t).IsElliptic := isElliptic_H_qt_of_table1Q q t hq hne
  obtain ⟨hnsq, hsub9⟩ := not_sq_dvd_q_and_not_dvd_sub_nine_of_table1Q hq hp5 hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hm_not : ¬ (p : ℤ) ∣ m := fun h ↦ hnsq (by
    obtain ⟨k, rfl⟩ := h
    exact ⟨k, by rw [hm]; ring⟩)
  have hnot3 : ¬ (p : ℤ) ∣ 3 := by simpa using not_dvd_two_pow_mul_three_pow hp hp5 0 1
  constructor
  · apply reductionSymbol_eq_of_int_model (E_qt q t) v hp hv 1
      (E_qt_int q t) (by rw [one_smul, E_qt_eq_baseChange])
    rw [WeierstrassCurve.isTateTerminal_IIIStar]
    refine ⟨by simp [E_qt_int], ?_, by simp [E_qt_int], ?_, ?_, ?_⟩
    · exact ⟨m ^ 2, by simp [E_qt_int, hm]; ring⟩
    · exact ⟨3 * m ^ 3, by simp [E_qt_int, hm]; ring⟩
    · exact ⟨3 * p * m ^ 6 * t, by simp [E_qt_int, hm]; ring⟩
    · simp only [E_qt_int]
      intro h4
      have h4' : (p : ℤ) ^ 4 ∣ (p : ℤ) ^ 3 * (3 * m ^ 3) := by
        convert h4 using 1
        rw [hm]
        ring
      rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero 3 (by exact_mod_cast hp.ne_zero))] at h4'
      rcases hp_int.dvd_or_dvd h4' with h3 | hm3
      · exact hnot3 h3
      · exact hm_not (hp_int.dvd_of_dvd_pow hm3)
  · apply reductionSymbol_eq_of_int_model (H_qt q t) v hp hv 1
      (H_qt_int q t) (by rw [one_smul, H_qt_eq_baseChange])
    rw [WeierstrassCurve.isTateTerminal_III]
    refine ⟨?_, by simp [H_qt_int], ?_, by simp [H_qt_int], ?_⟩
    · exact ⟨4 * m * (27 - 2 * q - 81 * q * t), by
        simp [H_qt_int, WeierstrassCurve.b₂, hm]; ring⟩
    · exact ⟨m * (q - 9) ^ 3, by simp [H_qt_int, hm]; ring⟩
    · simp only [H_qt_int, WeierstrassCurve.b₈]
      intro h3
      have h3' : (p : ℤ) ^ 3 ∣ -((p : ℤ) ^ 2 * (m ^ 2 * (q - 9) ^ 6)) := by
        convert h3 using 1
        rw [hm]
        ring
      rw [dvd_neg, pow_succ,
        mul_dvd_mul_iff_left (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero))] at h3'
      rcases hp_int.dvd_or_dvd h3' with hm2 | h9
      · exact hm_not (hp_int.dvd_of_dvd_pow hm2)
      · exact hsub9 (hp_int.dvd_of_dvd_pow h9)

/-! ## Kodaira Types at the Prime `2` (Lemma 4.1) -/

private lemma ofNat_dvd_iff_zmod (n : ℕ) (x : ℤ) :
    (OfNat.ofNat n : ℤ) ∣ x ↔ (x : ZMod n) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x n).symm

private lemma not_pow_seven_dvd_discr_of_dvd_four_not_dvd_sixteen {a₂ a₄ a₆ : ℤ}
    (h₂ : (4 : ℤ) ∣ a₂) (h₄ : (4 : ℤ) ∣ a₄) (h₆ : (8 : ℤ) ∣ a₆)
    (h₆' : ¬ (16 : ℤ) ∣ a₆) :
    ¬ (2 : ℤ) ^ 7 ∣ (Cubic.mk 1 a₂ a₄ a₆).discr := by
  obtain ⟨b₂, rfl⟩ := h₂
  obtain ⟨b₄, rfl⟩ := h₄
  obtain ⟨b₆, rfl⟩ := h₆
  have hb₆ : ¬ (2 : ℤ) ∣ b₆ := fun ⟨k, hk⟩ ↦ h₆' ⟨k, by rw [hk]; ring⟩
  have heq : (Cubic.mk 1 (4 * b₂) (4 * b₄) (8 * b₆)).discr =
      64 * (4 * b₂ ^ 2 * b₄ ^ 2 - 4 * b₄ ^ 3 - 32 * b₂ ^ 3 * b₆ - 27 * b₆ ^ 2 +
        36 * b₂ * b₄ * b₆) := by
    simp only [Cubic.discr]; ring
  rw [heq, show (2 : ℤ) ^ 7 = 64 * 2 by norm_num, mul_dvd_mul_iff_left (by norm_num)]
  intro hd
  have hsq : (2 : ℤ) ∣ b₆ ^ 2 := by
    have : b₆ ^ 2 = -(4 * b₂ ^ 2 * b₄ ^ 2 - 4 * b₄ ^ 3 - 32 * b₂ ^ 3 * b₆ -
        27 * b₆ ^ 2 + 36 * b₂ * b₄ * b₆) +
        2 * (2 * b₂ ^ 2 * b₄ ^ 2 - 2 * b₄ ^ 3 - 16 * b₂ ^ 3 * b₆ -
          13 * b₆ ^ 2 + 18 * b₂ * b₄ * b₆) := by
      ring
    rw [this]
    exact dvd_add (dvd_neg.mpr hd) (dvd_mul_right 2 _)
  exact hb₆ (Int.prime_two.dvd_of_dvd_pow hsq)

private lemma not_pow_seven_dvd_discr_of_not_dvd_four_dvd_sixteen {a₂ a₄ a₆ : ℤ}
    (h₂ : (2 : ℤ) ∣ a₂) (h₂' : ¬ (4 : ℤ) ∣ a₂)
    (h₄ : (4 : ℤ) ∣ a₄) (h₄' : ¬ (8 : ℤ) ∣ a₄)
    (h₆ : (16 : ℤ) ∣ a₆) :
    ¬ (2 : ℤ) ^ 7 ∣ (Cubic.mk 1 a₂ a₄ a₆).discr := by
  obtain ⟨b₂, rfl⟩ := h₂
  obtain ⟨b₄, rfl⟩ := h₄
  obtain ⟨b₆, rfl⟩ := h₆
  have hb₂ : ¬ (2 : ℤ) ∣ b₂ := fun ⟨k, hk⟩ ↦ h₂' ⟨k, by rw [hk]; ring⟩
  have hb₄ : ¬ (2 : ℤ) ∣ b₄ := fun ⟨k, hk⟩ ↦ h₄' ⟨k, by rw [hk]; ring⟩
  have heq : (Cubic.mk 1 (2 * b₂) (4 * b₄) (16 * b₆)).discr =
      64 * (b₂ ^ 2 * b₄ ^ 2 - 4 * b₄ ^ 3 - 8 * b₂ ^ 3 * b₆ - 108 * b₆ ^ 2 +
        36 * b₂ * b₄ * b₆) := by
    simp only [Cubic.discr]; ring
  rw [heq, show (2 : ℤ) ^ 7 = 64 * 2 by norm_num, mul_dvd_mul_iff_left (by norm_num)]
  intro hd
  have hprod : (2 : ℤ) ∣ b₂ ^ 2 * b₄ ^ 2 := by
    have : b₂ ^ 2 * b₄ ^ 2 = (b₂ ^ 2 * b₄ ^ 2 - 4 * b₄ ^ 3 - 8 * b₂ ^ 3 * b₆ -
        108 * b₆ ^ 2 + 36 * b₂ * b₄ * b₆) +
        2 * (2 * b₄ ^ 3 + 4 * b₂ ^ 3 * b₆ + 54 * b₆ ^ 2 - 18 * b₂ * b₄ * b₆) := by
      ring
    rw [this]
    exact dvd_add hd (dvd_mul_right 2 _)
  rcases Int.prime_two.dvd_or_dvd hprod with h | h
  · exact hb₂ (Int.prime_two.dvd_of_dvd_pow h)
  · exact hb₄ (Int.prime_two.dvd_of_dvd_pow h)

private lemma isTateTerminal_III_two_of_zmod (W : WeierstrassCurve ℤ)
    (hb₂ : (W.b₂ : ZMod 2) = 0) (ha₃ : (W.a₃ : ZMod 2) = 0)
    (ha₄ : (W.a₄ : ZMod 2) = 0) (ha₆ : (W.a₆ : ZMod 4) = 0)
    (hb₈ : (W.b₈ : ZMod 8) ≠ 0) :
    W.IsTateTerminal (2 : ℤ) .III := by
  rw [WeierstrassCurve.isTateTerminal_III,
    show (2 : ℤ) ^ 2 = 4 by norm_num, show (2 : ℤ) ^ 3 = 8 by norm_num,
    ofNat_dvd_iff_zmod 2, ofNat_dvd_iff_zmod 2, ofNat_dvd_iff_zmod 2,
    ofNat_dvd_iff_zmod 4, ofNat_dvd_iff_zmod 8]
  exact ⟨hb₂, ha₃, ha₄, ha₆, hb₈⟩

private lemma isTateTerminal_IIIStar_two_of_zmod (W : WeierstrassCurve ℤ)
    (ha₁ : (W.a₁ : ZMod 2) = 0) (ha₂ : (W.a₂ : ZMod 4) = 0)
    (ha₃ : (W.a₃ : ZMod 8) = 0) (ha₄ : (W.a₄ : ZMod 8) = 0)
    (ha₆ : (W.a₆ : ZMod 32) = 0) (ha₄' : (W.a₄ : ZMod 16) ≠ 0) :
    W.IsTateTerminal (2 : ℤ) .IIIStar := by
  rw [WeierstrassCurve.isTateTerminal_IIIStar,
    show (2 : ℤ) ^ 2 = 4 by norm_num, show (2 : ℤ) ^ 3 = 8 by norm_num,
    show (2 : ℤ) ^ 4 = 16 by norm_num, show (2 : ℤ) ^ 5 = 32 by norm_num,
    ofNat_dvd_iff_zmod 2, ofNat_dvd_iff_zmod 4, ofNat_dvd_iff_zmod 8, ofNat_dvd_iff_zmod 8,
    ofNat_dvd_iff_zmod 32, ofNat_dvd_iff_zmod 16]
  exact ⟨ha₁, ha₂, ha₃, ha₄, ha₆, ha₄'⟩

private lemma isTateOddStage_zero_two_of_zmod (W : WeierstrassCurve ℤ)
    (ha₁ : (W.a₁ : ZMod 2) = 0) (ha₂ : (W.a₂ : ZMod 2) = 0)
    (ha₂' : (W.a₂ : ZMod 4) ≠ 0) (ha₃ : (W.a₃ : ZMod 4) = 0)
    (ha₄ : (W.a₄ : ZMod 8) = 0) (ha₆ : (W.a₆ : ZMod 16) = 0) :
    WeierstrassCurve.IsTateOddStage (2 : ℤ) 0 W := by
  rw [WeierstrassCurve.isTateOddStage_iff,
    show (2 : ℤ) ^ 2 = 4 by norm_num,
    show (2 : ℤ) ^ (0 + 3) = 8 by norm_num, show (2 : ℤ) ^ (2 * 0 + 4) = 16 by norm_num,
    ofNat_dvd_iff_zmod 2, ofNat_dvd_iff_zmod 2, ofNat_dvd_iff_zmod 4,
    ofNat_dvd_iff_zmod 4, ofNat_dvd_iff_zmod 8, ofNat_dvd_iff_zmod 16]
  exact ⟨ha₁, ha₂, ha₂', ha₃, ha₄, ha₆⟩

private lemma isTateTerminal_IStar_zero_two_of_zmod_E (W : WeierstrassCurve ℤ)
    (ha₁ : (W.a₁ : ZMod 2) = 0) (ha₂ : (W.a₂ : ZMod 4) = 0)
    (ha₃ : (W.a₃ : ZMod 4) = 0) (ha₄ : (W.a₄ : ZMod 4) = 0)
    (ha₆ : (W.a₆ : ZMod 8) = 0) (ha₆' : (W.a₆ : ZMod 16) ≠ 0) :
    W.IsTateTerminal (2 : ℤ) (.IStar 0) := by
  have h24 : (4 : ℤ) ∣ W.a₂ := (ofNat_dvd_iff_zmod 4 _).mpr ha₂
  have h2 : (2 : ℤ) ∣ W.a₂ := dvd_trans (by norm_num) h24
  have h44 : (4 : ℤ) ∣ W.a₄ := (ofNat_dvd_iff_zmod 4 _).mpr ha₄
  have h68 : (8 : ℤ) ∣ W.a₆ := (ofNat_dvd_iff_zmod 8 _).mpr ha₆
  have h616 : ¬ (16 : ℤ) ∣ W.a₆ := fun h ↦ ha₆' ((ofNat_dvd_iff_zmod 16 _).mp h)
  rw [WeierstrassCurve.isTateTerminal_IStar_zero, show (2 : ℤ) ^ 2 = 4 by norm_num,
    show (2 : ℤ) ^ 3 = 8 by norm_num]
  exact ⟨(ofNat_dvd_iff_zmod 2 _).mpr ha₁, h2, (ofNat_dvd_iff_zmod 4 _).mpr ha₃, h44, h68,
    not_pow_seven_dvd_discr_of_dvd_four_not_dvd_sixteen h24 h44 h68 h616⟩

private lemma isTateTerminal_IStar_zero_two_of_zmod_H (W : WeierstrassCurve ℤ)
    (ha₁ : (W.a₁ : ZMod 2) = 0) (ha₂ : (W.a₂ : ZMod 2) = 0)
    (ha₂' : (W.a₂ : ZMod 4) ≠ 0) (ha₃ : (W.a₃ : ZMod 4) = 0)
    (ha₄ : (W.a₄ : ZMod 4) = 0) (ha₄' : (W.a₄ : ZMod 8) ≠ 0)
    (ha₆ : (W.a₆ : ZMod 16) = 0) :
    W.IsTateTerminal (2 : ℤ) (.IStar 0) := by
  have h22 : (2 : ℤ) ∣ W.a₂ := (ofNat_dvd_iff_zmod 2 _).mpr ha₂
  have h24 : ¬ (4 : ℤ) ∣ W.a₂ := fun h ↦ ha₂' ((ofNat_dvd_iff_zmod 4 _).mp h)
  have h44 : (4 : ℤ) ∣ W.a₄ := (ofNat_dvd_iff_zmod 4 _).mpr ha₄
  have h48 : ¬ (8 : ℤ) ∣ W.a₄ := fun h ↦ ha₄' ((ofNat_dvd_iff_zmod 8 _).mp h)
  have h616 : (16 : ℤ) ∣ W.a₆ := (ofNat_dvd_iff_zmod 16 _).mpr ha₆
  have h68 : (8 : ℤ) ∣ W.a₆ := dvd_trans (by norm_num) h616
  rw [WeierstrassCurve.isTateTerminal_IStar_zero, show (2 : ℤ) ^ 2 = 4 by norm_num,
    show (2 : ℤ) ^ 3 = 8 by norm_num]
  exact ⟨(ofNat_dvd_iff_zmod 2 _).mpr ha₁, h22, (ofNat_dvd_iff_zmod 4 _).mpr ha₃, h44, h68,
    not_pow_seven_dvd_discr_of_not_dvd_four_dvd_sixteen h22 h24 h44 h48 h616⟩

/-- Scaling/translating variable change with `u = 2`. -/
private def vc2 (r s t : ℚ) : WeierstrassCurve.VariableChange ℚ :=
  ⟨Units.mk0 2 (by norm_num), r, s, t⟩

/-- Scaling/translating variable change with `u = 4`. -/
private def vc4 (r s t : ℚ) : WeierstrassCurve.VariableChange ℚ :=
  ⟨Units.mk0 4 (by norm_num), r, s, t⟩

private lemma int_smul_E_qt (C : WeierstrassCurve.VariableChange ℤ) (q t : ℤ) :
    C.baseChange ℚ • E_qt q t = (C • E_qt_int q t).baseChange ℚ := by
  rw [E_qt_eq_baseChange, WeierstrassCurve.baseChange_smul_baseChange]

private lemma int_smul_H_qt (C : WeierstrassCurve.VariableChange ℤ) (q t : ℤ) :
    C.baseChange ℚ • H_qt q t = (C • H_qt_int q t).baseChange ℚ := by
  rw [H_qt_eq_baseChange, WeierstrassCurve.baseChange_smul_baseChange]

private lemma not_forbidden_of_good {s : ReductionSymbol}
    (h : s = .III ∨ s = .IIIStar ∨ ∃ n, s = .IStar n) :
    ¬ IsForbiddenKodaira s ∧ s ≠ .I 0 := by
  rcases h with rfl | rfl | ⟨n, rfl⟩ <;> simp [IsForbiddenKodaira]

private lemma not_forbidden_of_IStar_succ {s : ReductionSymbol}
    (h : ∃ n, s = .IStar (n + 1)) :
    ¬ IsForbiddenKodaira s ∧ s ≠ .I 0 :=
  let ⟨n, hn⟩ := h
  not_forbidden_of_good (.inr (.inr ⟨n + 1, hn⟩))

/-- Integral model of `vc2 0 0 0 • H_qt (16m + 1) (16k + 1)`. -/
private def modelH_16m_1k (m k : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, -14 - 324 * k - 556 * m - 10368 * m * k - 5312 * m ^ 2 - 82944 * m ^ 2 * k,
    0, -32 - 320 * m + 2688 * m ^ 2 - 5888 * m ^ 3 + 4096 * m ^ 4, 0⟩

/-- Integral model of `vc4 0 0 0 • H_qt (16m + 1) (16k + 9)`. -/
private def modelH_16m_9k (m k : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, -44 - 81 * k - 1435 * m - 2592 * m * k - 11696 * m ^ 2 - 20736 * m ^ 2 * k,
    0, -2 - 20 * m + 168 * m ^ 2 - 368 * m ^ 3 + 256 * m ^ 4, 0⟩

/-- Integral model of `vc2 0 2 0 • H_qt (8m + 5) (8k + 1)`. -/
private def modelH_8m_even (m k : ℤ) : WeierstrassCurve ℤ :=
  ⟨2, -486 - 4050 * k - 1606 * m - 12960 * m * k - 1328 * m ^ 2 - 10368 * m ^ 2 * k,
    0, -20 + 88 * m - 48 * m ^ 2 - 224 * m ^ 3 + 256 * m ^ 4, 0⟩

/-- Integral model of `vc2 8 2 16 • H_qt (8m + 5) (8k + 1)`. -/
private def modelH_8m_odd (m k : ℤ) : WeierstrassCurve ℤ :=
  ⟨2, -480 - 4050 * k - 1606 * m - 12960 * m * k - 1328 * m ^ 2 - 10368 * m ^ 2 * k,
    4, -1952 - 16200 * k - 6336 * m - 51840 * m * k - 5360 * m ^ 2 - 41472 * m ^ 2 * k -
      224 * m ^ 3 + 256 * m ^ 4,
    -1976 - 16200 * k - 6248 * m - 51840 * m * k - 5408 * m ^ 2 - 41472 * m ^ 2 * k -
      448 * m ^ 3 + 512 * m ^ 4⟩

/-- Integral model of `vc4 0 0 0 • E_qt 8 t`. -/
private def modelE_q8 (t : ℤ) : WeierstrassCurve ℤ := ⟨0, 4, 0, 6, 192 * t⟩

/-- Integral model of `vc2 8 0 0 • E_qt 12 t`. -/
private def modelE_q12 (t : ℤ) : WeierstrassCurve ℤ := ⟨0, 42, 0, 480, 800 + 139968 * t⟩

/-- Simultaneous `2`-adic reduction goal: both symbols are non-forbidden and non-`I₀`. -/
private abbrev GoodAtTwo (sE sH : ReductionSymbol) : Prop :=
  (¬ IsForbiddenKodaira sE ∧ sE ≠ .I 0) ∧ (¬ IsForbiddenKodaira sH ∧ sH ≠ .I 0)

local macro "mod_two_check" : tactic =>
  `(tactic| (push_cast <;> ring_nf <;> reduce_mod_char <;> ring_nf <;> decide))

private lemma kodaira_check_two_case1a (q t : ℤ)
    (hq : q ∈ ({-15, 1, 17} : Finset ℤ)) (ht8 : t % 8 = 1)
    [(E_qt q t).IsElliptic] [(H_qt q t).IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : (2 : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal) :
    GoodAtTwo
      (((E_qt q t)⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ))
      (((H_qt q t)⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, q = 16 * m + 1 := ⟨(q - 1) / 16, by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num⟩
  have ht16 : t % 16 = 1 ∨ t % 16 = 9 := by omega
  rcases ht16 with ht16 | ht16
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, t = 16 * k + 1 := ⟨t / 16, by omega⟩
    constructor
    · refine not_forbidden_of_good (.inr (.inr ⟨0, reductionSymbol_eq_of_int_model _ v
        Nat.prime_two hv _ _ (int_smul_E_qt ⟨1, 1, 0, 0⟩ (16 * m + 1) (16 * k + 1)) ?_⟩))
      apply isTateTerminal_IStar_zero_two_of_zmod_E <;>
        dsimp only [E_qt_int, WeierstrassCurve.variableChange_def] <;>
        mod_two_check
    · refine not_forbidden_of_IStar_succ (reductionSymbol_eq_IStar_add_one_of_int_oddStage_zero
        _ v Nat.prime_two hv (vc2 0 0 0) (modelH_16m_1k m k)
        (by ext <;> simp [vc2, modelH_16m_1k, H_qt, WeierstrassCurve.variableChange_def,
          WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> ring) ?_)
      apply isTateOddStage_zero_two_of_zmod <;>
        dsimp only [modelH_16m_1k] <;> mod_two_check
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, t = 16 * k + 9 := ⟨t / 16, by omega⟩
    constructor
    · refine not_forbidden_of_good (.inr (.inl ?_))
      rcases Int.emod_two_eq_zero_or_one (m + k) with hmk | hmk
      · obtain ⟨j, hj⟩ : ∃ j : ℤ, k = 2 * j - m := ⟨(m + k) / 2, by omega⟩
        subst hj
        refine reductionSymbol_eq_of_int_model _ v Nat.prime_two hv _ _
          (int_smul_E_qt ⟨1, 1, 0, 0⟩ (16 * m + 1) (16 * (2 * j - m) + 9)) ?_
        apply isTateTerminal_IIIStar_two_of_zmod <;>
          dsimp only [E_qt_int, WeierstrassCurve.variableChange_def] <;>
          mod_two_check
      · obtain ⟨j, hj⟩ : ∃ j : ℤ, k = 2 * j + 1 - m := ⟨(m + k - 1) / 2, by omega⟩
        subst hj
        refine reductionSymbol_eq_of_int_model _ v Nat.prime_two hv _ _
          (int_smul_E_qt ⟨1, 1, 0, 4⟩ (16 * m + 1) (16 * (2 * j + 1 - m) + 9)) ?_
        apply isTateTerminal_IIIStar_two_of_zmod <;>
          dsimp only [E_qt_int, WeierstrassCurve.variableChange_def] <;>
          mod_two_check
    · refine not_forbidden_of_good (.inl (reductionSymbol_eq_of_int_model _ v Nat.prime_two hv
        (vc4 0 0 0) (modelH_16m_9k m k)
        (by ext <;> simp [vc4, modelH_16m_9k, H_qt, WeierstrassCurve.variableChange_def,
          WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> ring) ?_))
      apply isTateTerminal_III_two_of_zmod <;>
        dsimp only [modelH_16m_9k, WeierstrassCurve.b₂, WeierstrassCurve.b₈] <;>
        mod_two_check

private lemma kodaira_check_two_case1b (q t : ℤ)
    (hq : q ∈ ({5, 13, 21} : Finset ℤ)) (ht8 : t % 8 = 1)
    [(E_qt q t).IsElliptic] [(H_qt q t).IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : (2 : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal) :
    GoodAtTwo
      (((E_qt q t)⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ))
      (((H_qt q t)⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, q = 8 * m + 5 := ⟨(q - 5) / 8, by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, t = 8 * k + 1 := ⟨t / 8, by omega⟩
  rcases Int.emod_two_eq_zero_or_one (m + k) with hmk | hmk
  · obtain ⟨j, hj⟩ : ∃ j : ℤ, k = 2 * j - m := ⟨(m + k) / 2, by omega⟩
    subst hj
    constructor
    · refine not_forbidden_of_good (.inr (.inr ⟨0, reductionSymbol_eq_of_int_model _ v
        Nat.prime_two hv _ _
        (int_smul_E_qt ⟨1, 1, 0, 2⟩ (8 * m + 5) (8 * (2 * j - m) + 1)) ?_⟩))
      apply isTateTerminal_IStar_zero_two_of_zmod_E <;>
        dsimp only [E_qt_int, WeierstrassCurve.variableChange_def] <;>
        mod_two_check
    · refine not_forbidden_of_good (.inr (.inr ⟨0, reductionSymbol_eq_of_int_model _ v
        Nat.prime_two hv (vc2 0 2 0) (modelH_8m_even m (2 * j - m))
        (by ext <;> simp [vc2, modelH_8m_even, H_qt, WeierstrassCurve.variableChange_def,
          WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> ring) ?_⟩))
      apply isTateTerminal_IStar_zero_two_of_zmod_H <;>
        dsimp only [modelH_8m_even] <;> mod_two_check
  · obtain ⟨j, hj⟩ : ∃ j : ℤ, k = 2 * j + 1 - m := ⟨(m + k - 1) / 2, by omega⟩
    subst hj
    constructor
    · refine not_forbidden_of_IStar_succ (reductionSymbol_eq_IStar_add_one_of_int_oddStage_zero
        _ v Nat.prime_two hv _ _
        (int_smul_E_qt ⟨1, -1, 0, 2⟩ (8 * m + 5) (8 * (2 * j + 1 - m) + 1)) ?_)
      apply isTateOddStage_zero_two_of_zmod <;>
        dsimp only [E_qt_int, WeierstrassCurve.variableChange_def] <;>
        mod_two_check
    · refine not_forbidden_of_IStar_succ (reductionSymbol_eq_IStar_add_one_of_int_oddStage_zero
        _ v Nat.prime_two hv (vc2 8 2 16) (modelH_8m_odd m (2 * j + 1 - m))
        (by ext <;> simp [vc2, modelH_8m_odd, H_qt, WeierstrassCurve.variableChange_def,
          WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> ring) ?_)
      apply isTateOddStage_zero_two_of_zmod <;>
        dsimp only [modelH_8m_odd] <;> mod_two_check

private lemma kodaira_check_two_case2 (q t : ℤ)
    (hq : q ∈ ({3, 7, 11} : Finset ℤ)) (ht4 : t % 4 = 3)
    [(E_qt q t).IsElliptic] [(H_qt q t).IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : (2 : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal) :
    GoodAtTwo
      (((E_qt q t)⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ))
      (((H_qt q t)⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, q = 4 * m + 3 := ⟨(q - 3) / 4, by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, t = 4 * k + 3 := ⟨t / 4, by omega⟩
  constructor
  · refine not_forbidden_of_good (.inl (reductionSymbol_eq_of_int_model _ v Nat.prime_two hv
      _ _ (int_smul_E_qt ⟨1, 4 * m + 3, 0, 0⟩ (4 * m + 3) (4 * k + 3)) ?_))
    apply isTateTerminal_III_two_of_zmod <;>
      dsimp only [E_qt_int, WeierstrassCurve.variableChange_def, WeierstrassCurve.b₂,
        WeierstrassCurve.b₈] <;>
      mod_two_check
  · refine not_forbidden_of_good (.inr (.inl (reductionSymbol_eq_of_int_model _ v
      Nat.prime_two hv 1 (H_qt_int (4 * m + 3) (4 * k + 3))
      (by rw [one_smul, H_qt_eq_baseChange]) ?_)))
    apply isTateTerminal_IIIStar_two_of_zmod <;>
      dsimp only [H_qt_int] <;> mod_two_check

private lemma kodaira_check_two_case3 (q t : ℤ)
    (hq : q ∈ ({8, 10, 12} : Finset ℤ))
    [(E_qt q t).IsElliptic] [(H_qt q t).IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : (2 : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal) :
    GoodAtTwo
      (((E_qt q t)⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ))
      (((H_qt q t)⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · constructor
    · refine not_forbidden_of_good (.inl (reductionSymbol_eq_of_int_model _ v Nat.prime_two hv
        (vc4 0 0 0) (modelE_q8 t)
        (by ext <;> simp [vc4, modelE_q8, E_qt, WeierstrassCurve.variableChange_def,
          WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> ring) ?_))
      apply isTateTerminal_III_two_of_zmod <;>
        dsimp only [modelE_q8, WeierstrassCurve.b₂, WeierstrassCurve.b₈] <;> mod_two_check
    · refine not_forbidden_of_good (.inr (.inl (reductionSymbol_eq_of_int_model _ v
        Nat.prime_two hv 1 (H_qt_int 8 t) (by rw [one_smul, H_qt_eq_baseChange]) ?_)))
      apply isTateTerminal_IIIStar_two_of_zmod <;>
        dsimp only [H_qt_int] <;> mod_two_check
  · constructor
    · refine not_forbidden_of_good (.inr (.inl (reductionSymbol_eq_of_int_model _ v
        Nat.prime_two hv 1 (E_qt_int 10 t) (by rw [one_smul, E_qt_eq_baseChange]) ?_)))
      apply isTateTerminal_IIIStar_two_of_zmod <;>
        dsimp only [E_qt_int] <;> mod_two_check
    · refine not_forbidden_of_good (.inl (reductionSymbol_eq_of_int_model _ v Nat.prime_two hv 1
        (H_qt_int 10 t) (by rw [one_smul, H_qt_eq_baseChange]) ?_))
      apply isTateTerminal_III_two_of_zmod <;>
        dsimp only [H_qt_int, WeierstrassCurve.b₂, WeierstrassCurve.b₈] <;> mod_two_check
  · constructor
    · refine not_forbidden_of_IStar_succ (reductionSymbol_eq_IStar_add_one_of_int_oddStage_zero
        _ v Nat.prime_two hv (vc2 8 0 0) (modelE_q12 t)
        (by ext <;> simp [vc2, modelE_q12, E_qt, WeierstrassCurve.variableChange_def,
          WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> ring) ?_)
      apply isTateOddStage_zero_two_of_zmod <;>
        dsimp only [modelE_q12] <;> mod_two_check
    · refine not_forbidden_of_IStar_succ (reductionSymbol_eq_IStar_add_one_of_int_oddStage_zero
        _ v Nat.prime_two hv _ _ (int_smul_H_qt ⟨1, 2, 0, 0⟩ 12 t) ?_)
      apply isTateOddStage_zero_two_of_zmod <;>
        dsimp only [H_qt_int, WeierstrassCurve.variableChange_def] <;> mod_two_check

/-- Strong form of Lemma 4.1: for every `(q, t) ≠ (12, 0)` satisfying `Table1Condition`, both
`E_{q,t}` and `H_{q,t}` have reduction symbol at `2` in `{III, III*, Iₙ* (n ≥ 0)}` (so in
particular neither is forbidden nor `I₀`). -/
theorem kodaira_check_two_strong (q t : ℤ) (hq : Table1Condition q t) (hne : (q, t) ≠ (12, 0))
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : (2 : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal) :
    ∃ (_ : (E_qt q t).IsElliptic) (_ : (H_qt q t).IsElliptic),
      let sE := ((E_qt q t)⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ)
      let sH := ((H_qt q t)⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ)
      (¬ IsForbiddenKodaira sE ∧ sE ≠ .I 0) ∧
        (¬ IsForbiddenKodaira sH ∧ sH ≠ .I 0) := by
  have hqT : q ∈ Table1Q := table1Q_of_table1Condition hq
  have hE : (E_qt q t).IsElliptic := isElliptic_E_qt_of_table1Q q t hqT hne
  have hH : (H_qt q t).IsElliptic := isElliptic_H_qt_of_table1Q q t hqT hne
  refine ⟨hE, hH, ?_⟩
  rcases hq with ⟨hq1, ht8⟩ | ⟨hq3, ht4⟩ | hq81012
  · have hq_split : q ∈ ({-15, 1, 17} : Finset ℤ) ∨ q ∈ ({5, 13, 21} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq1 ⊢
      rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rcases hq_split with hq16 | hq8
    · exact kodaira_check_two_case1a q t hq16 ht8 v hv
    · exact kodaira_check_two_case1b q t hq8 ht8 v hv
  · exact kodaira_check_two_case2 q t hq3 ht4 v hv
  · exact kodaira_check_two_case3 q t hq81012 v hv

namespace Impl

/-- **Lemma 4.1 (`lem_kodaira_check`).** For all Table 1 parameters `(q, t) ≠ (12, 0)`,
the curves `E_{q,t}` and `H_{q,t}` avoid Kodaira types II, II*, IV, IV* at the prime `2`. -/
theorem lem_kodaira_check (q t : ℤ) (hq : Table1Condition q t) (hne : (q, t) ≠ (12, 0))
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : (2 : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal) :
    ∃ (_ : (E_qt q t).IsElliptic) (_ : (H_qt q t).IsElliptic),
      ¬ IsForbiddenKodaira
        (((E_qt q t)⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ)) ∧
      ¬ IsForbiddenKodaira
        (((H_qt q t)⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ)) := by
  obtain ⟨hE, hH, ⟨hE1, _⟩, ⟨hH1, _⟩⟩ := kodaira_check_two_strong q t hq hne v hv
  exact ⟨hE, hH, hE1, hH1⟩

end Impl

end SelmerCompanions

end
