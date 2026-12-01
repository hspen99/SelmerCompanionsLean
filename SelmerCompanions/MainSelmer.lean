module

public import SelmerCompanions.Defs
public import SelmerCompanions.Hessian
public import SelmerCompanions.Kodaira
public import SelmerCompanions.Prop3Comps
public import SelmerCompanions.Isogeny

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.Multiplicity
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve

/-!
# Main 3-Selmer Companion Families (Theorem 4.2 and Theorem 1.2)

This file combines `SelmerCompanions.Hessian`, `SelmerCompanions.Kodaira`,
`SelmerCompanions.Prop3Comps`, and `SelmerCompanions.Isogeny` to prove:
* `Impl.thm_main` (Theorem 4.2): `E_{q,t}` and `H_{q,t}` are `3`-Selmer companions over every
  number field for all `(q, t) ≠ (12, 0)` satisfying `Table1Condition`.
* `Impl.thm_intro` (Theorem 1.2): adding `Impl.prop_isog` gives non-isogenous `3`-Selmer
  companions over every number field outside `ExceptionalPair12`.
-/

public section

noncomputable section

open TauCeti
-- `Classical` supplies decidability instances for local reduction and canonical subgroup checks.
open scoped NumberField WeierstrassCurve Classical

namespace SelmerCompanions

/-! ## Local Integrality, j-Invariant, and Valuation Helpers -/

section Helpers

private lemma j_hessian_of_rat_div (E : WeierstrassCurve ℚ) [E.IsElliptic]
    [(hessian E).IsElliptic] (hc4 : E.c₄ ≠ 0) {a b : ℤ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hj : E.j = (a : ℚ) / (b : ℚ)) :
    (hessian E).j = ((-(a - 6912 * b) ^ 3 : ℤ) : ℚ) / ((27 * b * a ^ 2 : ℤ) : ℚ) := by
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha0
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
  rw [j_hessian E hc4, hj]
  push_cast
  field_simp [haQ, hbQ]

private lemma not_hasPotentialGoodReduction_E_and_hessian_of_rat_div
    (E : WeierstrassCurve ℚ) [E.IsElliptic] [(hessian E).IsElliptic] (hc4 : E.c₄ ≠ 0)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 ℚ) ∈ v.asIdeal)
    {a b : ℤ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hna : ¬ (p : ℤ) ∣ a) (hdb : (p : ℤ) ∣ b)
    (hj : E.j = (a : ℚ) / (b : ℚ)) :
    ¬ (E⁄(v.adicCompletion ℚ)).HasPotentialGoodReduction (v.adicCompletionIntegers ℚ) ∧
    ¬ ((hessian E)⁄(v.adicCompletion ℚ)).HasPotentialGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
  refine ⟨not_hasPotentialGoodReduction_rat_div_of_dvd_not_dvd E v hp hv hbQ hna hdb hj, ?_⟩
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hden0 : ((27 * b * a ^ 2 : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num) hb0) (pow_ne_zero 2 ha0)
  have hnum_ndvd : ¬ (p : ℤ) ∣ (-(a - 6912 * b) ^ 3) := by
    intro h
    rw [dvd_neg] at h
    have h1 : (p : ℤ) ∣ a - 6912 * b := hp_int.dvd_of_dvd_pow h
    have ha_eq : a = (a - 6912 * b) + 6912 * b := by ring
    exact hna (ha_eq ▸ dvd_add h1 (dvd_mul_of_dvd_right hdb 6912))
  have hden_dvd : (p : ℤ) ∣ 27 * b * a ^ 2 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdb 27) (a ^ 2)
  exact not_hasPotentialGoodReduction_rat_div_of_dvd_not_dvd (hessian E) v hp hv
    hden0 hnum_ndvd hden_dvd (j_hessian_of_rat_div E hc4 ha0 hb0 hj)

private lemma hasPotentialGoodReduction_E_and_hessian_of_rat_div
    (E : WeierstrassCurve ℚ) [E.IsElliptic] [(hessian E).IsElliptic] (hc4 : E.c₄ ≠ 0)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    {p : ℕ} (hp : p.Prime) (hp3 : ¬ (p : ℤ) ∣ 3) (hv : (p : 𝓞 ℚ) ∈ v.asIdeal)
    {a b : ℤ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hna : ¬ (p : ℤ) ∣ a) (hnb : ¬ (p : ℤ) ∣ b)
    (hj : E.j = (a : ℚ) / (b : ℚ)) :
    (E⁄(v.adicCompletion ℚ)).HasPotentialGoodReduction (v.adicCompletionIntegers ℚ) ∧
    ((hessian E)⁄(v.adicCompletion ℚ)).HasPotentialGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
  refine ⟨hasPotentialGoodReduction_rat_div_of_not_dvd E v hp hv hbQ hnb hj, ?_⟩
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdenH_ndvd : ¬ (p : ℤ) ∣ 27 * b * a ^ 2 := fun h ↦ by
    rcases hp_int.dvd_or_dvd h with h27b | ha2
    · rcases hp_int.dvd_or_dvd h27b with h27 | hb'
      · exact hp3 (hp_int.dvd_of_dvd_pow (by rw [show (3 : ℤ) ^ 3 = 27 by norm_num]; exact h27))
      · exact hnb hb'
    · exact hna (hp_int.dvd_of_dvd_pow ha2)
  have hdenH0 : ((27 * b * a ^ 2 : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num) hb0) (pow_ne_zero 2 ha0)
  exact hasPotentialGoodReduction_rat_div_of_not_dvd (hessian E) v hp hv hdenH0 hdenH_ndvd
    (j_hessian_of_rat_div E hc4 ha0 hb0 hj)

private lemma hasPotentialGoodReduction_H_qt_iff_hessian
    {q t : ℤ} (hq0 : (q : ℚ) ≠ 0)
    [(E_qt q t).IsElliptic] [(H_qt q t).IsElliptic] [(hessian (E_qt q t)).IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    ((H_qt q t)⁄(v.adicCompletion ℚ)).HasPotentialGoodReduction (v.adicCompletionIntegers ℚ) ↔
      ((hessian (E_qt q t))⁄(v.adicCompletion ℚ)).HasPotentialGoodReduction
        (v.adicCompletionIntegers ℚ) := by
  let C : WeierstrassCurve.VariableChange ℚ :=
    ⟨(Units.mk0 (8 * (q : ℚ) ^ 2) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq0)))⁻¹, 0, 0, 0⟩
  have hCH : (hessian (E_qt q t))⁄(v.adicCompletion ℚ) =
      C.baseChange (v.adicCompletion ℚ) • ((H_qt q t)⁄(v.adicCompletion ℚ)) := by
    have hE := hessian_E_qt (q := (q : ℚ)) (t := (t : ℚ)) hq0
    change (hessian (E_qt q t)).map (algebraMap ℚ (v.adicCompletion ℚ)) =
      (C.map (algebraMap ℚ (v.adicCompletion ℚ))) •
        ((H_qt q t).map (algebraMap ℚ (v.adicCompletion ℚ)))
    rw [WeierstrassCurve.map_variableChange, hE]
  rw [hCH]
  exact (WeierstrassCurve.hasPotentialGoodReduction_smul (v.adicCompletionIntegers ℚ)
    (C.baseChange (v.adicCompletion ℚ)) ((H_qt q t)⁄(v.adicCompletion ℚ))).symm

private lemma hasPotentialGoodReduction_of_minimal_hasGoodReduction
    {K R : Type 0} [Field K] [CommRing R] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] [IsDiscreteValuationRing R]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hgood : (W.minimal R).HasGoodReduction R) :
    W.HasPotentialGoodReduction R := by
  obtain ⟨C, hC⟩ := W.exists_smul_eq_minimal R
  rw [← WeierstrassCurve.hasPotentialGoodReduction_smul R C W, hC]
  exact hgood.hasPotentialGoodReduction

private lemma baseChange_rat_adicCompletion_inst_eq
    (W : WeierstrassCurve ℚ) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    (W⁄(v.adicCompletion ℚ)) =
      @WeierstrassCurve.baseChange ℚ Rat.instField.toCommRing W (v.adicCompletion ℚ)
        (IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField ℚ v).toCommRing
        (IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v) := by
  let a1 : Algebra ℚ (v.adicCompletion ℚ) := DivisionRing.toRatAlgebra
  let a2 : Algebra ℚ (v.adicCompletion ℚ) :=
    IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  have halg (x : ℚ) : a1.algebraMap x = a2.algebraMap x :=
    congrArg (fun a : Algebra ℚ (v.adicCompletion ℚ) ↦ a.algebraMap x) (Subsingleton.elim a1 a2)
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;>
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> exact halg _

private lemma reductionSymbol_congr {K R : Type 0} [Field K] [CommRing R] [IsDomain R]
    [Algebra R K] [IsFractionRing R K] [IsDiscreteValuationRing R]
    [PerfectField (IsLocalRing.ResidueField R)]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂) :
    W₁.reductionSymbol R = W₂.reductionSymbol R := by
  subst h
  rfl

private def LocalConds (E H : WeierstrassCurve ℚ) [E.IsElliptic] [H.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) : Prop :=
  ((E⁄(v.adicCompletion ℚ)).HasPotentialGoodReduction (v.adicCompletionIntegers ℚ) ↔
    (H⁄(v.adicCompletion ℚ)).HasPotentialGoodReduction (v.adicCompletionIntegers ℚ)) ∧
  ((E⁄(v.adicCompletion ℚ)).HasPotentialGoodReduction (v.adicCompletionIntegers ℚ) →
    ¬ IsForbiddenKodaira
        ((E⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ)) ∧
    ¬ IsForbiddenKodaira
        ((H⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ)))

private theorem prop_3Comps_of_smul_rat (E H : WeierstrassCurve ℚ) [E.IsElliptic] [H.IsElliptic]
    (hc4 : E.c₄ ≠ 0) (C : WeierstrassCurve.VariableChange ℚ) (hCH : C • H = hessian E)
    (hthree : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ), (3 : 𝓞 ℚ) ∈ v.asIdeal →
      ¬ (E⁄(v.adicCompletion ℚ)).HasPotentialGoodReduction (v.adicCompletionIntegers ℚ))
    (hlocal : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ), LocalConds E H v) :
    AreSelmerCompanionsAllExtensions 3 E H := by
  refine prop_3Comps_of_smul E H hc4 C hCH (fun v hv ↦ ?_) (fun v ↦ ?_) (fun v ↦ ?_)
  · rw [← baseChange_rat_adicCompletion_inst_eq E v]
    exact hthree v hv
  · rw [← baseChange_rat_adicCompletion_inst_eq E v,
      ← baseChange_rat_adicCompletion_inst_eq H v]
    exact (hlocal v).1
  · rw [← reductionSymbol_congr (baseChange_rat_adicCompletion_inst_eq E v),
      ← reductionSymbol_congr (baseChange_rat_adicCompletion_inst_eq H v),
      ← baseChange_rat_adicCompletion_inst_eq E v]
    exact (hlocal v).2

end Helpers

/-! ## Two-Adic Multiplicity and `j`-Invariant Bounds -/

section TwoAdicHelpers

private lemma exists_pow_two_mul_odd (n : ℤ) (hn : n ≠ 0) :
    ∃ (k : ℕ) (m : ℤ), n = (2 : ℤ) ^ k * m ∧ ¬ (2 : ℤ) ∣ m :=
  let ⟨m, hm⟩ := (Int.finiteMultiplicity_iff.2 ⟨by decide, hn⟩).exists_eq_pow_mul_and_not_dvd
  ⟨_, m, hm⟩

private lemma pow_two_le_of_dvd_mul_odd {a k : ℕ} {m : ℤ} (hm : ¬ (2 : ℤ) ∣ m)
    (hdvd : (2 : ℤ) ^ a ∣ (2 : ℤ) ^ k * m) : a ≤ k := by
  by_contra hk
  have hlt : k < a := Nat.lt_of_not_le hk
  have hsub : a = k + (a - k - 1 + 1) := by omega
  rw [hsub, pow_add, mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num))] at hdvd
  have h2pow : (2 : ℤ) ∣ (2 : ℤ) ^ (a - k - 1 + 1) := dvd_pow_self (2 : ℤ) (by omega)
  exact hm (h2pow.trans hdvd)

private lemma lt_of_not_pow_two_dvd_mul_odd {b k : ℕ} {m : ℤ}
    (hndvd : ¬ (2 : ℤ) ^ b ∣ (2 : ℤ) ^ k * m) : k < b := by
  by_contra hk
  have hle : b ≤ k := Nat.le_of_not_lt hk
  exact hndvd ((pow_dvd_pow (2 : ℤ) hle).trans (dvd_mul_right _ _))

private lemma pow_two_eq_of_odd {a b : ℕ} {u v : ℤ}
    (hu : ¬ (2 : ℤ) ∣ u) (hv : ¬ (2 : ℤ) ∣ v)
    (heq : (2 : ℤ) ^ a * u = (2 : ℤ) ^ b * v) : a = b :=
  le_antisymm
    (pow_two_le_of_dvd_mul_odd hv ⟨u, by rw [← heq]⟩)
    (pow_two_le_of_dvd_mul_odd hu ⟨v, by rw [heq]⟩)

private lemma two_adic_not_dvd_odd_sub_sq {e : ℕ} {A q s u : ℤ}
    (hA : A = (2 : ℤ) ^ (2 * e + 1) * u) (hu : ¬ (2 : ℤ) ∣ u) (hq : ¬ (2 : ℤ) ∣ q) :
    ¬ (2 : ℤ) ^ (2 * e + 2) ∣ A - q * s ^ 2 := by
  rintro ⟨r, hr⟩
  have hqs : q * s ^ 2 = (2 : ℤ) ^ (2 * e + 1) * (u - 2 * r) := by
    rw [hA] at hr
    linear_combination -hr
  have hu2 : ¬ (2 : ℤ) ∣ (u - 2 * r) := fun h ↦ hu (by
    have hu_eq : u = (u - 2 * r) + 2 * r := by ring
    exact hu_eq ▸ dvd_add h (dvd_mul_right 2 r))
  by_cases hs0 : s = 0
  · rw [hs0] at hqs
    have hz : (2 : ℤ) ^ (2 * e + 1) * (u - 2 * r) = 0 := by linear_combination -hqs
    rcases mul_eq_zero.mp hz with hp0 | hu0
    · exact absurd hp0 (pow_ne_zero _ (by norm_num))
    · exact hu2 (hu0 ▸ dvd_zero _)
  · obtain ⟨ks, ms, hs, hms⟩ := exists_pow_two_mul_odd s hs0
    have hqm_ndvd : ¬ (2 : ℤ) ∣ q * ms ^ 2 := fun h ↦
      (Int.prime_two.dvd_or_dvd h).elim hq fun hms' ↦ hms (Int.prime_two.dvd_of_dvd_pow hms')
    have hpow : (2 : ℤ) ^ (2 * ks) * (q * ms ^ 2) = (2 : ℤ) ^ (2 * e + 1) * (u - 2 * r) := by
      calc (2 : ℤ) ^ (2 * ks) * (q * ms ^ 2)
          = q * ((2 : ℤ) ^ ks * ms) ^ 2 := by rw [mul_comm 2 ks, pow_mul]; ring
        _ = q * s ^ 2 := by rw [← hs]
        _ = (2 : ℤ) ^ (2 * e + 1) * (u - 2 * r) := hqs
    have heq := pow_two_eq_of_odd hqm_ndvd hu2 hpow
    omega

private lemma j_E_qt_two_form (q t : ℤ) (hq : Table1Condition q t) (hq12 : q ≠ 12)
    [(E_qt q t).IsElliptic] :
    ∃ (k : ℕ) (a b : ℤ), 6 ≤ k ∧ k ≤ 11 ∧ ¬ (2 : ℤ) ∣ a ∧ ¬ (2 : ℤ) ∣ b ∧ b ≠ 0 ∧
      (E_qt q t).j = ((2 : ℤ) ^ k * a : ℚ) / (b : ℚ) := by
  have hqT : q ∈ Table1Q := table1Q_of_table1Condition hq
  have hne : (q, t) ≠ (12, 0) := fun h ↦ hq12 (Prod.ext_iff.mp h).1
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast q_ne_zero_of_table1Q hqT
  let num : ℤ := 6912 * (q - 9) ^ 3
  let den : ℤ := 4 * (q - 9) ^ 3 - q * (2 * q - 27 + 81 * q * t) ^ 2
  have hden0 : den ≠ 0 := E_qt_factor_ne_zero q t hqT hne
  have hnum0 : num ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 (sub_ne_zero.mpr (q_ne_nine_of_table1Q hqT)))
  obtain ⟨kn, an, hnum_eq, han_odd⟩ := exists_pow_two_mul_odd num hnum0
  obtain ⟨kd, ad, hden_eq, had_odd⟩ := exists_pow_two_mul_odd den hden0
  have had0 : ad ≠ 0 := fun h ↦ hden0 (by simp [hden_eq, h])
  have hkn_of_sub9 : ∀ {e : ℕ} {c : ℤ}, q - 9 = (2 : ℤ) ^ e * c → ¬ (2 : ℤ) ∣ c →
      kn = 8 + 3 * e := fun {e c} hc hcodd ↦ pow_two_eq_of_odd han_odd (b := 8 + 3 * e)
    (v := 27 * c ^ 3)
    (fun h ↦ (Int.prime_two.dvd_or_dvd h).elim (by decide) fun hc3 ↦
      hcodd (Int.prime_two.dvd_of_dvd_pow hc3))
    (hnum_eq.symm.trans <| by
      calc (num : ℤ) = (2 : ℤ) ^ 8 * ((2 : ℤ) ^ e) ^ 3 * (27 * c ^ 3) := by
            dsimp [num]; rw [hc]; ring
        _ = (2 : ℤ) ^ (8 + 3 * e) * (27 * c ^ 3) := by
            rw [← pow_mul, mul_comm e 3, ← pow_add])
  have hk_bounds : kd ≤ kn ∧ 6 ≤ kn - kd ∧ kn - kd ≤ 11 := by
    have hcase16 : ∀ {c s : ℤ}, q - 9 = 8 * c → ¬ (2 : ℤ) ∣ c → ¬ (2 : ℤ) ∣ q →
        2 * q - 27 + 81 * q * t = 8 * s → kd ≤ kn ∧ 6 ≤ kn - kd ∧ kn - kd ≤ 11 := by
      intro c s hc hcodd hqodd hs
      have hkn : kn = 17 := hkn_of_sub9 (e := 3) (by simpa using hc) hcodd
      have h6 : 6 ≤ kd := pow_two_le_of_dvd_mul_odd had_odd ⟨32 * c ^ 3 - q * s ^ 2, by
        rw [← hden_eq]; dsimp [den]; rw [hc, hs]; ring⟩
      have h12 : kd < 12 := lt_of_not_pow_two_dvd_mul_odd <| by
        rw [← hden_eq]; dsimp [den]
        exact two_adic_not_dvd_odd_sub_sq (e := 5) (u := c ^ 3)
          (by rw [hc]; ring) (fun h ↦ hcodd (Int.prime_two.dvd_of_dvd_pow h)) hqodd
      omega
    have hcase4 : ∀ {c s : ℤ}, q - 9 = 4 * c → ¬ (2 : ℤ) ∣ c → ¬ (2 : ℤ) ∣ q →
        2 * q - 27 + 81 * q * t = 4 * s → ¬ (2 : ℤ) ∣ s →
        kd ≤ kn ∧ 6 ≤ kn - kd ∧ kn - kd ≤ 11 := by
      intro c s hc hcodd hqodd hs hsodd
      have hkn : kn = 14 := hkn_of_sub9 (e := 2) (by simpa using hc) hcodd
      have hkd : kd = 4 := pow_two_eq_of_odd had_odd (b := 4) (v := 16 * c ^ 3 - q * s ^ 2)
        (fun h ↦ by
          have h1 : (2 : ℤ) ∣ q * s ^ 2 := by
            have : q * s ^ 2 = 2 * (8 * c ^ 3) - (16 * c ^ 3 - q * s ^ 2) := by ring
            exact this ▸ dvd_sub (dvd_mul_right _ _) h
          exact (Int.prime_two.dvd_or_dvd h1).elim hqodd fun hs' ↦
            hsodd (Int.prime_two.dvd_of_dvd_pow hs'))
        (hden_eq.symm.trans (by dsimp [den]; rw [hc, hs]; ring))
      omega
    have hcase3 : ∀ {c s : ℤ}, q - 9 = 2 * c → ¬ (2 : ℤ) ∣ c → ¬ (2 : ℤ) ∣ q →
        2 * q - 27 + 81 * q * t = 4 * s → kd ≤ kn ∧ 6 ≤ kn - kd ∧ kn - kd ≤ 11 := by
      intro c s hc hcodd hqodd hs
      have hkn : kn = 11 := hkn_of_sub9 (e := 1) (by simpa using hc) hcodd
      have h4 : 4 ≤ kd := pow_two_le_of_dvd_mul_odd had_odd ⟨2 * c ^ 3 - q * s ^ 2, by
        rw [← hden_eq]; dsimp [den]; rw [hc, hs]; ring⟩
      have h6 : kd < 6 := lt_of_not_pow_two_dvd_mul_odd <| by
        rw [← hden_eq]; dsimp [den]
        exact two_adic_not_dvd_odd_sub_sq (e := 2) (u := c ^ 3)
          (by rw [hc]; ring) (fun h ↦ hcodd (Int.prime_two.dvd_of_dvd_pow h)) hqodd
      omega
    rcases hq with ⟨hq1, ht8⟩ | ⟨hq3, ht4⟩ | hq81012
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, t = 8 * m + 1 := ⟨t / 8, by omega⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq1
      rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hcase16 (c := -3) (s := -1215 * m - 159)
          (by norm_num) (by omega) (by omega) (by rw [hm]; ring)
      · exact hcase16 (c := -1) (s := 81 * m + 7)
          (by norm_num) (by omega) (by omega) (by rw [hm]; ring)
      · exact hcase4 (c := -1) (s := 810 * m + 97)
          (by norm_num) (by omega) (by omega) (by rw [hm]; ring) (by omega)
      · exact hcase4 (c := 1) (s := 2106 * m + 263)
          (by norm_num) (by omega) (by omega) (by rw [hm]; ring) (by omega)
      · exact hcase16 (c := 1) (s := 1377 * m + 173)
          (by norm_num) (by omega) (by omega) (by rw [hm]; ring)
      · exact hcase4 (c := 3) (s := 3402 * m + 429)
          (by norm_num) (by omega) (by omega) (by rw [hm]; ring) (by omega)
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, t = 4 * m + 3 := ⟨(t - 3) / 4, by omega⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq3
      rcases hq3 with rfl | rfl | rfl
      · exact hcase3 (c := -3) (s := 243 * m + 177)
          (by norm_num) (by omega) (by omega) (by rw [hm]; ring)
      · exact hcase3 (c := -1) (s := 567 * m + 422)
          (by norm_num) (by omega) (by omega) (by rw [hm]; ring)
      · exact hcase3 (c := 1) (s := 891 * m + 667)
          (by norm_num) (by omega) (by omega) (by rw [hm]; ring)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hq81012
      rcases hq81012 with rfl | rfl | rfl
      · have hkn : kn = 8 := hkn_of_sub9 (e := 0) (c := -1) (by norm_num) (by omega)
        have hkd : kd = 2 := pow_two_eq_of_odd had_odd (b := 2) (v := -1 - 2 * (-11 + 648 * t) ^ 2)
          (by rintro ⟨r, hr⟩; set z := (-11 + 648 * t) ^ 2; omega)
          (hden_eq.symm.trans (by dsimp [den]; ring))
        omega
      · have hkn : kn = 8 := hkn_of_sub9 (e := 0) (c := 1) (by norm_num) (by omega)
        have hkd : kd = 1 := pow_two_eq_of_odd had_odd (b := 1) (v := 2 - 5 * (-7 + 810 * t) ^ 2)
          (by
            rintro ⟨r, hr⟩
            set w := (405 * t - 4)
            set z := (-1 - 5 * (2 * w ^ 2 + 2 * w))
            have hmod : 2 - 5 * (-7 + 810 * t) ^ 2 = 2 * z - 1 := by dsimp [z, w]; ring
            omega)
          (hden_eq.symm.trans (by dsimp [den]; ring))
        omega
      · exact absurd rfl hq12
  refine ⟨kn - kd, an, ad, hk_bounds.2.1, hk_bounds.2.2, han_odd, had_odd, had0, ?_⟩
  rw [j_E_qt hq0]
  have hnum_Q : (6912 * ((q : ℚ) - 9) ^ 3) = ((2 : ℤ) ^ kn * an : ℚ) := by exact_mod_cast hnum_eq
  have hden_Q : (4 * ((q : ℚ) - 9) ^ 3 - (q : ℚ) * (2 * q - 27 + 81 * q * t) ^ 2) =
      ((2 : ℤ) ^ kd * ad : ℚ) := by exact_mod_cast hden_eq
  have hk_add : kd + (kn - kd) = kn := Nat.add_sub_of_le hk_bounds.1
  have hpow_split : ((2 : ℤ) ^ kn : ℚ) = ((2 : ℤ) ^ kd : ℚ) * ((2 : ℤ) ^ (kn - kd) : ℚ) := by
    exact_mod_cast (show (2 : ℤ) ^ kn = (2 : ℤ) ^ kd * (2 : ℤ) ^ (kn - kd) from by
      rw [← pow_add, hk_add])
  have h2kd : ((2 : ℤ) ^ kd : ℚ) ≠ 0 := by positivity
  rw [hnum_Q, hden_Q, hpow_split]
  push_cast
  field_simp [h2kd]

end TwoAdicHelpers

/-! ## Prime-by-Prime Verification of `LocalConds` -/

section LocalCases

private lemma localConds_two_q12 (t : ℤ) (ht0 : t ≠ 0)
    [(E_qt 12 t).IsElliptic] [(H_qt 12 t).IsElliptic] (hc4 : (E_qt 12 t).c₄ ≠ 0)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (hv : (2 : 𝓞 ℚ) ∈ v.asIdeal)
    (hkod2 :
      ¬ IsForbiddenKodaira (((E_qt 12 t)⁄(v.adicCompletion ℚ)).reductionSymbol
          (v.adicCompletionIntegers ℚ)) ∧
      ¬ IsForbiddenKodaira (((H_qt 12 t)⁄(v.adicCompletion ℚ)).reductionSymbol
          (v.adicCompletionIntegers ℚ))) :
    LocalConds (E_qt 12 t) (H_qt 12 t) v := by
  have : (hessian (E_qt 12 t)).IsElliptic := isElliptic_hessian (E_qt 12 t) hc4
  refine ⟨?_, fun _ ↦ hkod2⟩
  have hiff := hasPotentialGoodReduction_H_qt_iff_hessian (q := 12) (t := t) (by norm_num) v
  norm_num at hiff
  rw [hiff]
  have h162 : (162 * t - 1 : ℤ) ≠ 0 := by omega
  let m : ℤ := 3 * t * (162 * t - 1)
  have hm0 : m ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ht0) h162
  have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm0
  have hj12 : (E_qt 12 t).j = (-8 : ℚ) / (m : ℚ) := by
    rw [j_E_qt (q := 12) (t := t) (by norm_num)]
    have hdenQ := E_qt_factor_ne_zero_rat (q := 12) (t := t) (by decide)
      (fun h ↦ ht0 (Prod.mk.inj h).2)
    push_cast at hdenQ
    rw [div_eq_div_iff hdenQ hmQ]
    dsimp [m]
    push_cast
    ring
  have hjH12 : (hessian (E_qt 12 t)).j =
      ((8 * (1 + 864 * m) ^ 3 : ℤ) : ℚ) / ((27 * m : ℤ) : ℚ) := by
    rw [j_hessian (E_qt 12 t) hc4, hj12]
    push_cast
    field_simp [hmQ]
    ring
  by_cases h16 : (16 : ℤ) ∣ t
  · obtain ⟨r, htr⟩ := h16
    have hr0 : r ≠ 0 := fun h ↦ ht0 (by simp [htr, h])
    let m' : ℤ := 2 * (3 * r * (162 * t - 1))
    have hm'0 : m' ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (by norm_num) hr0) h162)
    have hj12' : (E_qt 12 t).j = (-1 : ℚ) / (m' : ℚ) := by
      rw [hj12, div_eq_div_iff hmQ (Int.cast_ne_zero.mpr hm'0)]
      dsimp [m, m']
      rw [htr]
      push_cast
      ring
    have hneg := not_hasPotentialGoodReduction_E_and_hessian_of_rat_div (E_qt 12 t) hc4 v
      Nat.prime_two hv (a := -1) (b := m') (by norm_num) hm'0 (by decide)
      ⟨3 * r * (162 * t - 1), rfl⟩ hj12'
    exact iff_of_false hneg.1 hneg.2
  · obtain ⟨k, u, htu, hu_odd⟩ := exists_pow_two_mul_odd t ht0
    have hk4 : k < 4 := lt_of_not_pow_two_dvd_mul_odd (htu ▸ h16)
    let n := 3 - k
    have hn_add : k + n = 3 := by omega
    have hdenE_odd : ¬ (2 : ℤ) ∣ 3 * u * (162 * t - 1) := fun h ↦
      (Int.prime_two.dvd_or_dvd h).elim
        (fun h3u ↦ (Int.prime_two.dvd_or_dvd h3u).elim (by decide) hu_odd) (by omega)
    have hdenE0 : ((3 * u * (162 * t - 1) : ℤ) : ℚ) ≠ 0 := fun h0 ↦
      hdenE_odd ((by exact_mod_cast h0 : 3 * u * (162 * t - 1) = 0) ▸ dvd_zero _)
    have h8 : (8 : ℚ) = ((2 : ℤ) ^ k : ℚ) * ((2 : ℤ) ^ n : ℚ) := by
      exact_mod_cast (show (8 : ℤ) = (2 : ℤ) ^ k * (2 : ℤ) ^ n by
        rw [← pow_add, hn_add]; norm_num)
    have hm_fac : (m : ℚ) = ((2 : ℤ) ^ k : ℚ) * (3 * (u : ℚ) * (162 * (t : ℚ) - 1)) := by
      exact_mod_cast (show m = (2 : ℤ) ^ k * (3 * u * (162 * t - 1)) by
        dsimp [m]; rw [htu]; ring)
    have hjE_pos : (E_qt 12 t).j =
        ((-(2 : ℤ) ^ n : ℤ) : ℚ) / ((3 * u * (162 * t - 1) : ℤ) : ℚ) := by
      rw [hj12, div_eq_div_iff hmQ hdenE0]
      push_cast
      rw [hm_fac, h8]
      ring
    have hdenH_odd : ¬ (2 : ℤ) ∣ 27 * (3 * u * (162 * t - 1)) := fun h ↦
      (Int.prime_two.dvd_or_dvd h).elim (by decide) hdenE_odd
    have hdenH0 : ((27 * (3 * u * (162 * t - 1)) : ℤ) : ℚ) ≠ 0 := fun h0 ↦
      hdenH_odd ((by exact_mod_cast h0 : 27 * (3 * u * (162 * t - 1)) = 0) ▸ dvd_zero _)
    have hjH_pos : (hessian (E_qt 12 t)).j =
        (((2 : ℤ) ^ n * (1 + 864 * m) ^ 3 : ℤ) : ℚ) /
          ((27 * (3 * u * (162 * t - 1)) : ℤ) : ℚ) := by
      have h27mQ : ((27 * m : ℤ) : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero (by norm_num) hm0
      rw [hjH12, div_eq_div_iff h27mQ hdenH0]
      push_cast
      rw [hm_fac, h8]
      ring
    exact iff_of_true
      (hasPotentialGoodReduction_rat_div_of_not_dvd (E_qt 12 t) v Nat.prime_two hv
        hdenE0 hdenE_odd hjE_pos)
      (hasPotentialGoodReduction_rat_div_of_not_dvd (hessian (E_qt 12 t)) v Nat.prime_two hv
        hdenH0 hdenH_odd hjH_pos)

private lemma localConds_two_ne_12 (q t : ℤ) (hq : Table1Condition q t) (hq12 : q ≠ 12)
    [(E_qt q t).IsElliptic] [(H_qt q t).IsElliptic] (hc4 : (E_qt q t).c₄ ≠ 0)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (hv : (2 : 𝓞 ℚ) ∈ v.asIdeal)
    (hkod2 :
      ¬ IsForbiddenKodaira (((E_qt q t)⁄(v.adicCompletion ℚ)).reductionSymbol
          (v.adicCompletionIntegers ℚ)) ∧
      ¬ IsForbiddenKodaira (((H_qt q t)⁄(v.adicCompletion ℚ)).reductionSymbol
          (v.adicCompletionIntegers ℚ))) :
    LocalConds (E_qt q t) (H_qt q t) v := by
  have hq0 : (q : ℚ) ≠ 0 := by
    exact_mod_cast q_ne_zero_of_table1Q (table1Q_of_table1Condition hq)
  have : (hessian (E_qt q t)).IsElliptic := isElliptic_hessian (E_qt q t) hc4
  refine ⟨?_, fun _ ↦ hkod2⟩
  rw [hasPotentialGoodReduction_H_qt_iff_hessian hq0 v]
  obtain ⟨k, a, b, hk6, hk11, ha_odd, hb_odd, hb0, hj_eq⟩ := j_E_qt_two_form q t hq hq12
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
  have ha0 : a ≠ 0 := fun h ↦ ha_odd (h ▸ dvd_zero _)
  have hj_eq' : (E_qt q t).j = (((2 : ℤ) ^ k * a : ℤ) : ℚ) / (b : ℚ) := by
    rw [hj_eq]; push_cast; rfl
  have hE_pg := hasPotentialGoodReduction_rat_div_of_not_dvd (E_qt q t) v Nat.prime_two hv
    hbQ hb_odd hj_eq'
  have hdenH_odd : ¬ (2 : ℤ) ∣ 27 * b * a ^ 2 := fun h ↦
    (Int.prime_two.dvd_or_dvd h).elim
      (fun h27b ↦ (Int.prime_two.dvd_or_dvd h27b).elim (by decide) hb_odd)
      fun ha2 ↦ ha_odd (Int.prime_two.dvd_of_dvd_pow ha2)
  have hdenH0 : ((27 * b * a ^ 2 : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hb0) (pow_ne_zero 2 ha0))
  have hjH_rat : ∃ numH : ℤ, (hessian (E_qt q t)).j =
      (numH : ℚ) / ((27 * b * a ^ 2 : ℤ) : ℚ) := by
    have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha0
    have h2kQ : (2 : ℚ) ^ k ≠ 0 := by positivity
    have hstep :
        (hessian (E_qt q t)).j =
          -((2 : ℚ) ^ k * a - 6912 * b) ^ 3 / (27 * b * ((2 : ℚ) ^ k * a) ^ 2) := by
      rw [j_hessian (E_qt q t) hc4, hj_eq]
      push_cast
      field_simp [haQ, hbQ, h2kQ]
    have hdenL : (27 * (b : ℚ) * ((2 : ℚ) ^ k * a) ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hbQ) (pow_ne_zero 2 (mul_ne_zero h2kQ haQ))
    rcases le_or_gt k 8 with hk8 | hk9
    · refine ⟨-((2 : ℤ) ^ k * (a - (2 : ℤ) ^ (8 - k) * 27 * b) ^ 3), ?_⟩
      have hpow_eq : (2 : ℚ) ^ 8 = (2 : ℚ) ^ k * (2 : ℚ) ^ (8 - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk8]
      have hpoly : (2 : ℚ) ^ k * a - 6912 * b =
          (2 : ℚ) ^ k * ((a : ℚ) - (2 : ℚ) ^ (8 - k) * 27 * b) := by
        rw [show (6912 : ℚ) = (2 : ℚ) ^ 8 * 27 by norm_num, hpow_eq]; ring
      rw [hstep, hpoly, mul_pow, div_eq_div_iff hdenL hdenH0]
      push_cast
      ring
    · refine ⟨-((2 : ℤ) ^ (24 - 2 * k) * ((2 : ℤ) ^ (k - 8) * a - 27 * b) ^ 3), ?_⟩
      have hpow_eq : (2 : ℚ) ^ k = (2 : ℚ) ^ 8 * (2 : ℚ) ^ (k - 8) := by
        rw [← pow_add]; congr 1; omega
      have hpow24 : ((2 : ℚ) ^ 8) ^ 3 = (2 : ℚ) ^ (24 - 2 * k) * ((2 : ℚ) ^ k) ^ 2 := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
      have hpoly : (2 : ℚ) ^ k * a - 6912 * b =
          (2 : ℚ) ^ 8 * ((2 : ℚ) ^ (k - 8) * a - 27 * b) := by
        rw [show (6912 : ℚ) = (2 : ℚ) ^ 8 * 27 by norm_num, hpow_eq]; ring
      rw [hstep, hpoly, mul_pow, hpow24, div_eq_div_iff hdenL hdenH0]
      push_cast
      ring
  rcases hjH_rat with ⟨numH, hjH_eq⟩
  have hH_pg := hasPotentialGoodReduction_rat_div_of_not_dvd (hessian (E_qt q t)) v Nat.prime_two hv
    hdenH0 hdenH_odd hjH_eq
  exact iff_of_true hE_pg hH_pg

private lemma localConds_two (q t : ℤ) (hq : Table1Condition q t) (hne : (q, t) ≠ (12, 0))
    [(E_qt q t).IsElliptic] [(H_qt q t).IsElliptic] (hc4 : (E_qt q t).c₄ ≠ 0)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (hv : (2 : 𝓞 ℚ) ∈ v.asIdeal) :
    LocalConds (E_qt q t) (H_qt q t) v := by
  obtain ⟨_, _, hkod2⟩ := Impl.lem_kodaira_check q t hq hne v hv
  by_cases hq12 : q = 12
  · subst hq12
    have ht0 : t ≠ 0 := fun h ↦ hne (by simp [h])
    exact localConds_two_q12 t ht0 hc4 v hv hkod2
  · exact localConds_two_ne_12 q t hq hq12 hc4 v hv hkod2

private lemma localConds_three (q t : ℤ) (hqT : q ∈ Table1Q) (hne : (q, t) ≠ (12, 0))
    [(E_qt q t).IsElliptic] [(H_qt q t).IsElliptic] (hc4 : (E_qt q t).c₄ ≠ 0)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (hv : (3 : 𝓞 ℚ) ∈ v.asIdeal) :
    LocalConds (E_qt q t) (H_qt q t) v := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast q_ne_zero_of_table1Q hqT
  have : (hessian (E_qt q t)).IsElliptic := isElliptic_hessian (E_qt q t) hc4
  obtain ⟨a, b, hcop, hbQ3, hj_eq⟩ := j_E_qt_three_form q t hqT hne
  have hna : ¬ (3 : ℤ) ∣ a := fun hd ↦ Int.prime_three.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hd)
  have ha0 : a ≠ 0 := fun h ↦ hna (h ▸ dvd_zero _)
  have hb3_0 : (3 * b : ℤ) ≠ 0 := fun h ↦ hbQ3 (by exact_mod_cast h)
  have hj_eq' : (E_qt q t).j = (a : ℚ) / ((3 * b : ℤ) : ℚ) := by
    simpa [Int.cast_mul] using hj_eq
  have hneg := not_hasPotentialGoodReduction_E_and_hessian_of_rat_div (E_qt q t) hc4 v
    Nat.prime_three hv ha0 hb3_0 hna (dvd_mul_right 3 b) hj_eq'
  have hH_np : ¬ ((H_qt q t)⁄(v.adicCompletion ℚ)).HasPotentialGoodReduction
      (v.adicCompletionIntegers ℚ) := by
    rw [hasPotentialGoodReduction_H_qt_iff_hessian hq0 v]
    exact hneg.2
  exact ⟨iff_of_false hneg.1 hH_np, fun h ↦ absurd h hneg.1⟩

private lemma localConds_ge_five_dvd_q (q t : ℤ) (hqT : q ∈ Table1Q) (hne : (q, t) ≠ (12, 0))
    [(E_qt q t).IsElliptic] [(H_qt q t).IsElliptic] (hc4 : (E_qt q t).c₄ ≠ 0)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hdvd_q : (p : ℤ) ∣ q)
    (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) :
    LocalConds (E_qt q t) (H_qt q t) v := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast q_ne_zero_of_table1Q hqT
  have : (hessian (E_qt q t)).IsElliptic := isElliptic_hessian (E_qt q t) hc4
  have hkod := kodaira_check_odd_prime_dvd_q q t hqT hne p hp hp5 hdvd_q v hv
  let num : ℤ := 6912 * (q - 9) ^ 3
  let den : ℤ := 4 * (q - 9) ^ 3 - q * (2 * q - 27 + 81 * q * t) ^ 2
  have hden0 : den ≠ 0 := E_qt_factor_ne_zero q t hqT hne
  have hnum_ndvd : ¬ (p : ℤ) ∣ num := not_dvd_6912_mul_sub_nine_cube hqT hp hp5
  have hnum0 : num ≠ 0 := fun h ↦ hnum_ndvd (h ▸ dvd_zero _)
  have hden_ndvd : ¬ (p : ℤ) ∣ den := fun hd ↦ by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h4c : (p : ℤ) ∣ 4 * (q - 9) ^ 3 := by
      have : 4 * (q - 9) ^ 3 = den + q * (2 * q - 27 + 81 * q * t) ^ 2 := by dsimp [den]; ring
      exact this ▸ dvd_add hd (dvd_mul_of_dvd_left hdvd_q _)
    rcases hp_int.dvd_or_dvd h4c with h4 | hcube
    · exact not_dvd_two_pow_mul_three_pow hp hp5 2 0 (by simpa using h4)
    · exact not_dvd_sub_nine_of_table1Q hqT hp hp5 (hp_int.dvd_of_dvd_pow hcube)
  have hjE : (E_qt q t).j = (num : ℚ) / (den : ℚ) := by
    rw [j_E_qt hq0]; dsimp [num, den]; push_cast; rfl
  have h3_ndvd : ¬ (p : ℤ) ∣ 3 := by simpa using not_dvd_two_pow_mul_three_pow hp hp5 0 1
  have hpg := hasPotentialGoodReduction_E_and_hessian_of_rat_div (E_qt q t) hc4 v hp h3_ndvd hv
    hnum0 hden0 hnum_ndvd hden_ndvd hjE
  refine ⟨?_, fun _ ↦ ?_⟩
  · rw [hasPotentialGoodReduction_H_qt_iff_hessian hq0 v]
    exact iff_of_true hpg.1 hpg.2
  · rw [hkod.1, hkod.2]
    simp [IsForbiddenKodaira]

private lemma localConds_ge_five_not_dvd_q (q t : ℤ) (hqT : q ∈ Table1Q) (hne : (q, t) ≠ (12, 0))
    [(E_qt q t).IsElliptic] [(H_qt q t).IsElliptic] (hc4 : (E_qt q t).c₄ ≠ 0)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hdvd_q : ¬ (p : ℤ) ∣ q)
    (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) :
    LocalConds (E_qt q t) (H_qt q t) v := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast q_ne_zero_of_table1Q hqT
  have : (hessian (E_qt q t)).IsElliptic := isElliptic_hessian (E_qt q t) hc4
  let num : ℤ := 6912 * (q - 9) ^ 3
  let den : ℤ := 4 * (q - 9) ^ 3 - q * (2 * q - 27 + 81 * q * t) ^ 2
  have hden0 : den ≠ 0 := E_qt_factor_ne_zero q t hqT hne
  have hnum_ndvd : ¬ (p : ℤ) ∣ num := not_dvd_6912_mul_sub_nine_cube hqT hp hp5
  have hnum0 : num ≠ 0 := fun h ↦ hnum_ndvd (h ▸ dvd_zero _)
  by_cases hden_dvd : (p : ℤ) ∣ den
  · have hjE : (E_qt q t).j = (num : ℚ) / (den : ℚ) := by
      rw [j_E_qt hq0]; dsimp [num, den]; push_cast; rfl
    have hneg := not_hasPotentialGoodReduction_E_and_hessian_of_rat_div (E_qt q t) hc4 v hp hv
      hnum0 hden0 hnum_ndvd hden_dvd hjE
    have hH_np : ¬ ((H_qt q t)⁄(v.adicCompletion ℚ)).HasPotentialGoodReduction
        (v.adicCompletionIntegers ℚ) := by
      rw [hasPotentialGoodReduction_H_qt_iff_hessian hq0 v]
      exact hneg.2
    exact ⟨iff_of_false hneg.1 hH_np, fun h ↦ absurd h hneg.1⟩
  · have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hnot16 : ¬ (p : ℤ) ∣ 16 := by simpa using not_dvd_two_pow_mul_three_pow hp hp5 4 0
    have hE_int_Δ : 27 * (E_qt_int q t).Δ = 16 * q ^ 9 * den := by
      simp only [E_qt_int, den, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have hH_int_Δ : (H_qt_int q t).Δ = -16 * q ^ 3 * (q - 9) ^ 6 * den := by
      simp only [H_qt_int, den, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have hE_ndvd : ¬ (p : ℤ) ∣ (E_qt_int q t).Δ := fun h ↦ by
      have h27 : (p : ℤ) ∣ 16 * q ^ 9 * den := hE_int_Δ ▸ dvd_mul_of_dvd_right h 27
      rcases hp_int.dvd_or_dvd h27 with h16q | hden'
      · rcases hp_int.dvd_or_dvd h16q with h16' | hq9
        · exact hnot16 h16'
        · exact hdvd_q (hp_int.dvd_of_dvd_pow hq9)
      · exact hden_dvd hden'
    have hH_ndvd : ¬ (p : ℤ) ∣ (H_qt_int q t).Δ := fun h ↦ by
      rw [hH_int_Δ] at h
      rcases hp_int.dvd_or_dvd h with h16q9 | hden'
      · rcases hp_int.dvd_or_dvd h16q9 with h16q | hsub6
        · rcases hp_int.dvd_or_dvd h16q with h16' | hq3
          · exact hnot16 (by simpa [dvd_neg] using h16')
          · exact hdvd_q (hp_int.dvd_of_dvd_pow hq3)
        · exact not_dvd_sub_nine_of_table1Q hqT hp hp5 (hp_int.dvd_of_dvd_pow hsub6)
      · exact hden_dvd hden'
    have hsE := reductionSymbol_I_zero_of_int_not_dvd_Δ (E_qt q t) v hp hv (E_qt_int q t)
      (E_qt_eq_baseChange q t) hE_ndvd
    have hsH := reductionSymbol_I_zero_of_int_not_dvd_Δ (H_qt q t) v hp hv (H_qt_int q t)
      (H_qt_eq_baseChange q t) hH_ndvd
    have hE_pg := hasPotentialGoodReduction_of_minimal_hasGoodReduction _
      ((WeierstrassCurve.reductionSymbol_eq_I_zero_iff _).mp hsE)
    have hH_pg := hasPotentialGoodReduction_of_minimal_hasGoodReduction _
      ((WeierstrassCurve.reductionSymbol_eq_I_zero_iff _).mp hsH)
    refine ⟨iff_of_true hE_pg hH_pg, fun _ ↦ ?_⟩
    rw [hsE, hsH]
    simp [IsForbiddenKodaira]

private lemma localConds_all (q t : ℤ) (hq : Table1Condition q t) (hne : (q, t) ≠ (12, 0))
    [(E_qt q t).IsElliptic] [(H_qt q t).IsElliptic] (hc4 : (E_qt q t).c₄ ≠ 0)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    LocalConds (E_qt q t) (H_qt q t) v := by
  have hqT : q ∈ Table1Q := table1Q_of_table1Condition hq
  obtain ⟨p, hp, hv⟩ := exists_prime_mem_asIdeal_rat v
  by_cases hp2 : p = 2
  · subst hp2
    exact localConds_two q t hq hne hc4 v hv
  · by_cases hp3 : p = 3
    · subst hp3
      exact localConds_three q t hqT hne hc4 v hv
    · have hp5 : 5 ≤ p := hp.five_le_of_ne_two_of_ne_three hp2 hp3
      by_cases hdvd_q : (p : ℤ) ∣ q
      · exact localConds_ge_five_dvd_q q t hqT hne hc4 v hp hp5 hdvd_q hv
      · exact localConds_ge_five_not_dvd_q q t hqT hne hc4 v hp hp5 hdvd_q hv

end LocalCases

/-! ## Theorem 4.2 (`thm_main`) and Theorem 1.2 (`thm_intro`) -/

namespace Impl

/-- **Theorem 4.2 (`thm_main`).** In every case of Table 1 except `(12, 0)`, the curves `E_{q,t}`
and `H_{q,t}` are `3`-Selmer companions over every number field. -/
theorem thm_main (q t : ℤ) (hq : Table1Condition q t) (hne : (q, t) ≠ (12, 0)) :
    ∃ (_ : (E_qt q t).IsElliptic) (_ : (H_qt q t).IsElliptic),
      AreSelmerCompanionsAllExtensions 3 (E_qt q t) (H_qt q t) := by
  have hqT : q ∈ Table1Q := table1Q_of_table1Condition hq
  have hE : (E_qt q t).IsElliptic := isElliptic_E_qt_of_table1Q q t hqT hne
  have hH : (H_qt q t).IsElliptic := isElliptic_H_qt_of_table1Q q t hqT hne
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast q_ne_zero_of_table1Q hqT
  have hq9 : (q : ℚ) - 9 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (q_ne_nine_of_table1Q hqT)
  have hc4 : (E_qt q t).c₄ ≠ 0 := by
    rw [E_qt_c₄]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hq0)) hq9
  let C : WeierstrassCurve.VariableChange ℚ :=
    ⟨(Units.mk0 (8 * (q : ℚ) ^ 2) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq0)))⁻¹, 0, 0, 0⟩
  have hCH : C • H_qt q t = hessian (E_qt q t) := (hessian_E_qt hq0).symm
  have hthree :
      ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ), ((3 : 𝓞 ℚ) ∈ v.asIdeal) →
        ¬ ((E_qt q t)⁄(v.adicCompletion ℚ)).HasPotentialGoodReduction
          (v.adicCompletionIntegers ℚ) := fun v hv ↦
    not_hasPotentialGoodReduction_E_qt_three q t hqT hne v hv
  exact ⟨hE, hH, prop_3Comps_of_smul_rat (E_qt q t) (H_qt q t) hc4 C hCH hthree
    (localConds_all q t hq hne hc4)⟩

/-- **Theorem 1.2 (`thm_intro`).** For `(q, t) ∈ ℤ²` satisfying Table 1 outside the five
exceptional pairs, `E_{q,t}` and `H_{q,t}` are non-isogenous `3`-Selmer companions over
every number field. -/
theorem thm_intro (q t : ℤ) (hq : Table1Condition q t) (hne : ¬ ExceptionalPair12 q t) :
    ∃ (_ : (E_qt q t).IsElliptic) (_ : (H_qt q t).IsElliptic),
      AreSelmerCompanionsAllExtensions 3 (E_qt q t) (H_qt q t) ∧
      ¬ Nonempty (Isogeny ((E_qt q t)⁄(AlgebraicClosure ℚ)).toAffine
        ((H_qt q t)⁄(AlgebraicClosure ℚ)).toAffine) := by
  have hne120 : (q, t) ≠ (12, 0) := fun h ↦ hne (by simp [ExceptionalPair12, h])
  have hqT : q ∈ Table1Q := table1Q_of_table1Condition hq
  have hne45 : ¬ ExceptionalPair45 q t := by
    intro h45
    by_cases h30 : (q, t) = (3, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h30
      simp [Table1Condition] at hq
    · apply hne
      simp only [ExceptionalPair45, ExceptionalPair12, Finset.mem_insert,
        Finset.mem_singleton] at h45 ⊢
      simpa [h30] using h45
  obtain ⟨hE, hH, hcomp⟩ := thm_main q t hq hne120
  obtain ⟨_, _, hnisog⟩ := prop_isog q t hqT hne45
  exact ⟨hE, hH, hcomp, hnisog⟩

end Impl

end SelmerCompanions

end
