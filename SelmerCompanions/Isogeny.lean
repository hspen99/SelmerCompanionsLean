module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import SelmerCompanions.Defs

import Mathlib.Data.Nat.Prime.Int
import SelmerCompanions.Hessian
import SelmerCompanions.Kodaira
import SelmerCompanions.Isogeny.CyclicTwoTorsion
import SelmerCompanions.Isogeny.QuadraticTwistDescent
import SelmerCompanions.Isogeny.TateNoCM

/-!
# Isogeny Non-existence and Galois Descent

This file combines:
* `SelmerCompanions.Isogeny.TateNoCM` (Tate-curve non-CM criterion),
* `SelmerCompanions.Isogeny.QuadraticTwistDescent` (where Lemma 4.6, `lem_Q_isog_core`, is proved),
* `SelmerCompanions.Isogeny.CyclicTwoTorsion` (cyclic factorisation and odd-degree `2`-torsion
  discriminant obstruction),

to prove `not_hasPotentialGoodReduction_E_qt_three` and Proposition 4.5 (`Impl.prop_isog`), and
re-exports `lem_Q_isog_core` from `SelmerCompanions.Isogeny.QuadraticTwistDescent` as
`Impl.lem_Q_isog`.
-/

public section

noncomputable section

open TauCeti
-- `Classical` provides decidability instances used in `prop_isog` and local field rewrites.
open scoped NumberField WeierstrassCurve Classical

namespace SelmerCompanions

/-- `E_{q,t}` does not have potential good reduction at the prime `3` for any `q ∈ Table1Q`
with `(q, t) ≠ (12, 0)`. -/
theorem not_hasPotentialGoodReduction_E_qt_three (q t : ℤ) (hq : q ∈ Table1Q)
    (hne : (q, t) ≠ (12, 0)) [(E_qt q t).IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (hv : (3 : 𝓞 ℚ) ∈ v.asIdeal) :
    ¬ ((E_qt q t)⁄(v.adicCompletion ℚ)).HasPotentialGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  obtain ⟨a, b, hcop, hb, hj⟩ := j_E_qt_three_form q t hq hne
  have hna : ¬ ((3 : ℕ) : ℤ) ∣ a := fun hdvd ↦
    Int.prime_three.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl (by simpa using hdvd))
  have hb3_ne0 : ((3 * b : ℤ) : ℚ) ≠ 0 := by simpa [Int.cast_mul] using hb
  refine not_hasPotentialGoodReduction_rat_div_of_dvd_not_dvd (E_qt q t) v Nat.prime_three
    (by simpa using hv) hb3_ne0 hna (by simp) ?_
  simpa [Int.cast_mul] using hj

namespace Impl

/-- **Lemma 4.6 (`lem_Q_isog`).** If `E` and `H` are elliptic curves over `ℚ` without geometric
complex multiplication and are `ℚbar`-isogenous, then `E` is `ℚ`-isogenous to some quadratic
twist of `H`. -/
theorem lem_Q_isog (E H : WeierstrassCurve ℚ) [E.IsElliptic] [H.IsElliptic]
    (hcm : ¬ E.HasGeometricCM)
    (hisog : Nonempty (Isogeny (E⁄(AlgebraicClosure ℚ)).toAffine
      (H⁄(AlgebraicClosure ℚ)).toAffine)) :
    ∃ (H' : WeierstrassCurve ℚ) (_ : H'.IsElliptic),
      IsQuadraticTwistOf H H' ∧ Nonempty (Isogeny E.toAffine H'.toAffine) :=
  lem_Q_isog_core E H hcm hisog

/-- **Proposition 4.5 (`prop_isog`).** For every `q ∈ Table1Q` and `t ∈ ℤ` outside the
six exceptional pairs, `E_{q,t}` and `H_{q,t}` are not `ℚbar`-isogenous. -/
theorem prop_isog (q t : ℤ) (hq : q ∈ Table1Q) (hne : ¬ ExceptionalPair45 q t) :
    ∃ (_ : (E_qt q t).IsElliptic) (_ : (H_qt q t).IsElliptic),
      ¬ Nonempty (Isogeny ((E_qt q t)⁄(AlgebraicClosure ℚ)).toAffine
        ((H_qt q t)⁄(AlgebraicClosure ℚ)).toAffine) := by
  have hne12 : (q, t) ≠ (12, 0) :=
    fun h ↦ hne (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp [ExceptionalPair45])
  have hE : (E_qt q t).IsElliptic := isElliptic_E_qt_of_table1Q q t hq hne12
  have hH : (H_qt q t).IsElliptic := isElliptic_H_qt_of_table1Q q t hq hne12
  refine ⟨hE, hH, fun hisog ↦ ?_⟩
  let I : Ideal (𝓞 ℚ) := Ideal.comap Rat.ringOfIntegersEquiv.toRingHom (Ideal.span {(3 : ℤ)})
  have h3_prime : (Ideal.span {(3 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)).mpr Int.prime_three
  have hI_ne : I ≠ ⊥ := fun hb ↦ by
    have h3 : (3 : 𝓞 ℚ) ∈ I := Ideal.mem_comap.mpr (by simp [map_ofNat])
    rw [hb] at h3
    norm_num at h3
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) := ⟨I, h3_prime.comap _, hI_ne⟩
  have hv : (3 : 𝓞 ℚ) ∈ v.asIdeal := Ideal.mem_comap.mpr (by simp [map_ofNat])
  have hnpg := not_hasPotentialGoodReduction_E_qt_three q t hq hne12 v hv
  have hcm : ¬ (E_qt q t).HasGeometricCM :=
    not_hasGeometricCM_of_not_hasPotentialGoodReduction (E_qt q t) v (by
      convert hnpg using 3
      exact Subsingleton.elim _ _)
  obtain ⟨H', _, htw, ⟨φ₀⟩⟩ := lem_Q_isog (E_qt q t) (H_qt q t) hcm hisog
  obtain ⟨φ, hcyc⟩ := exists_cyclic_isogeny_of_isogeny φ₀
  have hodd : Odd φ.degree := odd_of_mem_mazurKenku_not_even φ.degree
    (mazurKenku_cyclic_isogeny_degree φ hcyc)
    (no_even_cyclic_isogeny_E_qt_H_qt q t hq hne H' htw φ hcyc)
  obtain ⟨c, hc⟩ := exists_sq_mul_Δ_eq_of_odd_degree_isogeny φ hodd
  rcases htw with ⟨d, C, hC⟩
  let w : ℚ := ((C.u : ℚ)⁻¹) ^ 6 * (4 * (d : ℚ)) ^ 3 * (3 * ((q : ℚ) - 9) ^ 3 / (q : ℚ) ^ 3)
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast q_ne_zero_of_table1Q hq
  have hq9 : (q : ℚ) - 9 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (q_ne_nine_of_table1Q hq)
  have hΔ_H' : H'.Δ = (((C.u : ℚ)⁻¹) ^ 6 * (4 * (d : ℚ)) ^ 3) ^ 2 * (H_qt q t).Δ := by
    rw [← hC, WeierstrassCurve.variableChange_Δ, WeierstrassCurve.Δ_quadraticTwistOf,
      Units.val_inv_eq_inv_val]
    ring
  have hΔ_eq : H'.Δ = -3 * w ^ 2 * (E_qt q t).Δ := by
    rw [hΔ_H', Δ_H_qt_eq_mul_Δ_E_qt hq0]
    dsimp only [w]
    ring
  rw [hc] at hΔ_eq
  have hcoeff : (c : ℚ) ^ 2 = -3 * w ^ 2 := mul_right_cancel₀ hE.isUnit.ne_zero hΔ_eq
  have hw0 : w ≠ 0 := by
    dsimp only [w]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (Units.ne_zero _)))
        (pow_ne_zero _ (mul_ne_zero (by norm_num) (Units.ne_zero _))))
      (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hq9)) (pow_ne_zero _ hq0))
  have hsq : ((c : ℚ) / w) ^ 2 = -3 := by rw [div_pow, hcoeff]; field_simp
  linarith [sq_nonneg ((c : ℚ) / w)]

end Impl

end SelmerCompanions

end
