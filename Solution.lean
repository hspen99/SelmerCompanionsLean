module

public import SelmerCompanions.Defs

import SelmerCompanions.MainSelmer

/-!
# Solution for "Constructing families of 3-Selmer companions"

All 9 target results from `Challenge.lean` are proved here without `sorry`, using only standard
Lean axioms and the three approved axioms in `SelmerCompanions.Defs`.
-/

public section

open TauCeti ValuativeRel
open scoped WeierstrassCurve Classical

namespace SelmerCompanions

/-- **Lemma 3.3 (`lem_mult`).** Over a local field `K` of mixed characteristic, if `H = hessian E`
is not a union of three lines (`E.c₄ ≠ 0`), then:
1. If `E` has potentially multiplicative reduction, so does `H`.
2. If `E` has multiplicative reduction, so does `H`, and `E` has split multiplicative reduction
   if and only if `H` does. -/
theorem lem_mult {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (E : WeierstrassCurve K) [E.IsElliptic] (hc4 : E.c₄ ≠ 0) :
    ∃ (_ : (hessian E).IsElliptic),
      (¬ E.HasPotentialGoodReduction 𝒪[K] → ¬ (hessian E).HasPotentialGoodReduction 𝒪[K]) ∧
      ((E.minimal 𝒪[K]).HasMultiplicativeReduction 𝒪[K] →
        ((hessian E).minimal 𝒪[K]).HasMultiplicativeReduction 𝒪[K] ∧
        ((E.minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K] ↔
          ((hessian E).minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K])) :=
  Impl.lem_mult E hc4

/-- **Proposition 3.6 (`prop_tors_isom`).** If `E` is an elliptic curve in characteristic zero
with `E.c₄ ≠ 0` (`j(E) ≠ 0`), then `hessian E` is elliptic and there is a `G_K`-equivariant
isomorphism `E[3] ≃+ (hessian E)[3]` given by the inflection-point map. -/
theorem prop_tors_isom {K : Type*} [Field K] [CharZero K]
    (E : WeierstrassCurve K) [E.IsElliptic] (hc4 : E.c₄ ≠ 0) :
    ∃ (_ : (hessian E).IsElliptic) (α : E.TorsionCoeff 3 ≃+ (hessian E).TorsionCoeff 3),
      (∀ (g : AbsoluteGaloisGroup K) (P : E.TorsionCoeff 3), α (g • P) = g • α P) ∧
      IsHessianTorsionMap E α :=
  Impl.prop_tors_isom E hc4

/-- **Proposition 3.7 (`prop_canon`).** Over a local field `K` of mixed characteristic, if both
`E` and `hessian E` have potentially multiplicative reduction, the inflection identification
`α : E[3] ≃+ (hessian E)[3]` carries the canonical subgroup of `E` onto that of `hessian E`. -/
theorem prop_canon {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (E : WeierstrassCurve K) [E.IsElliptic] [(hessian E).IsElliptic]
    (hE : ¬ E.HasPotentialGoodReduction 𝒪[K])
    (hH : ¬ (hessian E).HasPotentialGoodReduction 𝒪[K])
    (α : E.TorsionCoeff 3 ≃+ (hessian E).TorsionCoeff 3)
    (hα : IsHessianTorsionMap E α) :
    ∀ P : E.TorsionCoeff 3,
      InCanonicalSubgroup E 3 P ↔ InCanonicalSubgroup (hessian E) 3 (α P) :=
  Impl.prop_canon E hE hH α hα

/-- **Proposition 3.8 (`prop_3Comps`).** If `E` over a number field `K` has `E.c₄ ≠ 0`,
potentially multiplicative reduction at all primes above `3`, the same bad and potentially
multiplicative primes as `hessian E`, and both curves avoid Kodaira types II, II*, IV, IV* at
potentially good primes, then `E` and `hessian E` are `3`-Selmer companions over every finite
extension of `K`. -/
theorem prop_3Comps {K : Type 0} [Field K] [NumberField K]
    (E : WeierstrassCurve K) [E.IsElliptic] [(hessian E).IsElliptic] (hc4 : E.c₄ ≠ 0)
    (hthree : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      ((3 : NumberField.RingOfIntegers K) ∈ v.asIdeal) →
      ¬ (E⁄(v.adicCompletion K)).HasPotentialGoodReduction (v.adicCompletionIntegers K))
    (hbad : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      ((E⁄(v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).HasGoodReduction
        (v.adicCompletionIntegers K) ↔
      (((hessian E)⁄(v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).HasGoodReduction
        (v.adicCompletionIntegers K))
    (hpot : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      (E⁄(v.adicCompletion K)).HasPotentialGoodReduction (v.adicCompletionIntegers K) ↔
      ((hessian E)⁄(v.adicCompletion K)).HasPotentialGoodReduction (v.adicCompletionIntegers K))
    (hkod_pg : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      (E⁄(v.adicCompletion K)).HasPotentialGoodReduction (v.adicCompletionIntegers K) →
      ¬ IsForbiddenKodaira ((E⁄(v.adicCompletion K)).reductionSymbol (v.adicCompletionIntegers K)) ∧
      ¬ IsForbiddenKodaira
        (((hessian E)⁄(v.adicCompletion K)).reductionSymbol (v.adicCompletionIntegers K))) :
    AreSelmerCompanionsAllExtensions 3 E (hessian E) :=
  Impl.prop_3Comps E hc4 hthree hbad hpot hkod_pg

/-- **Lemma 4.1 (`lem_kodaira_check`).** For all Table 1 parameters `(q, t) ≠ (12, 0)`,
the curves `E_{q,t}` and `H_{q,t}` avoid Kodaira types II, II*, IV, IV* at the prime `2`. -/
theorem lem_kodaira_check (q t : ℤ) (hq : Table1Condition q t) (hne : (q, t) ≠ (12, 0))
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : (2 : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal) :
    ∃ (_ : (E_qt q t).IsElliptic) (_ : (H_qt q t).IsElliptic),
      ¬ IsForbiddenKodaira
        (((E_qt q t)⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ)) ∧
      ¬ IsForbiddenKodaira
        (((H_qt q t)⁄(v.adicCompletion ℚ)).reductionSymbol (v.adicCompletionIntegers ℚ)) :=
  Impl.lem_kodaira_check q t hq hne v hv

/-- **Theorem 4.2 (`thm_main`).** In every case of Table 1 except `(12, 0)`, the curves `E_{q,t}`
and `H_{q,t}` are `3`-Selmer companions over every number field. -/
theorem thm_main (q t : ℤ) (hq : Table1Condition q t) (hne : (q, t) ≠ (12, 0)) :
    ∃ (_ : (E_qt q t).IsElliptic) (_ : (H_qt q t).IsElliptic),
      AreSelmerCompanionsAllExtensions 3 (E_qt q t) (H_qt q t) :=
  Impl.thm_main q t hq hne

/-- **Lemma 4.6 (`lem_Q_isog`).** If `E` and `H` are elliptic curves over `ℚ` without geometric
complex multiplication and are `ℚbar`-isogenous, then `E` is `ℚ`-isogenous to some quadratic
twist of `H`. -/
theorem lem_Q_isog (E H : WeierstrassCurve ℚ) [E.IsElliptic] [H.IsElliptic]
    (hcm : ¬ E.HasGeometricCM)
    (hisog : Nonempty (TauCeti.Isogeny (E⁄(AlgebraicClosure ℚ)).toAffine
      (H⁄(AlgebraicClosure ℚ)).toAffine)) :
    ∃ (H' : WeierstrassCurve ℚ) (_ : H'.IsElliptic),
      IsQuadraticTwistOf H H' ∧ Nonempty (TauCeti.Isogeny E.toAffine H'.toAffine) :=
  Impl.lem_Q_isog E H hcm hisog

/-- **Proposition 4.5 (`prop_isog`).** For every `q ∈ Table1Q` and `t ∈ ℤ` outside the
six exceptional pairs, `E_{q,t}` and `H_{q,t}` are not `ℚbar`-isogenous. -/
theorem prop_isog (q t : ℤ) (hq : q ∈ Table1Q) (hne : ¬ ExceptionalPair45 q t) :
    ∃ (_ : (E_qt q t).IsElliptic) (_ : (H_qt q t).IsElliptic),
      ¬ Nonempty (TauCeti.Isogeny ((E_qt q t)⁄(AlgebraicClosure ℚ)).toAffine
        ((H_qt q t)⁄(AlgebraicClosure ℚ)).toAffine) :=
  Impl.prop_isog q t hq hne

/-- **Theorem 1.2 (`thm_intro`).** For `(q, t) ∈ ℤ²` satisfying Table 1 outside the five
exceptional pairs, `E_{q,t}` and `H_{q,t}` are non-isogenous `3`-Selmer companions over
every number field. -/
theorem thm_intro (q t : ℤ) (hq : Table1Condition q t) (hne : ¬ ExceptionalPair12 q t) :
    ∃ (_ : (E_qt q t).IsElliptic) (_ : (H_qt q t).IsElliptic),
      AreSelmerCompanionsAllExtensions 3 (E_qt q t) (H_qt q t) ∧
      ¬ Nonempty (TauCeti.Isogeny ((E_qt q t)⁄(AlgebraicClosure ℚ)).toAffine
        ((H_qt q t)⁄(AlgebraicClosure ℚ)).toAffine) :=
  Impl.thm_intro q t hq hne

end SelmerCompanions

end
