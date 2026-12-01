module

public import SelmerCompanions.Tate.LemMult
public import SelmerCompanions.Tate.PropCanon

import SelmerCompanions.Tate.KodairaNonGood
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Terminal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Local–Global 3-Selmer Companion Criterion (`prop_3Comps`)

This file re-exports the local Tate/Hessian results (`SelmerCompanions.Tate.LemMult`,
`SelmerCompanions.Tate.PropCanon`) and proves Proposition 3.8 (`prop_3Comps_of_smul` and
`Impl.prop_3Comps`), bridging adic completion valuation rings `v.adicCompletionIntegers K` with
`𝒪[v.adicCompletion K]` and invoking Axiom 1 (`mazurRubin_three_selmer_companions`).
-/

public section

noncomputable section

open TauCeti
open scoped NumberField WeierstrassCurve Classical ValuativeRel

namespace SelmerCompanions

section Prop3Comps

private theorem hasPotentialGoodReduction_adicCompletionIntegers_iff {K : Type 0}
    [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    [Finite ((NumberField.RingOfIntegers K) ⧸ v.asIdeal)]
    (W : WeierstrassCurve (v.adicCompletion K)) [W.IsElliptic] :
    W.HasPotentialGoodReduction (v.adicCompletionIntegers K) ↔
      W.HasPotentialGoodReduction 𝒪[v.adicCompletion K] := by
  rw [WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j,
    WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j]
  let e : 𝒪[v.adicCompletion K] ≃+* v.adicCompletionIntegers K :=
    v.integerEquivAdicCompletionIntegers (K := K)
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, ?_⟩
    change ((e.symm y : 𝒪[v.adicCompletion K]) : v.adicCompletion K) = W.j
    rw [v.coe_integerEquivAdicCompletionIntegers_symm (K := K) y]
    exact hy
  · rintro ⟨y, hy⟩
    refine ⟨e y, ?_⟩
    change ((e y : v.adicCompletionIntegers K) : v.adicCompletion K) = W.j
    rw [v.coe_integerEquivAdicCompletionIntegers (K := K) y]
    exact hy

private theorem reductionSymbol_adicCompletionIntegers_eq {K : Type 0}
    [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    [Finite ((NumberField.RingOfIntegers K) ⧸ v.asIdeal)]
    (W : WeierstrassCurve (v.adicCompletion K)) [W.IsElliptic] :
    W.reductionSymbol (v.adicCompletionIntegers K) =
      W.reductionSymbol 𝒪[v.adicCompletion K] := by
  have _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  have _ : PerfectField (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    inferInstance
  have _ : PerfectField (IsLocalRing.ResidueField 𝒪[v.adicCompletion K]) :=
    inferInstance
  obtain ⟨W', D, ϖ, -, hD, hϖ, hterm⟩ :=
    W.exists_isTateTerminal_reductionSymbol (v.adicCompletionIntegers K)
  let e : v.adicCompletionIntegers K ≃+* 𝒪[v.adicCompletion K] :=
    (v.integerEquivAdicCompletionIntegers (K := K)).symm
  have hcomp : (algebraMap 𝒪[v.adicCompletion K] (v.adicCompletion K)).comp e.toRingHom =
      algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) := by
    apply RingHom.ext
    intro x
    change ((e x : 𝒪[v.adicCompletion K]) : v.adicCompletion K) = (x : v.adicCompletion K)
    exact v.coe_integerEquivAdicCompletionIntegers_symm (K := K) x
  have hD' : D • W = (W'.map e.toRingHom).baseChange (v.adicCompletion K) := by
    change D • W = (W'.map e.toRingHom).map (algebraMap 𝒪[v.adicCompletion K] (v.adicCompletion K))
    rw [WeierstrassCurve.map_map, hcomp]
    exact hD
  have hϖ' : Irreducible (e ϖ) := hϖ.map e
  have hf : ∀ (n : ℕ) (x : v.adicCompletionIntegers K), e ϖ ^ n ∣ e x ↔ ϖ ^ n ∣ x :=
    fun n x => by rw [← map_pow]; exact map_dvd_iff e
  have hterm' : (W'.map e.toRingHom).IsTateTerminal (e ϖ)
      (W.reductionSymbol (v.adicCompletionIntegers K)) :=
    (WeierstrassCurve.isTateTerminal_map_iff e.toRingHom hf).mpr hterm
  exact (WeierstrassCurve.reductionSymbol_eq_of_isTateTerminal D hD' hϖ' hterm').symm

/-- Generalized Proposition 3.8 allowing any `H` variable-change isomorphic to `hessian E`. -/
theorem prop_3Comps_of_smul {K : Type 0} [Field K] [NumberField K]
    (E H : WeierstrassCurve K) [E.IsElliptic] [H.IsElliptic] (hc4 : E.c₄ ≠ 0)
    (C : WeierstrassCurve.VariableChange K) (hCH : C • H = hessian E)
    (hthree : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      ((3 : NumberField.RingOfIntegers K) ∈ v.asIdeal) →
      ¬ (E⁄(v.adicCompletion K)).HasPotentialGoodReduction (v.adicCompletionIntegers K))
    (hpot : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      (E⁄(v.adicCompletion K)).HasPotentialGoodReduction (v.adicCompletionIntegers K) ↔
      (H⁄(v.adicCompletion K)).HasPotentialGoodReduction (v.adicCompletionIntegers K))
    (hkod_pg : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      (E⁄(v.adicCompletion K)).HasPotentialGoodReduction (v.adicCompletionIntegers K) →
      ¬ IsForbiddenKodaira ((E⁄(v.adicCompletion K)).reductionSymbol (v.adicCompletionIntegers K)) ∧
      ¬ IsForbiddenKodaira
        ((H⁄(v.adicCompletion K)).reductionSymbol (v.adicCompletionIntegers K))) :
    AreSelmerCompanionsAllExtensions 3 E H := by
  obtain ⟨hEllH, α₀, hα₀_gal, hα₀_map⟩ := Impl.prop_tors_isom E hc4
  let _ := hEllH
  let eC : (hessian E).TorsionCoeff 3 ≃+ H.TorsionCoeff 3 :=
    variableChangeTorsionCoeffEquiv (hessian E) H C⁻¹ (inv_smul_eq_iff.mpr hCH.symm) 3
  let α : E.TorsionCoeff 3 ≃+ H.TorsionCoeff 3 := α₀.trans eC
  have hgal : ∀ (g : AbsoluteGaloisGroup K) (P : E.TorsionCoeff 3),
      α (g • P) = g • α P := by
    intro g P
    dsimp only [α, AddEquiv.trans_apply]
    rw [hα₀_gal, variableChangeTorsionCoeffEquiv_gal]
  have hnot_pg_pair :
      ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
        ¬ (E⁄(v.adicCompletion K)).HasPotentialGoodReduction (v.adicCompletionIntegers K) →
        have _ : Finite ((NumberField.RingOfIntegers K) ⧸ v.asIdeal) := inferInstance
        CharZero (v.adicCompletion K) ∧
        ¬ (E⁄(v.adicCompletion K)).HasPotentialGoodReduction 𝒪[v.adicCompletion K] ∧
        ¬ (H⁄(v.adicCompletion K)).HasPotentialGoodReduction 𝒪[v.adicCompletion K] := by
    intro v hE_not_pg
    have _ : Finite ((NumberField.RingOfIntegers K) ⧸ v.asIdeal) := inferInstance
    refine ⟨charZero_of_injective_algebraMap K (v.adicCompletion K), ?_, ?_⟩
    · rwa [← hasPotentialGoodReduction_adicCompletionIntegers_iff v]
    · rw [← hasPotentialGoodReduction_adicCompletionIntegers_iff v, ← hpot v]
      exact hE_not_pg
  have hcanon : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      ¬ (E⁄(v.adicCompletion K)).HasPotentialGoodReduction (v.adicCompletionIntegers K) →
      ∀ P : E.TorsionCoeff 3,
        InCanonicalSubgroup (E⁄(v.adicCompletion K)) 3
          (E.torsionCoeffBaseChange (IsSepClosed.lift : SeparableClosure K →ₐ[K]
            SeparableClosure (v.adicCompletion K)) 3 P) ↔
        InCanonicalSubgroup (H⁄(v.adicCompletion K)) 3
          (H.torsionCoeffBaseChange (IsSepClosed.lift : SeparableClosure K →ₐ[K]
            SeparableClosure (v.adicCompletion K)) 3 (α P)) := by
    intro v hE_not_pg P
    have _ : Finite ((NumberField.RingOfIntegers K) ⧸ v.asIdeal) := inferInstance
    obtain ⟨hCharKv, hE_pg', hH_pg'⟩ := hnot_pg_pair v hE_not_pg
    have hCH_v : (C⁻¹).baseChange (v.adicCompletion K) • ((hessian E)⁄(v.adicCompletion K)) =
        H⁄(v.adicCompletion K) := by
      change (C⁻¹).map (algebraMap K (v.adicCompletion K)) •
          (hessian E).map (algebraMap K (v.adicCompletion K)) =
        H.map (algebraMap K (v.adicCompletion K))
      rw [WeierstrassCurve.map_variableChange, inv_smul_eq_iff.mpr hCH.symm]
    have hhess_pg' : ¬ (hessian (E⁄(v.adicCompletion K))).HasPotentialGoodReduction
        𝒪[v.adicCompletion K] := by
      rw [hessian_baseChange,
        ← WeierstrassCurve.hasPotentialGoodReduction_smul (R := 𝒪[v.adicCompletion K])
          ((C⁻¹).baseChange (v.adicCompletion K)) ((hessian E)⁄(v.adicCompletion K)),
        hCH_v]
      exact hH_pg'
    have _ : (hessian (E⁄(v.adicCompletion K))).IsElliptic := by
      rw [hessian_baseChange]; infer_instance
    let τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K) := IsSepClosed.lift
    let eE_v := AddEquiv.ofBijective (E.torsionCoeffBaseChange τ 3)
      (torsionCoeffBaseChange_bijective_three E τ)
    let eH_v := (AddEquiv.ofBijective ((hessian E).torsionCoeffBaseChange τ 3)
      (torsionCoeffBaseChange_bijective_three (hessian E) τ)).trans
      (AddEquiv.cast (M := fun V : WeierstrassCurve (v.adicCompletion K) => V.TorsionCoeff 3)
        (hessian_baseChange E).symm)
    let α_v : (E⁄(v.adicCompletion K)).TorsionCoeff 3 ≃+
        (hessian (E⁄(v.adicCompletion K))).TorsionCoeff 3 := eE_v.symm.trans (α₀.trans eH_v)
    have hα_v : IsHessianTorsionMap (E⁄(v.adicCompletion K)) α_v :=
      isHessianTorsionMap_baseChange E τ hα₀_map
    have hcan_v := Impl.prop_canon (E⁄(v.adicCompletion K)) hE_pg' hhess_pg' α_v hα_v
      (E.torsionCoeffBaseChange τ 3 P)
    have hα_v_eq : α_v (E.torsionCoeffBaseChange τ 3 P) =
        AddEquiv.cast (M := fun V : WeierstrassCurve (v.adicCompletion K) => V.TorsionCoeff 3)
          (hessian_baseChange E).symm ((hessian E).torsionCoeffBaseChange τ 3 (α₀ P)) := by
      dsimp only [α_v, eH_v, AddEquiv.trans_apply]
      rw [show E.torsionCoeffBaseChange τ 3 P = eE_v P from rfl, eE_v.symm_apply_apply]
      rfl
    have hbase_smul : H.torsionCoeffBaseChange τ 3 (α P) =
        variableChangeTorsionCoeffEquiv ((hessian E)⁄(v.adicCompletion K))
          (H⁄(v.adicCompletion K)) ((C⁻¹).baseChange (v.adicCompletion K)) hCH_v 3
          ((hessian E).torsionCoeffBaseChange τ 3 (α₀ P)) := by
      dsimp only [α, AddEquiv.trans_apply, eC]
      exact variableChangeTorsionCoeffEquiv_baseChange (hessian E) H C⁻¹
        (inv_smul_eq_iff.mpr hCH.symm) τ 3 (α₀ P)
    rw [hcan_v, hα_v_eq, ← inCanonicalSubgroup_cast (hessian_baseChange E).symm 3, hbase_smul]
    exact inCanonicalSubgroup_of_smul ((C⁻¹).baseChange (v.adicCompletion K)) hCH_v 3
      ((hessian E).torsionCoeffBaseChange τ 3 (α₀ P))
  have hkod : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      ¬ IsForbiddenKodaira
        ((E⁄(v.adicCompletion K)).reductionSymbol (v.adicCompletionIntegers K)) ∧
      ¬ IsForbiddenKodaira
        ((H⁄(v.adicCompletion K)).reductionSymbol (v.adicCompletionIntegers K)) := by
    intro v
    by_cases hpg : (E⁄(v.adicCompletion K)).HasPotentialGoodReduction (v.adicCompletionIntegers K)
    · exact hkod_pg v hpg
    · have _ : Finite ((NumberField.RingOfIntegers K) ⧸ v.asIdeal) := inferInstance
      obtain ⟨hCharKv, hE_pg', hH_pg'⟩ := hnot_pg_pair v hpg
      refine ⟨?_, ?_⟩
      · rw [reductionSymbol_adicCompletionIntegers_eq v]
        exact not_isForbiddenKodaira_of_not_hasPotentialGoodReduction
          (E⁄(v.adicCompletion K)) hE_pg'
      · rw [reductionSymbol_adicCompletionIntegers_eq v]
        exact not_isForbiddenKodaira_of_not_hasPotentialGoodReduction
          (H⁄(v.adicCompletion K)) hH_pg'
  exact mazurRubin_three_selmer_companions E H α hgal hpot hthree hcanon hkod

namespace Impl

/-- **Proposition 3.8 (`prop_3Comps`).** Over a number field `K`, if `E.c₄ ≠ 0`, `E` has
potentially multiplicative reduction at all primes above `3`, the same bad and potentially
multiplicative primes as `hessian E`, and both curves avoid Kodaira types II, II*, IV, IV* at
potentially good primes, then `E` and `hessian E` are `3`-Selmer companions over every finite
extension of `K`. Note: the `_hbad` hypothesis is kept to match the paper's statement
(`Challenge.lean`), and is not needed in the proof because `mazurRubin_three_selmer_companions`
as formalized does not require it. -/
theorem prop_3Comps {K : Type 0} [Field K] [NumberField K]
    (E : WeierstrassCurve K) [E.IsElliptic] [(hessian E).IsElliptic] (hc4 : E.c₄ ≠ 0)
    (hthree : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      ((3 : NumberField.RingOfIntegers K) ∈ v.asIdeal) →
      ¬ (E⁄(v.adicCompletion K)).HasPotentialGoodReduction (v.adicCompletionIntegers K))
    -- Kept to match the paper's statement (`Challenge.lean`); not needed because `mazurRubin_three_selmer_companions` does not require it.
    (_hbad : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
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
  prop_3Comps_of_smul E (hessian E) hc4 1 (one_smul _ _) hthree hpot hkod_pg

end Impl

end Prop3Comps

end SelmerCompanions

end
