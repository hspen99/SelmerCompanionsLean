module

public import SelmerCompanions.Tate.LocalFieldHelpers

import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Valuation
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Classification
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.NodalReduction
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Tate Uniformization and Quadratic Twist Exclusion for Split Multiplicative Curves

Establishes that Tate curves have split multiplicative reduction, proves that no quadratic twist of
a Tate curve can have split multiplicative reduction over a local field of characteristic zero, and
deduces Tate uniformization for split multiplicative curves (over `K`) and curves without potential
good reduction (over an extension of degree at most `2`).
-/

public section

noncomputable section

universe u

open TauCeti
open scoped TauCeti WeierstrassCurve Classical Polynomial ValuativeRel

namespace SelmerCompanions

/-! ## Valuation and Twist-Integrality Helpers -/

section TwistHelpers

/-- An element of `K` whose image in a `ValuativeExtension K L` lies in `𝒪[L]` lies in `𝒪[K]`. -/
theorem mem_integer_of_algebraMap_mem {K L : Type*} [Field K] [ValuativeRel K]
    [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
    {x : K} (hx : algebraMap K L x ∈ 𝒪[L]) : x ∈ 𝒪[K] := by
  rw [Valuation.mem_integer_iff,
    ← ValuativeExtension.valuation_algebraMap_le_one_iff (A := K) (B := L)]
  exact (Valuation.mem_integer_iff (ValuativeRel.valuation L) _).mp hx

/-- Galois automorphisms of a `ValuativeExtension` preserve `𝒪[L]`. -/
theorem algEquiv_mem_integer {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Algebra.IsAlgebraic K L]
    (σ : L ≃ₐ[K] L) {x : L} (hx : x ∈ 𝒪[L]) :
    σ x ∈ 𝒪[L] := by
  rw [Valuation.mem_integer_iff, AlgEquiv.valuation_eq σ x]
  exact (Valuation.mem_integer_iff (ValuativeRel.valuation L) x).mp hx

/-- An integral Weierstrass curve over `𝒪[K]` remains integral after base change to `𝒪[L]`. -/
theorem isIntegral_baseChange {K L : Type*} [Field K] [ValuativeRel K]
    [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
    (W : WeierstrassCurve K) [W.IsIntegral 𝒪[K]] : (W⁄L).IsIntegral 𝒪[L] := by
  refine ⟨(W.integralModel 𝒪[K]).map (algebraMap 𝒪[K] 𝒪[L]), ?_⟩
  have hW : W = (W.integralModel 𝒪[K]).baseChange K :=
    (WeierstrassCurve.baseChange_integralModel_eq 𝒪[K] W).symm
  change W.map (algebraMap K L) =
    ((W.integralModel 𝒪[K]).map (algebraMap 𝒪[K] 𝒪[L])).map (algebraMap 𝒪[L] L)
  conv_lhs => rw [hW]
  ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map,
    ← IsScalarTower.algebraMap_apply 𝒪[K] K L, IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[L] L]

/-- The `c₄` invariant of the integral model commutes with base change along `𝒪[K] → 𝒪[L]`. -/
theorem integralModel_baseChange_c₄_eq {K L : Type*} [Field K] [ValuativeRel K]
    [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
    (W : WeierstrassCurve K) [W.IsIntegral 𝒪[K]] [(W⁄L).IsIntegral 𝒪[L]] :
    ((W⁄L).integralModel 𝒪[L]).c₄ = algebraMap 𝒪[K] 𝒪[L] (W.integralModel 𝒪[K]).c₄ := by
  apply Subtype.ext
  change algebraMap 𝒪[L] L ((W⁄L).integralModel 𝒪[L]).c₄ =
    algebraMap 𝒪[L] L (algebraMap 𝒪[K] 𝒪[L] (W.integralModel 𝒪[K]).c₄)
  rw [WeierstrassCurve.integralModel_c₄_eq 𝒪[L] (W⁄L),
    ← IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[L] L,
    IsScalarTower.algebraMap_apply 𝒪[K] K L, WeierstrassCurve.integralModel_c₄_eq 𝒪[K] W]
  exact WeierstrassCurve.map_c₄ W (algebraMap K L)

/-- Base change of an integral Weierstrass curve with unit `c₄` is minimal over `𝒪[L]`. -/
theorem isMinimal_baseChange_of_isUnit_c₄ {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L]
    (W : WeierstrassCurve K) [W.IsIntegral 𝒪[K]]
    (hc4 : IsUnit (W.integralModel 𝒪[K]).c₄) :
    have : (W⁄L).IsIntegral 𝒪[L] := isIntegral_baseChange (L := L) W
    (W⁄L).IsMinimal 𝒪[L] := by
  have : (W⁄L).IsIntegral 𝒪[L] := isIntegral_baseChange (L := L) W
  have hc4L : IsUnit ((W⁄L).integralModel 𝒪[L]).c₄ := by
    rw [integralModel_baseChange_c₄_eq]
    exact hc4.map (algebraMap 𝒪[K] 𝒪[L])
  apply WeierstrassCurve.isMinimal_of_valuation_c₄_eq_one 𝒪[L] (W⁄L)
  rw [← WeierstrassCurve.integralModel_c₄_eq 𝒪[L] (W⁄L), ← isUnit_integer_iff_valuation_eq_one]
  exact hc4L

/-- An integral Weierstrass curve with `‖c₄‖ = 1` has unit `(W.integralModel 𝒪[K]).c₄`. -/
theorem isUnit_integralModel_c₄_of_norm_eq_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (W : WeierstrassCurve K) [W.IsIntegral 𝒪[K]]
    (hc4 : @norm K (normalizedNormedField K).toNorm W.c₄ = 1) :
    IsUnit (W.integralModel 𝒪[K]).c₄ := by
  rw [← norm_eq_one_iff_isUnit]
  change @norm K (normalizedNormedField K).toNorm
    (algebraMap 𝒪[K] K (W.integralModel 𝒪[K]).c₄) = 1
  rw [WeierstrassCurve.integralModel_c₄_eq]
  exact hc4

end TwistHelpers

/-! ## Tate Curve Reduction and Quadratic Twist Non-Splitness -/

section Uniformization

/-- Any Tate curve `tateCurveAt q hq` is minimal and has split multiplicative reduction. -/
theorem hasSplitMultiplicativeReduction_tateCurveAt {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1) :
    (letI := normalizedNormedField K;
      have := normalizedNormedField_completeSpace K;
      have := normalizedNormedField_isUltrametricDist K;
      (tateCurveAt q hq).IsMinimal 𝒪[K] ∧
        (tateCurveAt q hq).HasSplitMultiplicativeReduction 𝒪[K]) := by
  let := normalizedNormedField K
  have := normalizedNormedField_completeSpace K
  have := normalizedNormedField_isUltrametricDist K
  obtain ⟨hmin, _, hsplit⟩ := tateCurveAt_isMinimal_and_reduction_eq q hq
  exact ⟨hmin, hsplit⟩

/-- Base-change descent of an isomorphism `C₁ • (tateCurveAt q hq).quadraticTwist L = M` to an
integral variable change `B : (E_q⁄L) ≃ (M⁄L)` with explicit formulas for `B.u` and `B.s`. -/
private theorem exists_integral_variableChange_baseChange_tateCurve
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1)
    (M : WeierstrassCurve K) [M.IsMinimal 𝒪[K]] [M.IsElliptic]
    (hM_split : M.HasSplitMultiplicativeReduction 𝒪[K])
    (C₁ : WeierstrassCurve.VariableChange K)
    (hC₁ : letI := normalizedNormedField K
      haveI := normalizedNormedField_completeSpace K
      haveI := normalizedNormedField_isUltrametricDist K
      C₁ • (tateCurveAt q hq).quadraticTwist L = M)
    (θ₀ : L) (hθ₀ : θ₀ ∉ Set.range (algebraMap K L))
    (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1) :
    let := normalizedNormedField K
    have := normalizedNormedField_completeSpace K
    have := normalizedNormedField_isUltrametricDist K
    ∃ (C₂ : WeierstrassCurve.VariableChange K) (B : WeierstrassCurve.VariableChange L),
      C₂ • (tateCurveAt q hq).quadraticTwistOf
        (Algebra.trace K L θ₀) (Algebra.norm K θ₀) = M ∧
      (B.u : L) ∈ 𝒪[L] ∧
      ((B.u⁻¹ : Lˣ) : L) ∈ 𝒪[L] ∧
      B.s ∈ 𝒪[L] ∧
      (B.u : L) = algebraMap K L (C₂.u : K) * (σ θ₀ - θ₀)⁻¹ ∧
      B.s = (σ θ₀ - θ₀)⁻¹ * algebraMap K L C₂.s + θ₀ * (σ θ₀ - θ₀)⁻¹ := by
  let := normalizedNormedField K
  have := normalizedNormedField_completeSpace K
  have := normalizedNormedField_isUltrametricDist K
  let E_q := tateCurveAt q hq
  have : E_q.IsElliptic := isElliptic_tateCurveAt q hq
  obtain ⟨C_tw, hC_tw⟩ := E_q.exists_smul_quadraticTwist_eq hθ₀
  let C₂ := C₁ * C_tw⁻¹
  have hC₂ : C₂ • E_q.quadraticTwistOf (Algebra.trace K L θ₀) (Algebra.norm K θ₀) = M := by
    rw [mul_smul, ← hC_tw, inv_smul_smul, hC₁]
  let C_tn := E_q.quadraticTwistOfTraceNormVariableChange hθ₀ hσ
  have hC_tn := E_q.quadraticTwistOfTraceNormVariableChange_smul_baseChange hθ₀ hσ
  let B := C₂.baseChange L * C_tn⁻¹
  have hB : B • (E_q⁄L) = M⁄L := by
    rw [mul_smul, ← hC_tn, inv_smul_smul]
    change (C₂.map (algebraMap K L)) •
      (E_q.quadraticTwistOf (Algebra.trace K L θ₀) (Algebra.norm K θ₀)).map (algebraMap K L) =
      M.map (algebraMap K L)
    rw [WeierstrassCurve.map_variableChange, hC₂]
  have hEq_min : E_q.IsMinimal 𝒪[K] := (hasSplitMultiplicativeReduction_tateCurveAt q hq).1
  have hEq_c4 : IsUnit (E_q.integralModel 𝒪[K]).c₄ :=
    isUnit_integralModel_c₄_of_norm_eq_one E_q (norm_tateCurveAt_c₄ q hq)
  have hM_c4 : IsUnit (M.integralModel 𝒪[K]).c₄ := by
    have hM_mult := hM_split.toHasMultiplicativeReduction
    rw [WeierstrassCurve.hasMultiplicativeReduction_iff_not_isUnit_integralModel_Δ_and_isUnit_c₄]
      at hM_mult
    exact hM_mult.2
  have : (E_q⁄L).IsIntegral 𝒪[L] := isIntegral_baseChange (L := L) E_q
  have : (M⁄L).IsIntegral 𝒪[L] := isIntegral_baseChange (L := L) M
  have : (E_q⁄L).IsMinimal 𝒪[L] := isMinimal_baseChange_of_isUnit_c₄ (L := L) E_q hEq_c4
  have : (M⁄L).IsMinimal 𝒪[L] := isMinimal_baseChange_of_isUnit_c₄ (L := L) M hM_c4
  have : (E_q⁄L).IsElliptic := isElliptic_baseChange E_q
  obtain ⟨B₀, hB₀, _⟩ :=
    WeierstrassCurve.VariableChange.exists_baseChange_eq_and_smul_integralModel_eq_of_isMinimal_smul
      𝒪[L] B hB
  refine ⟨C₂, B, hC₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hB₀]; exact B₀.u.1.2
  · rw [← hB₀]; exact (B₀.u⁻¹ : 𝒪[L]ˣ).1.2
  · rw [← hB₀]; exact B₀.s.2
  · change ((C₂.baseChange L * C_tn⁻¹).u : L) = _
    rw [WeierstrassCurve.VariableChange.mul_def, WeierstrassCurve.VariableChange.inv_def]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    change algebraMap K L (C₂.u : K) * (C_tn.u : L)⁻¹ = _
    rw [WeierstrassCurve.quadraticTwistOfTraceNormVariableChange_u]
    rfl
  · change (C₂.baseChange L * C_tn⁻¹).s = _
    rw [WeierstrassCurve.VariableChange.mul_def, WeierstrassCurve.VariableChange.inv_def]
    simp only [Units.val_inv_eq_inv_val]
    have hEq_a1_L : (E_q.baseChange L).a₁ = 1 := by
      change algebraMap K L E_q.a₁ = 1; rw [tateCurveAt_a₁ q hq, map_one]
    change (C_tn.u : L)⁻¹ * algebraMap K L C₂.s + (-C_tn.s * (C_tn.u : L)⁻¹) = _
    rw [WeierstrassCurve.quadraticTwistOfTraceNormVariableChange_u,
      WeierstrassCurve.quadraticTwistOfTraceNormVariableChange_s, hEq_a1_L, mul_one]
    simp only [Units.val_mk0, neg_neg]

/-- Construction of an integral twist witness with unit discriminant when `IsUnit (2 : 𝒪[K])`. -/
private theorem exists_unit_discrim_twist_witness_of_isUnit_two
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Algebra.IsQuadraticExtension K L]
    (h2 : IsUnit (2 : 𝒪[K])) {θ₀ : L} {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1)
    (hσdiff : σ (σ θ₀ - θ₀) = -(σ θ₀ - θ₀))
    {C₂ : WeierstrassCurve.VariableChange K} {B : WeierstrassCurve.VariableChange L}
    (hBu_mem : (B.u : L) ∈ 𝒪[L]) (hBu_inv_mem : ((B.u⁻¹ : Lˣ) : L) ∈ 𝒪[L])
    (hBu_eq : (B.u : L) = algebraMap K L (C₂.u : K) * (σ θ₀ - θ₀)⁻¹) :
    ∃ (ω : 𝒪[L]) (t n : 𝒪[K]),
      (ω : L) ∉ Set.range (algebraMap K L) ∧
      (t : K) = Algebra.trace K L (ω : L) ∧
      (n : K) = Algebra.norm K (ω : L) ∧
      IsUnit (t ^ 2 - 4 * n) := by
  let ωL : L := ((B.u⁻¹ : Lˣ) : L)
  have hωL_eq : ωL = algebraMap K L (C₂.u⁻¹ : K) * (σ θ₀ - θ₀) := by
    have hωu : ωL = (B.u : L)⁻¹ := Units.val_inv_eq_inv_val B.u
    rw [hωu, hBu_eq, mul_inv, inv_inv, map_inv₀]
  have hσωL : σ ωL = -ωL := by
    rw [hωL_eq, map_mul, AlgEquiv.commutes, hσdiff]; ring
  have htr0 : Algebra.trace K L ωL = 0 := by
    apply (algebraMap K L).injective
    rw [map_zero, Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K L hσ, hσωL, add_neg_cancel]
  have hnm_eq : algebraMap K L (Algebra.norm K ωL) = -ωL ^ 2 := by
    rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul K L hσ, hσωL]; ring
  have hω_ne : ωL ≠ 0 := Units.ne_zero _
  have hω_notMem : ωL ∉ Set.range (algebraMap K L) := by
    rintro ⟨c, hc⟩
    have hσc : σ ωL = ωL := by rw [← hc, AlgEquiv.commutes]
    rw [hσωL] at hσc
    have h2ω : (2 : L) * ωL = 0 := by linear_combination -hσc
    rcases mul_eq_zero.mp h2ω with h20 | h0
    · exact absurd h20 (by
        rw [show (2 : L) = algebraMap K L (2 : K) from (map_ofNat _ 2).symm]
        exact (map_ne_zero (algebraMap K L)).mpr two_ne_zero)
    · exact hω_ne h0
  have hnm_mem : Algebra.norm K ωL ∈ 𝒪[K] := by
    refine mem_integer_of_algebraMap_mem (L := L) ?_
    rw [hnm_eq]; exact neg_mem (pow_mem hBu_inv_mem 2)
  have hnm_inv_mem : (Algebra.norm K ωL)⁻¹ ∈ 𝒪[K] := by
    refine mem_integer_of_algebraMap_mem (L := L) ?_
    rw [map_inv₀, hnm_eq, ← neg_inv, ← inv_pow]
    have hω_inv : ωL⁻¹ = (B.u : L) := by simp [ωL]
    rw [hω_inv]; exact neg_mem (pow_mem hBu_mem 2)
  have hnm_unit : IsUnit (⟨Algebra.norm K ωL, hnm_mem⟩ : 𝒪[K]) := by
    have hne0 : Algebra.norm K ωL ≠ 0 := by
      intro h0; have := congrArg (algebraMap K L) h0
      rw [map_zero, hnm_eq] at this
      exact hω_ne ((pow_eq_zero_iff two_ne_zero).mp (neg_eq_zero.mp this))
    exact isUnit_iff_exists_inv.mpr ⟨⟨(Algebra.norm K ωL)⁻¹, hnm_inv_mem⟩,
      Subtype.ext (mul_inv_cancel₀ hne0)⟩
  have hunit_disc : IsUnit ((0 : 𝒪[K]) ^ 2 - 4 * ⟨Algebra.norm K ωL, hnm_mem⟩) := by
    have h2sq : IsUnit (4 : 𝒪[K]) := by
      rw [show (4 : 𝒪[K]) = 2 ^ 2 by norm_num]; exact h2.pow 2
    have hmul : IsUnit (-((4 : 𝒪[K]) * ⟨Algebra.norm K ωL, hnm_mem⟩)) := (h2sq.mul hnm_unit).neg
    convert hmul using 1; ring
  exact ⟨⟨ωL, hBu_inv_mem⟩, 0, ⟨Algebra.norm K ωL, hnm_mem⟩, hω_notMem,
    by simp [htr0], rfl, hunit_disc⟩

/-- Construction of an integral twist witness with unit discriminant when `¬ IsUnit (2 : 𝒪[K])`. -/
private theorem exists_unit_discrim_twist_witness_of_not_isUnit_two
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Algebra.IsQuadraticExtension K L]
    (h2 : ¬ IsUnit (2 : 𝒪[K])) {θ₀ : L} {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1)
    (hσdiff : σ (σ θ₀ - θ₀) = -(σ θ₀ - θ₀)) (hdiff_ne : σ θ₀ - θ₀ ≠ 0)
    {C₂ : WeierstrassCurve.VariableChange K} {B : WeierstrassCurve.VariableChange L}
    (hBs_mem : B.s ∈ 𝒪[L])
    (hBs_eq : B.s = (σ θ₀ - θ₀)⁻¹ * algebraMap K L C₂.s + θ₀ * (σ θ₀ - θ₀)⁻¹) :
    ∃ (ω : 𝒪[L]) (t n : 𝒪[K]),
      (ω : L) ∉ Set.range (algebraMap K L) ∧
      (t : K) = Algebra.trace K L (ω : L) ∧
      (n : K) = Algebra.norm K (ω : L) ∧
      IsUnit (t ^ 2 - 4 * n) := by
  have h2m : (2 : 𝒪[K]) ∈ IsLocalRing.maximalIdeal 𝒪[K] :=
    (IsLocalRing.mem_maximalIdeal _).mpr h2
  let ωL : L := B.s
  have hσωL_add : σ ωL + ωL = -1 := by
    have h1 : σ ωL = -(σ θ₀ - θ₀)⁻¹ * algebraMap K L C₂.s - σ θ₀ * (σ θ₀ - θ₀)⁻¹ := by
      dsimp [ωL]
      rw [hBs_eq, map_add, map_mul, map_mul, map_inv₀, hσdiff, inv_neg, AlgEquiv.commutes]
      ring
    have h2eq : ωL = (σ θ₀ - θ₀)⁻¹ * algebraMap K L C₂.s + θ₀ * (σ θ₀ - θ₀)⁻¹ := hBs_eq
    rw [h1, h2eq]
    calc -(σ θ₀ - θ₀)⁻¹ * (algebraMap K L) C₂.s - σ θ₀ * (σ θ₀ - θ₀)⁻¹ +
        ((σ θ₀ - θ₀)⁻¹ * (algebraMap K L) C₂.s + θ₀ * (σ θ₀ - θ₀)⁻¹)
      = -(σ θ₀ - θ₀) * (σ θ₀ - θ₀)⁻¹ := by ring
      _ = -1 := by rw [neg_mul, mul_inv_cancel₀ hdiff_ne]
  have htr_neg1 : Algebra.trace K L ωL = -1 := by
    apply (algebraMap K L).injective
    rw [map_neg, map_one, Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K L hσ,
      add_comm, hσωL_add]
  have hω_notMem : ωL ∉ Set.range (algebraMap K L) := by
    rintro ⟨c, hc⟩
    have hc_mem : c ∈ 𝒪[K] := mem_integer_of_algebraMap_mem (L := L) (by rw [hc]; exact hBs_mem)
    have htrc : (2 : 𝒪[K]) * ⟨c, hc_mem⟩ = -1 := by
      apply Subtype.ext
      have htr_c : Algebra.trace K L (algebraMap K L c) = 2 * c := by
        apply (algebraMap K L).injective
        rw [Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K L hσ,
          AlgEquiv.commutes, map_mul, map_ofNat]; ring
      rw [hc, htr_neg1] at htr_c
      exact htr_c.symm
    have hneg1 : (-1 : 𝒪[K]) ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
      rw [← htrc]; exact Ideal.mul_mem_right _ _ h2m
    have h1m : (1 : 𝒪[K]) ∈ IsLocalRing.maximalIdeal 𝒪[K] := neg_neg (1 : 𝒪[K]) ▸ neg_mem hneg1
    exact (IsLocalRing.mem_maximalIdeal (1 : 𝒪[K])).mp h1m isUnit_one
  have hnm_mem : Algebra.norm K ωL ∈ 𝒪[K] := by
    refine mem_integer_of_algebraMap_mem (L := L) ?_
    rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul K L hσ]
    exact mul_mem hBs_mem (algEquiv_mem_integer σ hBs_mem)
  have h4m : (4 : 𝒪[K]) ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [show (4 : 𝒪[K]) = 2 * 2 by ring]; exact Ideal.mul_mem_right _ _ h2m
  have hdisc_unit : IsUnit ((-1 : 𝒪[K]) ^ 2 - 4 * ⟨Algebra.norm K ωL, hnm_mem⟩) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hm
    have h1 : (1 : 𝒪[K]) ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
      have := Ideal.add_mem _ hm (Ideal.mul_mem_right ⟨Algebra.norm K ωL, hnm_mem⟩ _ h4m)
      simp at this
    exact (IsLocalRing.mem_maximalIdeal (1 : 𝒪[K])).mp h1 isUnit_one
  exact ⟨⟨ωL, hBs_mem⟩, -1, ⟨Algebra.norm K ωL, hnm_mem⟩, hω_notMem,
    by simp [htr_neg1], rfl, hdisc_unit⟩

/-- Given `Q = (tateCurveAt q hq).quadraticTwistOf t n` with integral `t, n`, unit discriminant
`t ^ 2 - 4 * n`, and an isomorphism `D • M = Q` to a split multiplicative curve `M`, find
`t₀ ∈ 𝒪[K]` solving `t₀ ^ 2 - t * t₀ + n ≡ 0 (mod 𝔪)`. -/
private theorem exists_quadraticTwist_residue_root_of_split
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1)
    (M : WeierstrassCurve K) [M.IsMinimal 𝒪[K]] [M.IsElliptic]
    (hM_split : M.HasSplitMultiplicativeReduction 𝒪[K])
    (t n : 𝒪[K]) (hdisc_unit : IsUnit (t ^ 2 - 4 * n))
    (D : WeierstrassCurve.VariableChange K)
    (hD : let := normalizedNormedField K
      have := normalizedNormedField_completeSpace K
      have := normalizedNormedField_isUltrametricDist K
      D • M = (tateCurveAt q hq).quadraticTwistOf (t : K) (n : K)) :
    ∃ t₀ : 𝒪[K], t₀ ^ 2 - t * t₀ + n ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
  let := normalizedNormedField K
  have := normalizedNormedField_completeSpace K
  have := normalizedNormedField_isUltrametricDist K
  let E_q := tateCurveAt q hq
  let Q := E_q.quadraticTwistOf (t : K) (n : K)
  have : E_q.IsMinimal 𝒪[K] := (hasSplitMultiplicativeReduction_tateCurveAt q hq).1
  have : Q.IsIntegral 𝒪[K] := by
    refine isIntegral_of_coeffs_mem Q ?_ ?_ ?_ ?_ ?_
    · rw [WeierstrassCurve.a₁_quadraticTwistOf, tateCurveAt_a₁]; simp
    · rw [WeierstrassCurve.a₂_quadraticTwistOf, tateCurveAt_a₁, tateCurveAt_a₂]; simp
    · rw [WeierstrassCurve.a₃_quadraticTwistOf, tateCurveAt_a₃, mul_zero]; exact zero_mem _
    · rw [WeierstrassCurve.a₄_quadraticTwistOf, tateCurveAt_a₃, mul_zero, sub_zero]
      refine mul_mem (pow_mem (sub_mem (pow_mem t.2 2) (mul_mem (by norm_num) n.2)) 2) ?_
      rw [← norm_le_one_iff_mem_integer, tateCurveAt_a₄]
      exact (norm_tateCurveA₄_le (q : K) hq).trans hq.le
    · rw [WeierstrassCurve.a₆_quadraticTwistOf, tateCurveAt_a₃, zero_pow two_ne_zero,
        mul_zero, sub_zero]
      refine mul_mem (pow_mem (sub_mem (pow_mem t.2 2) (mul_mem (by norm_num) n.2)) 3) ?_
      rw [← norm_le_one_iff_mem_integer, tateCurveAt_a₆]
      exact (norm_tateCurveA₆ (q : K) hq).le.trans hq.le
  have hQ_c4_unit : IsUnit (Q.integralModel 𝒪[K]).c₄ := by
    have hdisc_c4 :
        (Q.integralModel 𝒪[K]).c₄ = (t ^ 2 - 4 * n) ^ 2 * (E_q.integralModel 𝒪[K]).c₄ := by
      apply Subtype.ext
      change algebraMap 𝒪[K] K (Q.integralModel 𝒪[K]).c₄ =
        (t.1 ^ 2 - 4 * n.1) ^ 2 * algebraMap 𝒪[K] K (E_q.integralModel 𝒪[K]).c₄
      rw [WeierstrassCurve.integralModel_c₄_eq, WeierstrassCurve.integralModel_c₄_eq]
      exact WeierstrassCurve.c₄_quadraticTwistOf E_q t.1 n.1
    rw [hdisc_c4]
    exact (hdisc_unit.pow 2).mul
      (isUnit_integralModel_c₄_of_norm_eq_one E_q (norm_tateCurveAt_c₄ q hq))
  have : Q.IsMinimal 𝒪[K] := by
    apply WeierstrassCurve.isMinimal_of_valuation_c₄_eq_one 𝒪[K] Q
    rw [← WeierstrassCurve.integralModel_c₄_eq 𝒪[K] Q, ← isUnit_integer_iff_valuation_eq_one]
    exact hQ_c4_unit
  have hQ_split : Q.HasSplitMultiplicativeReduction 𝒪[K] :=
    WeierstrassCurve.HasSplitMultiplicativeReduction.of_isMinimal_smul 𝒪[K] D hD hM_split
  have hdisc_le : ‖(t : K) ^ 2 - 4 * (n : K)‖ ≤ 1 :=
    (norm_le_one_iff_mem_integer _).mpr (sub_mem (pow_mem t.2 2) (mul_mem (by norm_num) n.2))
  have ha3_m : (Q.integralModel 𝒪[K]).a₃ = 0 := by
    apply Subtype.ext
    change algebraMap 𝒪[K] K (Q.integralModel 𝒪[K]).a₃ = 0
    rw [WeierstrassCurve.integralModel_a₃_eq]
    dsimp [Q]; rw [WeierstrassCurve.a₃_quadraticTwistOf]
    dsimp [E_q]; rw [tateCurveAt_a₃]; ring
  have ha4_m : (Q.integralModel 𝒪[K]).a₄ ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [← norm_lt_one_iff_mem_maximalIdeal]
    change ‖algebraMap 𝒪[K] K (Q.integralModel 𝒪[K]).a₄‖ < 1
    rw [WeierstrassCurve.integralModel_a₄_eq]
    dsimp [Q]; rw [WeierstrassCurve.a₄_quadraticTwistOf, tateCurveAt_a₃, mul_zero, sub_zero,
      norm_mul, norm_pow]
    have ha4_lt : ‖E_q.a₄‖ < 1 := by
      rw [tateCurveAt_a₄]; exact (norm_tateCurveA₄_le (q : K) hq).trans_lt hq
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hdisc_le)
      (norm_nonneg _)).trans_lt (by simpa using ha4_lt)
  have ha6_m : (Q.integralModel 𝒪[K]).a₆ ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [← norm_lt_one_iff_mem_maximalIdeal]
    change ‖algebraMap 𝒪[K] K (Q.integralModel 𝒪[K]).a₆‖ < 1
    rw [WeierstrassCurve.integralModel_a₆_eq]
    dsimp [Q]; rw [WeierstrassCurve.a₆_quadraticTwistOf, tateCurveAt_a₃, zero_pow two_ne_zero,
      mul_zero, sub_zero, norm_mul, norm_pow]
    have ha6_lt : ‖E_q.a₆‖ < 1 := by
      rw [tateCurveAt_a₆, norm_tateCurveA₆ (q : K) hq]; exact hq
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hdisc_le)
      (norm_nonneg _)).trans_lt (by simpa using ha6_lt)
  have hsingQ : (Q.reduction 𝒪[K]).toAffine.IsSingular 0 0 := by
    have hr3 : (Q.reduction 𝒪[K]).a₃ = 0 := by
      change IsLocalRing.residue 𝒪[K] (Q.integralModel 𝒪[K]).a₃ = 0; rw [ha3_m, map_zero]
    have hr4 : (Q.reduction 𝒪[K]).a₄ = 0 := by
      change IsLocalRing.residue 𝒪[K] (Q.integralModel 𝒪[K]).a₄ = 0
      rw [IsLocalRing.residue_eq_zero_iff]; exact ha4_m
    have hr6 : (Q.reduction 𝒪[K]).a₆ = 0 := by
      change IsLocalRing.residue 𝒪[K] (Q.integralModel 𝒪[K]).a₆ = 0
      rw [IsLocalRing.residue_eq_zero_iff]; exact ha6_m
    rw [WeierstrassCurve.Affine.isSingular_iff]
    refine ⟨?_, ?_, ?_⟩ <;> simp [WeierstrassCurve.Affine.Equation, hr3, hr4, hr6]
  rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff_reduction_b₂_ne_zero_and_splits 𝒪[K]
    hsingQ] at hQ_split
  have hsplitQ : (Polynomial.X ^ 2 + Polynomial.C (Q.reduction 𝒪[K]).a₁ * Polynomial.X -
      Polynomial.C (Q.reduction 𝒪[K]).a₂).Splits := hQ_split.2
  have hdeg2 : (Polynomial.X ^ 2 + Polynomial.C (Q.reduction 𝒪[K]).a₁ * Polynomial.X -
      Polynomial.C (Q.reduction 𝒪[K]).a₂).natDegree = 2 := by compute_degree!
  have hp_deg0 : (Polynomial.X ^ 2 + Polynomial.C (Q.reduction 𝒪[K]).a₁ * Polynomial.X -
      Polynomial.C (Q.reduction 𝒪[K]).a₂).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree
      (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [hdeg2]; norm_num)), hdeg2]
    norm_num
  obtain ⟨z, hz⟩ := Polynomial.Splits.exists_eval_eq_zero hsplitQ hp_deg0
  have ha1_Q : (Q.reduction 𝒪[K]).a₁ = IsLocalRing.residue 𝒪[K] t := by
    change IsLocalRing.residue 𝒪[K] (Q.integralModel 𝒪[K]).a₁ = _
    congr 1; apply Subtype.ext; change algebraMap 𝒪[K] K (Q.integralModel 𝒪[K]).a₁ = t.1
    rw [WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.a₁_quadraticTwistOf,
      tateCurveAt_a₁, mul_one]
  have ha2_Q : (Q.reduction 𝒪[K]).a₂ = IsLocalRing.residue 𝒪[K] (-n) := by
    change IsLocalRing.residue 𝒪[K] (Q.integralModel 𝒪[K]).a₂ = _
    congr 1; apply Subtype.ext; change algebraMap 𝒪[K] K (Q.integralModel 𝒪[K]).a₂ = (-n).1
    rw [WeierstrassCurve.integralModel_a₂_eq, WeierstrassCurve.a₂_quadraticTwistOf,
      tateCurveAt_a₁, tateCurveAt_a₂]; simp
  obtain ⟨t₀, ht₀⟩ := IsLocalRing.residue_surjective (-z)
  refine ⟨t₀, ?_⟩
  rw [← IsLocalRing.residue_eq_zero_iff]
  simp only [map_add, map_sub, map_pow, map_mul, ht₀]
  rw [ha1_Q, ha2_Q, map_neg] at hz
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] at hz
  linear_combination hz

/-- A quadratic twist of a Tate curve by a proper quadratic extension cannot be isomorphic to a
minimal curve with split multiplicative reduction. -/
theorem not_hasSplitMultiplicative_of_quadraticTwist_tateCurve
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1)
    (M : WeierstrassCurve K) [M.IsMinimal 𝒪[K]] [M.IsElliptic]
    (hM_split : M.HasSplitMultiplicativeReduction 𝒪[K])
    (C₁ : WeierstrassCurve.VariableChange K)
    (hC₁ : letI := normalizedNormedField K
      haveI := normalizedNormedField_completeSpace K
      haveI := normalizedNormedField_isUltrametricDist K
      C₁ • (tateCurveAt q hq).quadraticTwist L = M) : False := by
  let := normalizedNormedField K
  have := normalizedNormedField_completeSpace K
  have := normalizedNormedField_isUltrametricDist K
  obtain ⟨θ₀, hθ₀⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap K L
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K L
  obtain ⟨C₂, B, _, hBu_mem, hBu_inv_mem, hBs_mem, hBu_eq, hBs_eq⟩ :=
    exists_integral_variableChange_baseChange_tateCurve q hq M hM_split C₁ hC₁ θ₀ hθ₀ σ hσ
  have hσσ : σ * σ = 1 := Algebra.IsQuadraticExtension.algEquiv_mul_self K L σ
  have hσθ : σ (σ θ₀) = θ₀ := by
    change (σ * σ) θ₀ = (1 : Gal(L/K)) θ₀; rw [hσσ]
  have hσdiff : σ (σ θ₀ - θ₀) = -(σ θ₀ - θ₀) := by rw [map_sub, hσθ]; ring
  have hdiff_ne : σ θ₀ - θ₀ ≠ 0 := Algebra.IsQuadraticExtension.apply_sub_self_ne_zero K L hσ hθ₀
  have hω_exists : ∃ (ω : 𝒪[L]) (t n : 𝒪[K]),
      (ω : L) ∉ Set.range (algebraMap K L) ∧
      (t : K) = Algebra.trace K L (ω : L) ∧
      (n : K) = Algebra.norm K (ω : L) ∧
      IsUnit (t ^ 2 - 4 * n) := by
    by_cases h2 : IsUnit (2 : 𝒪[K])
    · exact exists_unit_discrim_twist_witness_of_isUnit_two h2 hσ hσdiff hBu_mem hBu_inv_mem hBu_eq
    · exact exists_unit_discrim_twist_witness_of_not_isUnit_two h2 hσ hσdiff hdiff_ne hBs_mem hBs_eq
  rcases hω_exists with ⟨ω, t, n, hω_notMem, ht, hn, hdisc_unit⟩
  obtain ⟨C_twω, hC_twω⟩ := (tateCurveAt q hq).exists_smul_quadraticTwist_eq hω_notMem
  rw [← ht, ← hn] at hC_twω
  have hD : (C_twω * C₁⁻¹) • M = (tateCurveAt q hq).quadraticTwistOf (t : K) (n : K) := by
    rw [mul_smul]
    change C_twω • (C₁⁻¹ • M) = _
    rw [← hC₁, inv_smul_smul, hC_twω]
  obtain ⟨t₀, hmem_max⟩ :=
    exists_quadraticTwist_residue_root_of_split q hq M hM_split t n hdisc_unit (C_twω * C₁⁻¹) hD
  have hsq_ω : (ω : L) ^ 2 + algebraMap 𝒪[K] L (-t) * (ω : L) + algebraMap 𝒪[K] L n = 0 := by
    have hq_poly := Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero K (ω : L)
    rw [Algebra.smul_def, ← ht, ← hn] at hq_poly
    rw [map_neg,
      show algebraMap 𝒪[K] L t = algebraMap K L (t : K) from
        IsScalarTower.algebraMap_apply 𝒪[K] K L t,
      show algebraMap 𝒪[K] L n = algebraMap K L (n : K) from
        IsScalarTower.algebraMap_apply 𝒪[K] K L n]
    linear_combination hq_poly
  obtain ⟨r, hr⟩ := HenselianRing.mem_range_algebraMap_of_isUnit_discrim
    (R := 𝒪[K]) (S := L) (I := IsLocalRing.maximalIdeal 𝒪[K]) (b := -t) (c := n) (t := t₀)
    (by simpa using hdisc_unit) (by simpa [sub_eq_add_neg, neg_mul] using hmem_max) hsq_ω
  rw [IsScalarTower.algebraMap_apply 𝒪[K] K L r] at hr
  exact hω_notMem ⟨(r : K), hr⟩

/-- An elliptic curve `W` without potential good reduction over a local field `K` of characteristic
zero becomes isomorphic to a Tate curve over a finite intermediate extension `F / K` of degree at
most `2`. -/
theorem exists_finiteIntermediateField_tateCurve_iso_of_not_hasPotentialGoodReduction
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] (hW : ¬ W.HasPotentialGoodReduction 𝒪[K]) :
    ∃ (F : IntermediateField K (SeparableClosure K)) (_ : Module.Finite K F),
      letI := finiteIntermediateFieldValuativeRel K (SeparableClosure K) F
      letI := finiteIntermediateFieldTopology K (SeparableClosure K) F
      haveI := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) F
      ∃ (q : Fˣ) (hq : @norm F (normalizedNormedField F).toNorm q < 1)
        (C : WeierstrassCurve.VariableChange F),
        letI := normalizedNormedField F
        haveI := normalizedNormedField_completeSpace F
        haveI := normalizedNormedField_isUltrametricDist F
        Module.finrank K F ≤ 2 ∧
        C • tateCurveAt q hq = W⁄F := by
  let := normalizedNormedField K
  have := normalizedNormedField_completeSpace K
  have := normalizedNormedField_isUltrametricDist K
  obtain ⟨qK, hqK, hcases⟩ := exists_tateCurveAt_smul_or_quadraticTwist W hW
  have : (tateCurveAt qK hqK).IsElliptic := isElliptic_tateCurveAt qK hqK
  rcases hcases with ⟨C₀, hC₀⟩ | ⟨L, _, _, _, C₀, hC₀⟩
  · refine ⟨⊥, inferInstance, ?_⟩
    let := finiteIntermediateFieldValuativeRel K (SeparableClosure K) ⊥
    let := finiteIntermediateFieldTopology K (SeparableClosure K) ⊥
    have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) ⊥
    have : ValuativeExtension K (⊥ : IntermediateField K (SeparableClosure K)) :=
      finiteIntermediateField_valuativeExtension K (SeparableClosure K) ⊥
    let q := Units.map (algebraMap K (⊥ : IntermediateField K (SeparableClosure K))).toMonoidHom qK
    have hq_lt : @norm (⊥ : IntermediateField K (SeparableClosure K))
        (normalizedNormedField _).toNorm q < 1 := by
      rw [norm_lt_one_iff_val_lt_one]
      change ValuativeRel.valuation (⊥ : IntermediateField K (SeparableClosure K))
        (algebraMap K _ (qK : K)) < 1
      rw [ValuativeExtension.valuation_algebraMap_lt_one_iff, ← norm_lt_one_iff_val_lt_one]
      exact hqK
    have hmap := map_tateCurveAt_algebraMap (K := K)
      (L := (⊥ : IntermediateField K (SeparableClosure K))) qK hqK hq_lt
    let := normalizedNormedField (⊥ : IntermediateField K (SeparableClosure K))
    have := normalizedNormedField_completeSpace (⊥ : IntermediateField K (SeparableClosure K))
    have := normalizedNormedField_isUltrametricDist (⊥ : IntermediateField K (SeparableClosure K))
    refine ⟨q, hq_lt, C₀.baseChange _, ?_, ?_⟩
    · rw [IntermediateField.finrank_bot]; omega
    · rw [← hmap]
      change (C₀.map (algebraMap K _)) • ((tateCurveAt qK hqK).map (algebraMap K _)) =
        W.map (algebraMap K _)
      rw [WeierstrassCurve.map_variableChange, hC₀]
  · refine ⟨L, inferInstance, ?_⟩
    let := finiteIntermediateFieldValuativeRel K (SeparableClosure K) L
    let := finiteIntermediateFieldTopology K (SeparableClosure K) L
    have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) L
    have : ValuativeExtension K L :=
      finiteIntermediateField_valuativeExtension K (SeparableClosure K) L
    let q := Units.map (algebraMap K L).toMonoidHom qK
    have hq_lt : @norm L (normalizedNormedField L).toNorm q < 1 := by
      rw [norm_lt_one_iff_val_lt_one]
      change ValuativeRel.valuation L (algebraMap K L (qK : K)) < 1
      rw [ValuativeExtension.valuation_algebraMap_lt_one_iff, ← norm_lt_one_iff_val_lt_one]
      exact hqK
    have hmap := map_tateCurveAt_algebraMap (K := K) (L := L) qK hqK hq_lt
    let := normalizedNormedField L
    have := normalizedNormedField_completeSpace L
    have := normalizedNormedField_isUltrametricDist L
    obtain ⟨θ, hθ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap K L
    obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K L
    obtain ⟨C_tw, hC_tw⟩ := (tateCurveAt qK hqK).exists_smul_quadraticTwist_eq hθ
    let C_tn := (tateCurveAt qK hqK).quadraticTwistOfTraceNormVariableChange hθ hσ
    have hC_tn := (tateCurveAt qK hqK).quadraticTwistOfTraceNormVariableChange_smul_baseChange
      hθ hσ
    refine ⟨q, hq_lt, (C₀ * C_tw⁻¹).baseChange L * C_tn⁻¹, ?_, ?_⟩
    · rw [Algebra.IsQuadraticExtension.finrank_eq_two K L]
    · rw [← hmap, mul_smul]
      change (C₀ * C_tw⁻¹).baseChange L • (C_tn⁻¹ • (tateCurveAt qK hqK).baseChange L) = W⁄L
      rw [← hC_tn, inv_smul_smul]
      change ((C₀ * C_tw⁻¹).map (algebraMap K L)) •
        ((tateCurveAt qK hqK).quadraticTwistOf (Algebra.trace K L θ) (Algebra.norm K θ)).map
          (algebraMap K L) = W.map (algebraMap K L)
      rw [WeierstrassCurve.map_variableChange, mul_smul, ← hC_tw, inv_smul_smul, hC₀]

/-- **Split multiplicative Tate uniformization.** If the minimal model of `W` has split
multiplicative reduction over `𝒪[K]`, then `W` itself is isomorphic over `K` to a Tate curve. -/
theorem exists_tateCurve_iso_of_hasSplitMultiplicativeReduction
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : (W.minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K]) :
    ∃ (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1)
      (C : WeierstrassCurve.VariableChange K),
      (letI := normalizedNormedField K;
        have := normalizedNormedField_completeSpace K;
        have := normalizedNormedField_isUltrametricDist K;
        C • tateCurveAt q hq = W) := by
  let := normalizedNormedField K
  have := normalizedNormedField_completeSpace K
  have := normalizedNormedField_isUltrametricDist K
  have hnot_pg : ¬ (W.minimal 𝒪[K]).HasPotentialGoodReduction 𝒪[K] :=
    hW.toHasMultiplicativeReduction.not_hasPotentialGoodReduction
  have hW_npg : ¬ W.HasPotentialGoodReduction 𝒪[K] :=
    mt (hasPotentialGoodReduction_minimal_iff W).mpr hnot_pg
  obtain ⟨q, hq, hcases⟩ := exists_tateCurveAt_smul_or_quadraticTwist W hW_npg
  have : (tateCurveAt q hq).IsElliptic := isElliptic_tateCurveAt q hq
  rcases hcases with ⟨C₀, hC₀⟩ | ⟨L, _, _, _, C₀, hC₀⟩
  · exact ⟨q, hq, C₀, hC₀⟩
  · exfalso
    let := finiteIntermediateFieldValuativeRel K (SeparableClosure K) L
    let := finiteIntermediateFieldTopology K (SeparableClosure K) L
    have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) L
    have : ValuativeExtension K L :=
      finiteIntermediateField_valuativeExtension K (SeparableClosure K) L
    obtain ⟨C_min, hC_min⟩ := W.exists_smul_eq_minimal 𝒪[K]
    have hsm : (C_min * C₀) • (tateCurveAt q hq).quadraticTwist L = W.minimal 𝒪[K] := by
      rw [mul_smul, hC₀, hC_min]
    exact not_hasSplitMultiplicative_of_quadraticTwist_tateCurve (L := L) q hq (W.minimal 𝒪[K])
      hW (C_min * C₀) hsm

end Uniformization

end SelmerCompanions

end
