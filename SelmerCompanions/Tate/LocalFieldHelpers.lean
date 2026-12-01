module

public import SelmerCompanions.Defs
public import SelmerCompanions.Hessian
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Parameter
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import TauCeti.NumberTheory.LocalField.Unramified.Basic

import Mathlib.Analysis.Normed.Ring.Ultra
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.LocalDiscriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Valuation
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Classification
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Terminal
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.NodalReduction
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.InfiniteSum.IntegralCoefficients
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Local Field Valuation, Tate Model, and Hessian Twist Helpers

Shared valuation/norm predicates, integral-model transfer, Hessian quadratic-twist identities,
and Tate curve classification helpers used across `SelmerCompanions.Tate.*`.
-/

public section

noncomputable section

open TauCeti
open scoped TauCeti WeierstrassCurve Classical Polynomial ValuativeRel

namespace SelmerCompanions

/-! ## Valuation, Norm, and Minimal Model Helpers -/

section Helpers

/-- Characterization of `x ∈ 𝒪[K]` via `normalizedNormedField K`. -/
theorem norm_le_one_iff_mem_integer {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : K) :
    @norm K (normalizedNormedField K).toNorm x ≤ 1 ↔ x ∈ 𝒪[K] := by
  let _ := normalizedNormedField K
  change ((normalizedAbsoluteValue K x : NNReal) : ℝ) ≤ 1 ↔ x ∈ 𝒪[K]
  exact_mod_cast (mem_integer_iff_normalizedAbsoluteValue_le_one x).symm

/-- Characterization of `‖x‖ < 1` via `ValuativeRel.valuation`. -/
theorem norm_lt_one_iff_val_lt_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : K) :
    @norm K (normalizedNormedField K).toNorm x < 1 ↔ ValuativeRel.valuation K x < 1 := by
  let _ := normalizedNormedField K
  change ((normalizedAbsoluteValue K x : NNReal) : ℝ) < 1 ↔ ValuativeRel.valuation K x < 1
  exact_mod_cast normalizedAbsoluteValue_lt_one_iff x

/-- Characterization of membership in `maximalIdeal 𝒪[K]` via normalized norm `< 1`. -/
theorem norm_lt_one_iff_mem_maximalIdeal {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : 𝒪[K]) :
    @norm K (normalizedNormedField K).toNorm (x : K) < 1 ↔
      x ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
  rw [norm_lt_one_iff_val_lt_one, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one]

/-- An element of `𝒪[K]` is a unit iff it has normalized norm `1`. -/
theorem norm_eq_one_iff_isUnit {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : 𝒪[K]) :
    @norm K (normalizedNormedField K).toNorm (x : K) = 1 ↔ IsUnit x := by
  have hle : @norm K (normalizedNormedField K).toNorm (x : K) ≤ 1 :=
    (norm_le_one_iff_mem_integer (x : K)).mpr x.2
  rw [le_antisymm_iff]
  simp only [hle, true_and, ← not_lt, norm_lt_one_iff_mem_maximalIdeal,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

/-- An element of `𝒪[K]` is a unit iff its maximal-ideal valuation equals `1`. -/
theorem isUnit_integer_iff_valuation_eq_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : 𝒪[K]) :
    IsUnit x ↔
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal 𝒪[K])
        (algebraMap 𝒪[K] K x) = 1 := by
  have hle :
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal 𝒪[K])
        (algebraMap 𝒪[K] K x) ≤ 1 :=
    IsDedekindDomain.HeightOneSpectrum.valuation_le_one
      (IsDiscreteValuationRing.maximalIdeal 𝒪[K]) x
  rw [le_antisymm_iff]
  simp only [hle, true_and, ← not_lt]
  change IsUnit x ↔ ¬ _
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
  have hasIdeal : (IsDiscreteValuationRing.maximalIdeal 𝒪[K]).asIdeal =
      IsLocalRing.maximalIdeal 𝒪[K] := rfl
  rw [hasIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

/-- A Weierstrass curve whose five coefficients lie in `𝒪[K]` is integral. -/
theorem isIntegral_of_coeffs_mem {K : Type*} [Field K] [ValuativeRel K]
    (W : WeierstrassCurve K) (h₁ : W.a₁ ∈ 𝒪[K]) (h₂ : W.a₂ ∈ 𝒪[K]) (h₃ : W.a₃ ∈ 𝒪[K])
    (h₄ : W.a₄ ∈ 𝒪[K]) (h₆ : W.a₆ ∈ 𝒪[K]) : W.IsIntegral 𝒪[K] := by
  refine ⟨⟨⟨W.a₁, h₁⟩, ⟨W.a₂, h₂⟩, ⟨W.a₃, h₃⟩, ⟨W.a₄, h₄⟩, ⟨W.a₆, h₆⟩⟩, ?_⟩
  ext <;> rfl

/-- An integral Weierstrass curve with `‖W.c₄‖ = 1` is minimal. -/
theorem isMinimal_of_isIntegral_of_norm_c₄_eq_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (W : WeierstrassCurve K) [W.IsIntegral 𝒪[K]]
    (hc4 : @norm K (normalizedNormedField K).toNorm W.c₄ = 1) :
    W.IsMinimal 𝒪[K] := by
  apply WeierstrassCurve.isMinimal_of_valuation_c₄_eq_one 𝒪[K] W
  have hc4_mem : W.c₄ ∈ 𝒪[K] := by
    rw [← norm_le_one_iff_mem_integer]; exact hc4.le
  rw [show W.c₄ = algebraMap 𝒪[K] K ⟨W.c₄, hc4_mem⟩ from rfl,
    ← isUnit_integer_iff_valuation_eq_one, ← norm_eq_one_iff_isUnit]
  exact hc4

/-- Norm bound `‖(c : K) * x ^ k‖ < 1` for `c : ℕ` and `‖x‖ < 1` (`k ≠ 0`). -/
theorem norm_natCast_mul_pow_lt_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    (c : ℕ) {k : ℕ} (hk : k ≠ 0) {x : K} (hx : ‖x‖ < 1) :
    ‖(c : K) * x ^ k‖ < 1 := by
  rw [norm_mul, norm_pow]
  have hmul : ‖(c : K)‖ * ‖x‖ ^ k ≤ 1 * ‖x‖ ^ k :=
    mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one K c) (pow_nonneg
      (norm_nonneg _) k)
  exact hmul.trans_lt (by simpa using pow_lt_one₀ (norm_nonneg _) hx hk)

/-- A minimal elliptic curve over `𝒪[K]` with `a₁ = 1`, `a₃ = 0`, `‖a₂‖, ‖a₄‖, ‖a₆‖ < 1`, and
`‖c₄‖ = 1` is integral, minimal, reduces to `⟨1, 0, 0, 0, 0⟩`, and has split multiplicative
reduction. -/
theorem isMinimal_and_reduction_nodal_of_coeffs {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K)
    (ha1 : W.a₁ = 1) (ha2 : @norm K (normalizedNormedField K).toNorm W.a₂ < 1)
    (ha3 : W.a₃ = 0) (ha4 : @norm K (normalizedNormedField K).toNorm W.a₄ < 1)
    (ha6 : @norm K (normalizedNormedField K).toNorm W.a₆ < 1)
    (hc4 : @norm K (normalizedNormedField K).toNorm W.c₄ = 1) :
    ∃ (hmin : W.IsMinimal 𝒪[K]),
      (let _ := hmin; W.reduction 𝒪[K] = ⟨1, 0, 0, 0, 0⟩) ∧
      W.HasSplitMultiplicativeReduction 𝒪[K] := by
  let _ := normalizedNormedField K
  have _ := normalizedNormedField_completeSpace K
  have _ := normalizedNormedField_isUltrametricDist K
  have : W.IsIntegral 𝒪[K] :=
    isIntegral_of_coeffs_mem W (by rw [ha1]; exact one_mem _)
      ((norm_le_one_iff_mem_integer _).mp ha2.le) (by rw [ha3]; exact zero_mem _)
      ((norm_le_one_iff_mem_integer _).mp ha4.le)
      ((norm_le_one_iff_mem_integer _).mp ha6.le)
  have hmin : W.IsMinimal 𝒪[K] := isMinimal_of_isIntegral_of_norm_c₄_eq_one W hc4
  have hres : W.reduction 𝒪[K] = ⟨1, 0, 0, 0, 0⟩ := by
    have h1 : IsLocalRing.residue 𝒪[K] (W.integralModel 𝒪[K]).a₁ = 1 := by
      have : (W.integralModel 𝒪[K]).a₁ = 1 := by
        apply Subtype.ext
        change algebraMap 𝒪[K] K (W.integralModel 𝒪[K]).a₁ = 1
        rw [WeierstrassCurve.integralModel_a₁_eq, ha1]
      rw [this, map_one]
    have h2 : IsLocalRing.residue 𝒪[K] (W.integralModel 𝒪[K]).a₂ = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, ← norm_lt_one_iff_mem_maximalIdeal]
      change ‖algebraMap 𝒪[K] K (W.integralModel 𝒪[K]).a₂‖ < 1
      rw [WeierstrassCurve.integralModel_a₂_eq]; exact ha2
    have h3 : IsLocalRing.residue 𝒪[K] (W.integralModel 𝒪[K]).a₃ = 0 := by
      have : (W.integralModel 𝒪[K]).a₃ = 0 := by
        apply Subtype.ext
        change algebraMap 𝒪[K] K (W.integralModel 𝒪[K]).a₃ = 0
        rw [WeierstrassCurve.integralModel_a₃_eq, ha3]
      rw [this, map_zero]
    have h4 : IsLocalRing.residue 𝒪[K] (W.integralModel 𝒪[K]).a₄ = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, ← norm_lt_one_iff_mem_maximalIdeal]
      change ‖algebraMap 𝒪[K] K (W.integralModel 𝒪[K]).a₄‖ < 1
      rw [WeierstrassCurve.integralModel_a₄_eq]; exact ha4
    have h6 : IsLocalRing.residue 𝒪[K] (W.integralModel 𝒪[K]).a₆ = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, ← norm_lt_one_iff_mem_maximalIdeal]
      change ‖algebraMap 𝒪[K] K (W.integralModel 𝒪[K]).a₆‖ < 1
      rw [WeierstrassCurve.integralModel_a₆_eq]; exact ha6
    ext <;> simp [WeierstrassCurve.reduction, WeierstrassCurve.map, h1, h2, h3, h4, h6]
  have hsing : (W.reduction 𝒪[K]).toAffine.IsSingular 0 0 := by
    rw [hres, WeierstrassCurve.Affine.isSingular_iff]
    refine ⟨?_, ?_, ?_⟩ <;> simp [WeierstrassCurve.Affine.Equation]
  have hsplit : W.HasSplitMultiplicativeReduction 𝒪[K] := by
    rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff_reduction_b₂_ne_zero_and_splits
      𝒪[K] hsing, hres]
    refine ⟨by simp [WeierstrassCurve.b₂], ?_⟩
    have hpoly : (Polynomial.X ^ 2 + Polynomial.C (1 : IsLocalRing.ResidueField 𝒪[K]) *
        Polynomial.X - Polynomial.C 0) = Polynomial.X * (Polynomial.X + 1) := by
      simp [mul_add, sq]
    rw [hpoly]
    exact Polynomial.Splits.X.mul (Polynomial.Splits.X_add_C 1)
  exact ⟨hmin, hres, hsplit⟩

/-- Multiplicative reduction criterion on minimal curves from `¬ IsUnit Δ` and `IsUnit c₄`. -/
theorem hasMultiplicativeReduction_of_isMinimal_of_isUnit_c₄_of_not_isUnit_Δ
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (W : WeierstrassCurve K) [W.IsMinimal 𝒪[K]]
    (hΔ : ¬ IsUnit (W.integralModel 𝒪[K]).Δ) (hc4 : IsUnit (W.integralModel 𝒪[K]).c₄) :
    W.HasMultiplicativeReduction 𝒪[K] :=
  (WeierstrassCurve.hasMultiplicativeReduction_iff_not_isUnit_integralModel_Δ_and_isUnit_c₄
    𝒪[K] W).mpr ⟨hΔ, hc4⟩

/-- Prime-power divisibility lifts across a `ValuativeExtension`. -/
theorem pow_dvd_map_iff_of_valuativeExtension {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (k : ℕ) (x : 𝒪[K]) :
    (algebraMap 𝒪[K] 𝒪[L] ϖ) ^ k ∣ algebraMap 𝒪[K] 𝒪[L] x ↔ ϖ ^ k ∣ x := by
  constructor
  · rintro ⟨y, hy⟩
    have hϖ0 : (ϖ : K) ≠ 0 := Subtype.coe_ne_coe.mpr hϖ.ne_zero
    let q : K := (x : K) / (ϖ : K) ^ k
    have hqL : algebraMap K L q = (y : L) := by
      have hyL : (algebraMap K L) (x : K) = (algebraMap K L (ϖ : K)) ^ k * (y : L) := by
        have := congrArg ((↑) : 𝒪[L] → L) hy
        change (algebraMap K L) (x : K) =
          ((algebraMap 𝒪[K] 𝒪[L] ϖ : 𝒪[L]) : L) ^ k * (y : L) at this
        simpa [IsScalarTower.algebraMap_eq 𝒪[K] K L, IsScalarTower.algebraMap_eq 𝒪[K] 𝒪[L] L]
          using this
      have hϖL0 : (algebraMap K L (ϖ : K)) ^ k ≠ 0 := pow_ne_zero k (by simp [hϖ0])
      dsimp [q]
      rw [map_div₀, map_pow, hyL, mul_div_cancel_left₀ _ hϖL0]
    have hqK : q ∈ 𝒪[K] := by
      rw [Valuation.mem_integer_iff,
        ← ValuativeExtension.valuation_algebraMap_le_one_iff (A := K) (B := L), hqL]
      exact (Valuation.mem_integer_iff (ValuativeRel.valuation L) (y : L)).mp y.2
    refine ⟨⟨q, hqK⟩, Subtype.ext ?_⟩
    change (x : K) = (ϖ : K) ^ k * q
    dsimp [q]; field_simp [pow_ne_zero k hϖ0]
  · rintro ⟨y, hy⟩
    exact ⟨algebraMap 𝒪[K] 𝒪[L] y, by rw [hy, map_mul, map_pow]⟩

/-- Tate terminal forms persist under `baseChange 𝒪[L]` for a `ValuativeExtension K L`. -/
theorem isTateTerminal_map_of_valuativeExtension {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    {W : WeierstrassCurve 𝒪[K]} {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    {s : ReductionSymbol} (hT : W.IsTateTerminal ϖ s) :
    (W.baseChange 𝒪[L]).IsTateTerminal (algebraMap 𝒪[K] 𝒪[L] ϖ) s :=
  (WeierstrassCurve.isTateTerminal_map_iff (algebraMap 𝒪[K] 𝒪[L])
    (pow_dvd_map_iff_of_valuativeExtension hϖ)).mpr hT

/-- Additive reduction is preserved and reflected under unramified base change. -/
theorem hasAdditiveReduction_minimal_baseChange_iff_of_isUnramified {K L : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.minimal 𝒪[K]).HasAdditiveReduction 𝒪[K] ↔
      ((W⁄L).minimal 𝒪[L]).HasAdditiveReduction 𝒪[L] := by
  let M := W.minimal 𝒪[K]
  let M_int := M.integralModel 𝒪[K]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hM_min : M_int.baseChange K = M := WeierstrassCurve.baseChange_integralModel_eq 𝒪[K] M
  have hM_Δ : M_int.Δ ≠ 0 := WeierstrassCurve.integralModel_minimal_Δ_ne_zero 𝒪[K] W
  have hM_isMin : (M_int.baseChange K).IsMinimal 𝒪[K] := by rw [hM_min]; infer_instance
  obtain ⟨C, s, hT⟩ :=
    (WeierstrassCurve.isMinimal_baseChange_iff_exists_isTateTerminal hϖ hM_Δ).mp hM_isMin
  have hϖL : Irreducible (algebraMap 𝒪[K] 𝒪[L] ϖ) := IsUnramified.irreducible_algebraMap hϖ
  have hTL : ((C.baseChange 𝒪[L]) • M_int.map (algebraMap 𝒪[K] 𝒪[L])).IsTateTerminal
      (algebraMap 𝒪[K] 𝒪[L] ϖ) s := by
    have hmap : (C • M_int).baseChange 𝒪[L] =
        C.baseChange 𝒪[L] • M_int.map (algebraMap 𝒪[K] 𝒪[L]) := by
      change (C • M_int).map (algebraMap 𝒪[K] 𝒪[L]) = _
      rw [← WeierstrassCurve.map_variableChange]; rfl
    rw [← hmap]
    exact isTateTerminal_map_of_valuativeExtension hϖ hT
  have hM_ell : M.IsElliptic := inferInstance
  have hMintK_ell : (M_int.baseChange K).IsElliptic := by rw [hM_min]; exact hM_ell
  have hφL : (algebraMap 𝒪[L] L).comp (algebraMap 𝒪[K] 𝒪[L]) = algebraMap 𝒪[K] L := by
    ext x; rfl
  have hMintL_eq : M_int.baseChange L = M⁄L := by
    change (M.integralModel 𝒪[K]).map (algebraMap 𝒪[K] L) = M.baseChange L
    rw [← hφL, ← WeierstrassCurve.map_map]
    exact WeierstrassCurve.baseChange_map_integralModel (S := 𝒪[L]) rfl M
  have hMintL_ell : (M_int.baseChange L).IsElliptic := by
    rw [hMintL_eq]; exact isElliptic_baseChange M
  have hL_iff :=
    WeierstrassCurve.IsTateTerminal.hasAdditiveReduction_minimal_baseChange_iff (R := 𝒪[L])
      (K := L) (W₀ := M_int) (φ := algebraMap 𝒪[K] 𝒪[L]) hφL (C.baseChange 𝒪[L]) hϖL hTL
  have hK_iff :=
    WeierstrassCurve.IsTateTerminal.hasAdditiveReduction_minimal_baseChange_iff (R := 𝒪[K])
      (K := K) (W₀ := M_int) (φ := RingHom.id 𝒪[K]) rfl C hϖ hT
  have hK_add : M.HasAdditiveReduction 𝒪[K] ↔ ∀ n, s ≠ ReductionSymbol.I n := by
    rw [← hK_iff]
    obtain ⟨BK, hBK⟩ := WeierstrassCurve.exists_smul_minimal_eq_of_smul_eq 𝒪[K] 1
      (W := M) (one_smul _ _)
    have hBK' : BK • (M_int.baseChange K).minimal 𝒪[K] = M := by rw [hM_min]; exact hBK
    exact WeierstrassCurve.hasAdditiveReduction_iff_of_isMinimal_smul 𝒪[K] BK hBK'
  obtain ⟨DW, hDW⟩ := WeierstrassCurve.exists_smul_minimal_eq_of_smul_eq 𝒪[K] 1
    (W := W) (one_smul _ _)
  have hWL_smul : (DW.baseChange L) • (M⁄L) = W⁄L := by
    change (DW.map (algebraMap K L)) • M.map (algebraMap K L) = W.map (algebraMap K L)
    rw [WeierstrassCurve.map_variableChange, hDW]
  obtain ⟨DL, hDL⟩ :=
    WeierstrassCurve.exists_smul_minimal_eq_minimal 𝒪[L] (DW.baseChange L) (M⁄L)
  rw [hWL_smul] at hDL
  rw [hK_add, ← hL_iff, hMintL_eq]
  exact (WeierstrassCurve.hasAdditiveReduction_iff_of_isMinimal_smul 𝒪[L] DL hDL).symm

/-- Admissible variable changes preserve `j`. -/
theorem variableChange_j_eq_of_smul {R : Type*} [CommRing R] {W₁ W₂ : WeierstrassCurve R}
    [W₁.IsElliptic] [W₂.IsElliptic] (C : WeierstrassCurve.VariableChange R)
    (hC : C • W₁ = W₂) : W₂.j = W₁.j :=
  hC ▸ W₁.variableChange_j C

/-- Mapping a Tate curve along a continuous ring homomorphism yields the Tate curve at the
mapped parameter. -/
theorem tateCurveAt_map_of_continuous {L M : Type*}
    [NormedField L] [CompleteSpace L] [IsUltrametricDist L]
    [NormedField M] [CompleteSpace M] [IsUltrametricDist M]
    (f : L →+* M) (hf : Continuous f) (q : Lˣ) (hq : ‖(q : L)‖ < 1)
    (hqM : ‖((Units.map (f : L →* M) q : Mˣ) : M)‖ < 1) :
    (tateCurveAt q hq).map f = tateCurveAt (Units.map (f : L →* M) q) hqM := by
  have hev : ∀ g : PowerSeries ℤ,
      f (evalIntSeries (q : L) hq g) =
        evalIntSeries ((Units.map (f : L →* M) q : Mˣ) : M) hqM g := by
    intro g
    rw [evalIntSeries_apply, evalIntSeries_apply]
    have hsum : Summable (fun n : ℕ => ((PowerSeries.coeff n g : ℤ) : L) * (q : L) ^ n) :=
      summable_intCast_mul_pow (fun n => PowerSeries.coeff n g) hq
    rw [hsum.map_tsum f hf]
    apply tsum_congr
    intro n
    simp
  rw [tateCurveAt_def, WeierstrassCurve.map_map, tateCurveAt_def]
  congr 1
  ext g
  exact hev g

/-- Algebraic base change commutes with `tateCurveAt` for normalized norms. -/
theorem map_tateCurveAt_algebraMap {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Algebra.IsAlgebraic K L]
    (q : Kˣ)
    (hq : @norm K (normalizedNormedField K).toNorm q < 1)
    (hqL : @norm L (normalizedNormedField L).toNorm
      (Units.map (algebraMap K L).toMonoidHom q) < 1) :
    (letI := normalizedNormedField K;
      have := normalizedNormedField_completeSpace K;
      have := normalizedNormedField_isUltrametricDist K;
      tateCurveAt q hq).map (algebraMap K L) =
    (letI := normalizedNormedField L;
      have := normalizedNormedField_completeSpace L;
      have := normalizedNormedField_isUltrametricDist L;
      tateCurveAt (Units.map (algebraMap K L).toMonoidHom q) hqL) := by
  have hcont : @Continuous K L (normalizedNormedFieldTopology K)
      (normalizedNormedFieldTopology L) (algebraMap K L) := by
    rw [normalizedNormedField_topology_eq K, normalizedNormedField_topology_eq L]
    exact continuous_algebraMap_of_valuativeExtension K L
  let nK := normalizedNormedField K
  let nL := normalizedNormedField L
  have hcK := normalizedNormedField_completeSpace K
  have huK := normalizedNormedField_isUltrametricDist K
  have hcL := normalizedNormedField_completeSpace L
  have huL := normalizedNormedField_isUltrametricDist L
  exact @tateCurveAt_map_of_continuous K L nK hcK huK nL hcL huL (algebraMap K L) hcont q hq hqL

end Helpers

/-! ## Quadratic Twists and Hessian Algebra -/

section HessianTwist

/-- Explicit isomorphism between `hessian (W.quadraticTwistOf t n)` and
`(hessian W).quadraticTwistOf t n`. -/
theorem hessian_quadraticTwistOf {R : Type*} [CommRing R] (W : WeierstrassCurve R) (t n : R)
    (u : Rˣ) (hu : (u : R) = t ^ 2 - 4 * n) :
    (⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange R) • ((hessian W).quadraticTwistOf t n) =
      hessian (W.quadraticTwistOf t n) := by
  ext <;>
    simp only [WeierstrassCurve.variableChange_def, WeierstrassCurve.a₁_quadraticTwistOf,
      WeierstrassCurve.a₂_quadraticTwistOf, WeierstrassCurve.a₃_quadraticTwistOf,
      WeierstrassCurve.a₄_quadraticTwistOf, WeierstrassCurve.a₆_quadraticTwistOf,
      WeierstrassCurve.c₄_quadraticTwistOf, WeierstrassCurve.c₆_quadraticTwistOf,
      hessian, inv_inv]
  · ring
  · rw [hu]; ring
  · ring
  · rw [hu]; ring
  · ring

/-- Over characteristic zero, `hessian` commutes with quadratic twists up to isomorphism. -/
theorem exists_smul_hessian_quadraticTwist {K L : Type*} [Field K] [CharZero K] [Field L]
    [Algebra K L] (W : WeierstrassCurve K) [Algebra.IsQuadraticExtension K L]
    [Algebra.IsSeparable K L] :
    ∃ C : WeierstrassCurve.VariableChange K,
      C • (hessian W).quadraticTwist L = hessian (W.quadraticTwist L) := by
  obtain ⟨θ, hθ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap K L
  obtain ⟨C₁, hC₁⟩ := W.exists_smul_quadraticTwist_eq hθ
  obtain ⟨C₂, hC₂⟩ := (hessian W).exists_smul_quadraticTwist_eq hθ
  have hdisc : (Algebra.trace K L θ) ^ 2 - 4 * Algebra.norm K θ ≠ 0 :=
    Algebra.IsQuadraticExtension.discrim_ne_zero K L hθ
  let u : Kˣ := Units.mk0 _ hdisc
  refine ⟨(⟨C₁.u ^ 3, 0, 0, 0⟩ : WeierstrassCurve.VariableChange K)⁻¹ * ⟨u⁻¹, 0, 0, 0⟩ * C₂, ?_⟩
  rw [mul_smul, mul_smul, hC₂, hessian_quadraticTwistOf W _ _ u rfl, ← hC₁, hessian_smul,
    inv_smul_smul]

/-- Explicit variable change putting `hessian W` into Tate-like integral form when `W` has
`a₁ = 1, a₂ = a₃ = 0`. -/
@[expose] def tateHessianChange {K : Type*} [Field K] [CharZero K] (W : WeierstrassCurve K) :
    WeierstrassCurve.VariableChange K :=
  ⟨Units.mk0 (-2) (by norm_num), W.c₄ ^ 2, -1, 0⟩

/-- Coefficients of `tateHessianChange W • hessian W` for `W` with `a₁ = 1, a₂ = a₃ = 0`. -/
theorem tateHessianChange_coeffs {K : Type*} [Field K] [CharZero K]
    (E_q : WeierstrassCurve K) (ha1 : E_q.a₁ = 1) (ha2 : E_q.a₂ = 0) (ha3 : E_q.a₃ = 0) :
    let H := tateHessianChange E_q • hessian E_q
    H.a₁ = 1 ∧
    H.a₂ = -36 * E_q.a₄ + 1728 * E_q.a₄ ^ 2 - 432 * E_q.a₆ ∧
    H.a₃ = 0 ∧
    H.a₄ = E_q.c₄ ^ 2 * (-3 * E_q.a₄ - 216 * E_q.a₆ + 432 * E_q.a₄ ^ 2) ∧
    H.a₆ = E_q.c₄ ^ 4 * (-27 * E_q.a₆ + 36 * E_q.a₄ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [tateHessianChange, hessian, WeierstrassCurve.variableChange_def,
      WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, ha1, ha2, ha3, Units.val_mk0, Units.val_inv_eq_inv_val] <;> ring

end HessianTwist

/-! ## Classification by `j`-Invariant and Tate Parameter -/

section ClassificationHelpers

/-- An element of norm greater than one is neither `0` nor `1728`. -/
theorem ne_zero_and_ne_1728_of_one_lt_norm {K : Type*} [NormedField K]
    [IsUltrametricDist K] {j : K} (hj : 1 < ‖j‖) : j ≠ 0 ∧ j ≠ 1728 := by
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩ <;> rw [h0] at hj
  · rw [norm_zero] at hj
    linarith
  · exact (IsUltrametricDist.norm_natCast_le_one K 1728).not_gt hj

/-- Without potential good reduction, the `j`-invariant has normalized norm greater than one. -/
theorem one_lt_norm_j_of_not_hasPotentialGoodReduction {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (hW : ¬ W.HasPotentialGoodReduction 𝒪[K]) :
    1 < @norm K (normalizedNormedField K).toNorm W.j := by
  rw [WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j 𝒪[K]] at hW
  rw [← not_le, norm_le_one_iff_mem_integer]
  exact fun hm => hW ⟨⟨W.j, hm⟩, rfl⟩

/-- Potential good reduction is invariant under passing to the minimal model. -/
theorem hasPotentialGoodReduction_minimal_iff {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.minimal 𝒪[K]).HasPotentialGoodReduction 𝒪[K] ↔ W.HasPotentialGoodReduction 𝒪[K] := by
  obtain ⟨C, hC⟩ := W.exists_smul_eq_minimal 𝒪[K]
  rw [← hC, WeierstrassCurve.hasPotentialGoodReduction_smul]

/-- Two elliptic curves over a field of characteristic zero with the same `j`-invariant
`j ∉ {0, 1728}` are isomorphic, or quadratic twists by a quadratic extension inside `Kˢ`. -/
theorem exists_smul_eq_or_exists_smul_eq_quadraticTwist_of_j_eq_self
    {K : Type*} [Field K] [CharZero K] (E₁ E₂ : WeierstrassCurve K)
    [E₁.IsElliptic] [E₂.IsElliptic] (hj : E₁.j = E₂.j)
    (hj0 : E₁.j ≠ 0) (hj1728 : E₁.j ≠ 1728) :
    (∃ C : WeierstrassCurve.VariableChange K, C • E₁ = E₂) ∨
      ∃ (L : IntermediateField K (SeparableClosure K)) (_ : Module.Finite K L)
        (_ : Algebra.IsQuadraticExtension K L) (_ : Algebra.IsSeparable K L)
        (C : WeierstrassCurve.VariableChange K), C • E₁.quadraticTwist L = E₂ := by
  rcases E₁.exists_smul_eq_or_exists_smul_eq_quadraticTwist_of_j_eq (Ω := SeparableClosure K)
      hj0 hj1728 E₂ hj.symm with ⟨C, hC⟩ | ⟨L, _, C, hC⟩
  · exact .inl ⟨C⁻¹, by rw [← hC, inv_smul_smul]⟩
  · have : Module.Finite K L :=
      Module.finite_of_finrank_eq_succ (Algebra.IsQuadraticExtension.finrank_eq_two K L)
    exact .inr ⟨L, this, inferInstance, inferInstance, C⁻¹, by rw [← hC, inv_smul_smul]⟩

/-- **Tate uniformization up to a twist.** An elliptic curve without potential good reduction
over a local field of characteristic zero is isomorphic to a Tate curve or to a quadratic twist
of one. -/
theorem exists_tateCurveAt_smul_or_quadraticTwist {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] (hW : ¬ W.HasPotentialGoodReduction 𝒪[K]) :
    ∃ (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1),
      letI := normalizedNormedField K
      haveI := normalizedNormedField_completeSpace K
      haveI := normalizedNormedField_isUltrametricDist K
      (∃ C : WeierstrassCurve.VariableChange K, C • tateCurveAt q hq = W) ∨
        ∃ (L : IntermediateField K (SeparableClosure K)) (_ : Module.Finite K L)
          (_ : Algebra.IsQuadraticExtension K L) (_ : Algebra.IsSeparable K L)
          (C : WeierstrassCurve.VariableChange K),
          C • (tateCurveAt q hq).quadraticTwist L = W := by
  let := normalizedNormedField K
  have := normalizedNormedField_completeSpace K
  have := normalizedNormedField_isUltrametricDist K
  have hj := one_lt_norm_j_of_not_hasPotentialGoodReduction W hW
  obtain ⟨hj0, hj1728⟩ := ne_zero_and_ne_1728_of_one_lt_norm hj
  have hjq := j_tateCurveAt_tateParameterOfJ W.j hj
  exact ⟨tateParameterOfJ W.j hj, norm_tateParameterOfJ_lt_one W.j hj,
    exists_smul_eq_or_exists_smul_eq_quadraticTwist_of_j_eq_self _ W hjq
      (by rw [hjq]; exact hj0) (by rw [hjq]; exact hj1728)⟩

/-- Any Tate curve is minimal, reduces to `⟨1, 0, 0, 0, 0⟩`, and has split multiplicative
reduction. -/
theorem tateCurveAt_isMinimal_and_reduction_eq {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1) :
    let _ := normalizedNormedField K
    have _ := normalizedNormedField_completeSpace K
    have _ := normalizedNormedField_isUltrametricDist K
    let E := tateCurveAt q hq
    ∃ (hmin : E.IsMinimal 𝒪[K]),
      (let _ := hmin; E.reduction 𝒪[K] = ⟨1, 0, 0, 0, 0⟩) ∧
      E.HasSplitMultiplicativeReduction 𝒪[K] := by
  intro nK hCompK hUltraK
  let E := tateCurveAt q hq
  have ha2_lt : ‖E.a₂‖ < 1 := by
    rw [tateCurveAt_a₂ q hq, norm_zero]; exact zero_lt_one
  have ha4_lt : ‖E.a₄‖ < 1 := by
    rw [tateCurveAt_a₄]; exact (norm_tateCurveA₄_le (q : K) hq).trans_lt hq
  have ha6_lt : ‖E.a₆‖ < 1 := by
    rw [tateCurveAt_a₆, norm_tateCurveA₆ (q : K) hq]; exact hq
  exact isMinimal_and_reduction_nodal_of_coeffs E (tateCurveAt_a₁ q hq) ha2_lt
    (tateCurveAt_a₃ q hq) ha4_lt ha6_lt (norm_tateCurveAt_c₄ q hq)

end ClassificationHelpers

end SelmerCompanions

end
