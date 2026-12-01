module

public import SelmerCompanions.Tate.Uniformization

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Valuation
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.NodalReduction
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.NumberTheory.LocalField.Unramified.Quadratic
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Hessian Multiplicative Reduction Preservation (`lem_mult`)

Proves Lemma 3.3 (`Impl.lem_mult`): passing from `E` to its Hessian `hessian E` preserves potential
bad reduction, multiplicative reduction, and split vs. non-split multiplicative reduction over a
non-archimedean local field of characteristic zero.
-/

public section

noncomputable section

universe u

open TauCeti
open scoped TauCeti WeierstrassCurve Classical Polynomial ValuativeRel

namespace SelmerCompanions

section LemMult

/-- `tateHessianChange E_q • hessian E_q` is minimal, elliptic, reduces to `⟨1, 0, 0, 0, 0⟩`,
and has split multiplicative reduction. -/
theorem tateHessianChange_isMinimal_reduction {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1) :
    let _ := normalizedNormedField K
    have _ := normalizedNormedField_completeSpace K
    have _ := normalizedNormedField_isUltrametricDist K
    let E_q := tateCurveAt q hq
    let H_tate := tateHessianChange E_q • hessian E_q
    ∃ (hmin : H_tate.IsMinimal 𝒪[K]),
      H_tate.IsElliptic ∧
      (let _ := hmin; H_tate.reduction 𝒪[K] = ⟨1, 0, 0, 0, 0⟩) ∧
      H_tate.HasSplitMultiplicativeReduction 𝒪[K] := by
  intro nK hCompK hUltraK
  let _ := nK
  have _ := hCompK
  have _ := hUltraK
  let E_q := tateCurveAt q hq
  have : E_q.IsElliptic := isElliptic_tateCurveAt q hq
  have ha1 : E_q.a₁ = 1 := tateCurveAt_a₁ q hq
  have ha2 : E_q.a₂ = 0 := tateCurveAt_a₂ q hq
  have ha3 : E_q.a₃ = 0 := tateCurveAt_a₃ q hq
  let H_tate := tateHessianChange E_q • hessian E_q
  obtain ⟨hH1, hH2, hH3, hH4, hH6⟩ := tateHessianChange_coeffs E_q ha1 ha2 ha3
  have ha4_lt : ‖E_q.a₄‖ < 1 := by
    rw [tateCurveAt_a₄]; exact (norm_tateCurveA₄_le (q : K) hq).trans_lt hq
  have ha6_lt : ‖E_q.a₆‖ < 1 := by
    rw [tateCurveAt_a₆, norm_tateCurveA₆ (q : K) hq]; exact hq
  have hc4_norm : ‖E_q.c₄‖ = 1 := norm_tateCurveAt_c₄ q hq
  have hH2_lt : ‖H_tate.a₂‖ < 1 := by
    rw [hH2, sub_eq_add_neg]
    have h1 : ‖-36 * E_q.a₄‖ < 1 := by
      simpa [neg_mul] using norm_natCast_mul_pow_lt_one (K := K) 36 one_ne_zero ha4_lt
    have h2 : ‖1728 * E_q.a₄ ^ 2‖ < 1 :=
      norm_natCast_mul_pow_lt_one (K := K) 1728 two_ne_zero ha4_lt
    have h3 : ‖-(432 * E_q.a₆)‖ < 1 := by
      simpa using norm_natCast_mul_pow_lt_one (K := K) 432 one_ne_zero ha6_lt
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)) h3)
  have hH4_lt : ‖H_tate.a₄‖ < 1 := by
    rw [hH4, norm_mul, norm_pow, hc4_norm, one_pow, one_mul, sub_eq_add_neg]
    have h1 : ‖-3 * E_q.a₄‖ < 1 := by
      simpa [neg_mul] using norm_natCast_mul_pow_lt_one (K := K) 3 one_ne_zero ha4_lt
    have h2 : ‖-(216 * E_q.a₆)‖ < 1 := by
      simpa using norm_natCast_mul_pow_lt_one (K := K) 216 one_ne_zero ha6_lt
    have h3 : ‖432 * E_q.a₄ ^ 2‖ < 1 :=
      norm_natCast_mul_pow_lt_one (K := K) 432 two_ne_zero ha4_lt
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)) h3)
  have hH6_lt : ‖H_tate.a₆‖ < 1 := by
    rw [hH6, norm_mul, norm_pow, hc4_norm, one_pow, one_mul]
    have h1 : ‖-27 * E_q.a₆‖ < 1 := by
      simpa [neg_mul] using norm_natCast_mul_pow_lt_one (K := K) 27 one_ne_zero ha6_lt
    have h2 : ‖36 * E_q.a₄ ^ 2‖ < 1 :=
      norm_natCast_mul_pow_lt_one (K := K) 36 two_ne_zero ha4_lt
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)
  have hH_c4_norm : ‖H_tate.c₄‖ = 1 := by
    have hc4_id : H_tate.c₄ = 1 + (8 * H_tate.a₂ + 16 * H_tate.a₂ ^ 2 - 48 * H_tate.a₄) := by
      rw [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        show H_tate.a₁ = 1 from hH1, show H_tate.a₃ = 0 from hH3]
      ring
    have hpert : ‖8 * H_tate.a₂ + 16 * H_tate.a₂ ^ 2 - 48 * H_tate.a₄‖ < ‖(1 : K)‖ := by
      rw [norm_one, sub_eq_add_neg]
      have p1 : ‖8 * H_tate.a₂‖ < 1 := by
        simpa using norm_natCast_mul_pow_lt_one (K := K) 8 one_ne_zero hH2_lt
      have p2 : ‖16 * H_tate.a₂ ^ 2‖ < 1 :=
        norm_natCast_mul_pow_lt_one (K := K) 16 two_ne_zero hH2_lt
      have p3 : ‖-(48 * H_tate.a₄)‖ < 1 := by
        simpa using norm_natCast_mul_pow_lt_one (K := K) 48 one_ne_zero hH4_lt
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
        ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt p1 p2)) p3)
    rw [hc4_id, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hpert.ne',
      max_eq_left hpert.le, norm_one]
  obtain ⟨hH_min, hH_res, hHt_split⟩ :=
    isMinimal_and_reduction_nodal_of_coeffs H_tate hH1 hH2_lt hH3 hH4_lt hH6_lt hH_c4_norm
  have hHt_ell : H_tate.IsElliptic := by
    have hc4_Eq : E_q.c₄ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hc4_norm; norm_num at hc4_norm
    have : (hessian E_q).IsElliptic := isElliptic_hessian E_q hc4_Eq
    dsimp [H_tate]; infer_instance
  exact ⟨hH_min, hHt_ell, hH_res, hHt_split⟩

private theorem lem_mult_split {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (E : WeierstrassCurve K) [E.IsElliptic] (hc4 : E.c₄ ≠ 0)
    (hsplit : (E.minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K]) :
    (letI : (hessian E).IsElliptic := isElliptic_hessian E hc4;
      ((hessian E).minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K]) := by
  let := normalizedNormedField K
  have := normalizedNormedField_completeSpace K
  have := normalizedNormedField_isUltrametricDist K
  have : (hessian E).IsElliptic := isElliptic_hessian E hc4
  obtain ⟨q, hq, C, hC⟩ := exists_tateCurve_iso_of_hasSplitMultiplicativeReduction E hsplit
  let E_q := tateCurveAt q hq
  let H_tate := tateHessianChange E_q • hessian E_q
  obtain ⟨_, hHt_ell, _, hHt_split⟩ := tateHessianChange_isMinimal_reduction q hq
  obtain ⟨CH, hCH⟩ := (hessian E).exists_smul_eq_minimal 𝒪[K]
  have hHt_smul : (CH * ⟨C.u ^ 3, 0, 0, 0⟩ * (tateHessianChange E_q)⁻¹) • H_tate =
      (hessian E).minimal 𝒪[K] := by
    rw [mul_smul, mul_smul]
    dsimp [H_tate]; rw [inv_smul_smul, ← hessian_smul, hC, hCH]
  exact WeierstrassCurve.HasSplitMultiplicativeReduction.of_isMinimal_smul 𝒪[K] _ hHt_smul hHt_split

private theorem exists_smul_quadraticTwist_eq_quadraticTwist_of_smul {K L : Type*}
    [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (hj₀ : W₁.j ≠ 0) (hj₁₇₂₈ : W₁.j ≠ 1728)
    (C : WeierstrassCurve.VariableChange K) (hC : C • W₁ = W₂) :
    ∃ D : WeierstrassCurve.VariableChange K, D • W₂.quadraticTwist L = W₁.quadraticTwist L := by
  obtain ⟨T₂, hT₂⟩ := W₂.exists_smul_quadraticTwist_baseChange_eq L
  have hL : ∃ B : WeierstrassCurve.VariableChange L,
      B • (W₂.quadraticTwist L).baseChange L = W₁.baseChange L :=
    ⟨(C.baseChange L)⁻¹ * T₂, by
      rw [mul_smul, hT₂, ← hC, ← WeierstrassCurve.baseChange_smul_baseChange, inv_smul_smul]⟩
  rcases W₁.exists_smul_eq_or_exists_smul_eq_quadraticTwist L hj₀ hj₁₇₂₈
      (W₂.quadraticTwist L) hL with ⟨D, hD⟩ | ⟨D, hD⟩
  · exfalso
    have hj₀₂ : W₂.j ≠ 0 := by rwa [variableChange_j_eq_of_smul C hC]
    have hj₁₇₂₈₂ : W₂.j ≠ 1728 := by rwa [variableChange_j_eq_of_smul C hC]
    exact (W₂.not_exists_smul_quadraticTwist_eq (L := L) hj₀₂ hj₁₇₂₈₂)
      ⟨C * D, by rw [mul_smul, hD, hC]⟩
  · exact ⟨D, hD⟩

/-- Twisting a minimal multiplicative curve `M` (singular at `(0, 0)` with unit `b₂`) by `t = -a₁`,
`n = -a₂` gives an elliptic curve `M'` whose minimal model has split multiplicative reduction. -/
private theorem isMinimal_quadraticTwistOf_neg_coeffs_split {K : Type u} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    (M : WeierstrassCurve K) [M.IsElliptic] [M.IsMinimal 𝒪[K]]
    (hsingM : (M.reduction 𝒪[K]).toAffine.IsSingular 0 0)
    (hM_mult : M.HasMultiplicativeReduction 𝒪[K])
    (hb2_ne : (M.reduction 𝒪[K]).b₂ ≠ 0)
    (hb2_M_unit : IsUnit (M.integralModel 𝒪[K]).b₂) :
    let M_int := M.integralModel 𝒪[K]
    let M' := M.quadraticTwistOf (-M_int.a₁ : K) (-M_int.a₂ : K)
    ∃ (_ : M'.IsElliptic),
      (M'.minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K] ∧ M'.c₄ ≠ 0 := by
  let M_int := M.integralModel 𝒪[K]
  let t : 𝒪[K] := -M_int.a₁
  let n : 𝒪[K] := -M_int.a₂
  let M' := M.quadraticTwistOf (t : K) (n : K)
  have hb2_K : (t : K) ^ 2 - 4 * (n : K) ≠ 0 := by
    intro h; apply hb2_ne; change IsLocalRing.residue 𝒪[K] M_int.b₂ = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    have : M_int.b₂ = 0 := by
      apply Subtype.ext
      have hb : (M_int.b₂ : K) = M.b₂ := WeierstrassCurve.integralModel_b₂_eq 𝒪[K] M
      have ha1 : (M_int.a₁ : K) = M.a₁ := WeierstrassCurve.integralModel_a₁_eq 𝒪[K] M
      have ha2 : (M_int.a₂ : K) = M.a₂ := WeierstrassCurve.integralModel_a₂_eq 𝒪[K] M
      change (M_int.b₂ : K) = 0
      rw [hb, WeierstrassCurve.b₂, ← ha1, ← ha2]
      dsimp only [t, n] at h; push_cast at h; linear_combination h
    rw [this]; exact zero_mem _
  have : M'.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_quadraticTwistOf_iff]
    exact ⟨isUnit_iff_ne_zero.mpr hb2_K, inferInstance⟩
  let M'_int := M_int.quadraticTwistOf t n
  have hM'_base : M'_int.baseChange K = M' := by
    rw [WeierstrassCurve.baseChange_quadraticTwistOf, WeierstrassCurve.baseChange_integralModel_eq]
    rfl
  have : M'.IsIntegral 𝒪[K] := ⟨⟨M'_int, hM'_base.symm⟩⟩
  have hM'_int_eq : M'.integralModel 𝒪[K] = M'_int :=
    WeierstrassCurve.map_injective (IsFractionRing.injective 𝒪[K] K)
      ((WeierstrassCurve.baseChange_integralModel_eq 𝒪[K] M').trans hM'_base.symm)
  have hb2_tn : t ^ 2 - 4 * n = M_int.b₂ := by dsimp [t, n, WeierstrassCurve.b₂]; ring
  have hc4_M' : IsUnit (M'.integralModel 𝒪[K]).c₄ := by
    rw [hM'_int_eq, WeierstrassCurve.c₄_quadraticTwistOf, hb2_tn]
    have hc4M_u :=
      (WeierstrassCurve.hasMultiplicativeReduction_iff_not_isUnit_integralModel_Δ_and_isUnit_c₄
        𝒪[K] M).mp hM_mult |>.2
    exact (hb2_M_unit.pow 2).mul hc4M_u
  have : M'.IsMinimal 𝒪[K] := by
    apply WeierstrassCurve.isMinimal_of_valuation_c₄_eq_one 𝒪[K] M'
    rw [← WeierstrassCurve.integralModel_c₄_eq 𝒪[K] M', ← isUnit_integer_iff_valuation_eq_one]
    exact hc4_M'
  rw [WeierstrassCurve.Affine.isSingular_iff] at hsingM
  rcases hsingM with ⟨heqM, hdxM, hdyM⟩
  have ha3_M : M_int.a₃ ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [← IsLocalRing.residue_eq_zero_iff]; change (M.reduction 𝒪[K]).toAffine.a₃ = 0
    linear_combination hdyM
  have ha4_M : M_int.a₄ ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [← IsLocalRing.residue_eq_zero_iff]; change (M.reduction 𝒪[K]).toAffine.a₄ = 0
    linear_combination -hdxM
  have ha6_M : M_int.a₆ ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [← IsLocalRing.residue_eq_zero_iff]; change (M.reduction 𝒪[K]).toAffine.a₆ = 0
    rw [WeierstrassCurve.Affine.equation_iff] at heqM; linear_combination -heqM
  have hsingM' : (M'.reduction 𝒪[K]).toAffine.IsSingular 0 0 := by
    have hr3 : (M'.reduction 𝒪[K]).a₃ = 0 := by
      change IsLocalRing.residue 𝒪[K] (M'.integralModel 𝒪[K]).a₃ = 0
      rw [hM'_int_eq, WeierstrassCurve.a₃_quadraticTwistOf, IsLocalRing.residue_eq_zero_iff]
      exact Ideal.mul_mem_left _ _ ha3_M
    have hr4 : (M'.reduction 𝒪[K]).a₄ = 0 := by
      change IsLocalRing.residue 𝒪[K] (M'.integralModel 𝒪[K]).a₄ = 0
      rw [hM'_int_eq, WeierstrassCurve.a₄_quadraticTwistOf, IsLocalRing.residue_eq_zero_iff]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ ha4_M) (Ideal.mul_mem_left _ _ ha3_M)
    have hr6 : (M'.reduction 𝒪[K]).a₆ = 0 := by
      change IsLocalRing.residue 𝒪[K] (M'.integralModel 𝒪[K]).a₆ = 0
      rw [hM'_int_eq, WeierstrassCurve.a₆_quadraticTwistOf, IsLocalRing.residue_eq_zero_iff]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ ha6_M)
        (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ ha3_M 2 two_pos))
    rw [WeierstrassCurve.Affine.isSingular_iff]
    refine ⟨?_, ?_, ?_⟩ <;> simp [WeierstrassCurve.Affine.Equation, hr3, hr4, hr6]
  have hM'_split : M'.HasSplitMultiplicativeReduction 𝒪[K] := by
    rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff_reduction_b₂_ne_zero_and_splits 𝒪[K]
      hsingM']
    refine ⟨?_, ?_⟩
    · change IsLocalRing.residue 𝒪[K] (M'.integralModel 𝒪[K]).b₂ ≠ 0
      rw [hM'_int_eq]
      have hb2_sq : M'_int.b₂ = M_int.b₂ ^ 2 := by
        dsimp only [M'_int, t, n]
        rw [WeierstrassCurve.b₂, WeierstrassCurve.a₁_quadraticTwistOf,
          WeierstrassCurve.a₂_quadraticTwistOf, WeierstrassCurve.b₂]
        ring
      rw [hb2_sq, IsLocalRing.residue_ne_zero_iff_isUnit]
      exact hb2_M_unit.pow 2
    · have hfac : (Polynomial.X ^ 2 + Polynomial.C M'_int.a₁ * Polynomial.X -
          Polynomial.C M'_int.a₂ : (𝒪[K])[X]) =
          (Polynomial.X + Polynomial.C (2 * M_int.a₂)) *
            (Polynomial.X - Polynomial.C (M_int.a₁ ^ 2 + 2 * M_int.a₂)) := by
        have ha1' : M'_int.a₁ = -M_int.a₁ ^ 2 := by
          simp [M'_int, WeierstrassCurve.a₁_quadraticTwistOf, t]; ring
        have ha2' : M'_int.a₂ = 2 * M_int.a₂ * (M_int.a₁ ^ 2 + 2 * M_int.a₂) := by
          simp [M'_int, WeierstrassCurve.a₂_quadraticTwistOf, t, n]; ring
        rw [ha1', ha2']; simp only [map_neg, map_mul, map_pow, map_add, map_ofNat]; ring
      have hr1 : (M'.reduction 𝒪[K]).a₁ = IsLocalRing.residue 𝒪[K] M'_int.a₁ :=
        congrArg (IsLocalRing.residue 𝒪[K]) (congrArg WeierstrassCurve.a₁ hM'_int_eq)
      have hr2 : (M'.reduction 𝒪[K]).a₂ = IsLocalRing.residue 𝒪[K] M'_int.a₂ :=
        congrArg (IsLocalRing.residue 𝒪[K]) (congrArg WeierstrassCurve.a₂ hM'_int_eq)
      have hmap : (Polynomial.X ^ 2 + Polynomial.C (M'.reduction 𝒪[K]).a₁ * Polynomial.X -
          Polynomial.C (M'.reduction 𝒪[K]).a₂) =
          (Polynomial.X ^ 2 + Polynomial.C M'_int.a₁ * Polynomial.X -
            Polynomial.C M'_int.a₂).map (IsLocalRing.residue 𝒪[K]) := by
        simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
          Polynomial.map_X, Polynomial.map_C]
        rw [hr1, hr2]
      rw [hmap, hfac, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
      exact (Polynomial.Splits.X_add_C _).mul (Polynomial.Splits.X_sub_C _)
  obtain ⟨CM', hCM'⟩ := M'.exists_smul_eq_minimal 𝒪[K]
  have hM'_min_split :=
    WeierstrassCurve.HasSplitMultiplicativeReduction.of_isMinimal_smul 𝒪[K] CM' hCM' hM'_split
  have hM'_c4 : M'.c₄ ≠ 0 := by
    intro h0; rw [WeierstrassCurve.c₄_quadraticTwistOf] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact hb2_K (mul_self_eq_zero.mp (by simpa [sq] using h))
    · have : M.c₄ ≠ 0 := by
        have hc4M_u :=
          (WeierstrassCurve.hasMultiplicativeReduction_iff_not_isUnit_integralModel_Δ_and_isUnit_c₄
            𝒪[K] M).mp hM_mult |>.2
        exact fun hc0 => by
          have hv := (isUnit_integer_iff_valuation_eq_one (M.integralModel 𝒪[K]).c₄).mp hc4M_u
          rw [WeierstrassCurve.integralModel_c₄_eq, hc0, map_zero] at hv
          exact zero_ne_one hv
      exact this h
  exact ⟨inferInstance, hM'_min_split, hM'_c4⟩

private theorem lem_mult_nonsplit_step {K L : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Algebra.IsQuadraticExtension K L]
    (E M : WeierstrassCurve K) [E.IsElliptic] [M.IsElliptic] [M.IsMinimal 𝒪[K]]
    (hc4 : E.c₄ ≠ 0)
    (hH_not_pg : ¬ (letI : (hessian E).IsElliptic := isElliptic_hessian E hc4;
      (hessian E).HasPotentialGoodReduction 𝒪[K]))
    (hsplit : ¬ (E.minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K])
    (D_EM : WeierstrassCurve.VariableChange K) (hD_EM : D_EM • E = M)
    (hsingM : (M.reduction 𝒪[K]).toAffine.IsSingular 0 0)
    (hM_mult : M.HasMultiplicativeReduction 𝒪[K])
    (hb2_ne : (M.reduction 𝒪[K]).b₂ ≠ 0)
    (hb2_M_unit : IsUnit (M.integralModel 𝒪[K]).b₂)
    (θ : L) (hθ_root : θ ^ 2 + algebraMap K L M.a₁ * θ - algebraMap K L M.a₂ = 0)
    (hθ_notMem : θ ∉ Set.range (algebraMap K L))
    (hunram : IsUnramified K L) :
    (letI : (hessian E).IsElliptic := isElliptic_hessian E hc4;
      ((hessian E).minimal 𝒪[K]).HasMultiplicativeReduction 𝒪[K] ∧
      ((E.minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K] ↔
        ((hessian E).minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K])) := by
  let := normalizedNormedField K
  have := normalizedNormedField_completeSpace K
  have := normalizedNormedField_isUltrametricDist K
  have : (hessian E).IsElliptic := isElliptic_hessian E hc4
  let M_int := M.integralModel 𝒪[K]
  let t : 𝒪[K] := -M_int.a₁
  let n : 𝒪[K] := -M_int.a₂
  have hθ_quad : θ ^ 2 + algebraMap K L M.a₁ * θ + algebraMap K L (-M.a₂) = 0 := by
    rw [map_neg, ← sub_eq_add_neg]; exact hθ_root
  have htr : Algebra.trace K L θ = (t : K) := by
    rw [Algebra.IsQuadraticExtension.trace_eq_neg_of_sq_add_mul_add_eq_zero hθ_notMem hθ_quad,
      ← WeierstrassCurve.integralModel_a₁_eq 𝒪[K] M]
    rfl
  have hnm : Algebra.norm K θ = (n : K) := by
    rw [Algebra.IsQuadraticExtension.norm_eq_of_sq_add_mul_add_eq_zero hθ_notMem hθ_quad,
      ← WeierstrassCurve.integralModel_a₂_eq 𝒪[K] M]
    rfl
  let M' := M.quadraticTwistOf (t : K) (n : K)
  obtain ⟨_, hM'_min_split, hM'_c4⟩ :=
    isMinimal_quadraticTwistOf_neg_coeffs_split M hsingM hM_mult hb2_ne hb2_M_unit
  have hHM'_split := lem_mult_split M' hM'_c4 hM'_min_split
  have : (hessian M').IsElliptic := isElliptic_hessian M' hM'_c4
  obtain ⟨C_twM, hC_twM⟩ := M.exists_smul_quadraticTwist_eq hθ_notMem
  rw [htr, hnm] at hC_twM
  obtain ⟨C_twH, hC_twH⟩ := exists_smul_hessian_quadraticTwist (L := L) M
  have hc4_M : M.c₄ ≠ 0 := by
    rw [← hD_EM, WeierstrassCurve.variableChange_c₄]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hc4
  have hHM_smul : (⟨D_EM.u ^ 3, 0, 0, 0⟩ : WeierstrassCurve.VariableChange K) • hessian E =
      hessian M := by
    rw [← hessian_smul, hD_EM]
  obtain ⟨hH_j0, hH_j1728⟩ := ne_zero_and_ne_1728_of_one_lt_norm
    (one_lt_norm_j_of_not_hasPotentialGoodReduction (hessian E) hH_not_pg)
  have : (hessian M).IsElliptic := isElliptic_hessian M hc4_M
  obtain ⟨D_HM, hD_HM⟩ := exists_smul_quadraticTwist_eq_quadraticTwist_of_smul (L := L)
    hH_j0 hH_j1728 ⟨D_EM.u ^ 3, 0, 0, 0⟩ hHM_smul
  let C_HM_E : WeierstrassCurve.VariableChange K :=
    D_HM * C_twH⁻¹ * (⟨C_twM.u ^ 3, 0, 0, 0⟩)⁻¹
  have hK_HM : C_HM_E • hessian M' = (hessian E).quadraticTwist L := by
    dsimp only [M']
    rw [mul_smul, mul_smul, ← hC_twM, hessian_smul, inv_smul_smul, ← hC_twH,
      inv_smul_smul, hD_HM]
  obtain ⟨CHM, hCHM⟩ := (hessian M').exists_smul_eq_minimal 𝒪[K]
  have hH_mult : ((hessian E).minimal 𝒪[K]).HasMultiplicativeReduction 𝒪[K] := by
    have hnot_add : ¬ ((hessian E).minimal 𝒪[K]).HasAdditiveReduction 𝒪[K] := by
      rw [hasAdditiveReduction_minimal_baseChange_iff_of_isUnramified (L := L)]
      obtain ⟨T_HE, hT_HE⟩ := (hessian E).exists_smul_quadraticTwist_baseChange_eq L
      have hL_HM_E : (T_HE * C_HM_E.baseChange L) • ((hessian M')⁄L) = (hessian E)⁄L := by
        rw [mul_smul, WeierstrassCurve.baseChange_smul_baseChange, hK_HM, hT_HE]
      obtain ⟨DL, hDL⟩ := WeierstrassCurve.exists_smul_minimal_eq_minimal 𝒪[L]
        (T_HE * C_HM_E.baseChange L) ((hessian M')⁄L)
      rw [hL_HM_E] at hDL
      rw [WeierstrassCurve.hasAdditiveReduction_iff_of_isMinimal_smul 𝒪[L] DL hDL,
        ← hasAdditiveReduction_minimal_baseChange_iff_of_isUnramified (L := L)]
      exact hHM'_split.toHasMultiplicativeReduction.not_hasAdditiveReduction
    have hnot_good : ¬ ((hessian E).minimal 𝒪[K]).HasGoodReduction 𝒪[K] := fun hg =>
      hH_not_pg ((hasPotentialGoodReduction_minimal_iff (hessian E)).mp
        (hg.hasPotentialGoodReduction 𝒪[K]))
    rcases WeierstrassCurve.hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
        𝒪[K] (W := (hessian E).minimal 𝒪[K]) with hg | hm | ha
    · exact absurd hg hnot_good
    · exact hm
    · exact absurd ha hnot_add
  have hH_not_split : ¬ ((hessian E).minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K] := by
    intro hH_split
    obtain ⟨qH, hqH, CH_tate, hCH_tate⟩ :=
      exists_tateCurve_iso_of_hasSplitMultiplicativeReduction (hessian E) hH_split
    let E_qH := tateCurveAt qH hqH
    have : E_qH.IsElliptic := isElliptic_tateCurveAt qH hqH
    have hqH_j0 : E_qH.j ≠ 0 := by rwa [variableChange_j_eq_of_smul CH_tate hCH_tate] at hH_j0
    have hqH_j1728 : E_qH.j ≠ 1728 := by
      rwa [variableChange_j_eq_of_smul CH_tate hCH_tate] at hH_j1728
    obtain ⟨D_tate, hD_tate⟩ := exists_smul_quadraticTwist_eq_quadraticTwist_of_smul (L := L)
      hqH_j0 hqH_j1728 CH_tate hCH_tate
    have hEqH_tw : (CHM * C_HM_E⁻¹ * D_tate⁻¹) • E_qH.quadraticTwist L =
        (hessian M').minimal 𝒪[K] := by
      rw [mul_smul, mul_smul, ← hD_tate, inv_smul_smul, ← hK_HM, inv_smul_smul, hCHM]
    exact not_hasSplitMultiplicative_of_quadraticTwist_tateCurve (L := L) qH hqH
      ((hessian M').minimal 𝒪[K]) hHM'_split (CHM * C_HM_E⁻¹ * D_tate⁻¹) hEqH_tw
  exact ⟨hH_mult, ⟨fun h => absurd h hsplit, fun h => absurd h hH_not_split⟩⟩

/-- A degree-2 polynomial over a field that does not split has no roots in that field. -/
private theorem eval_ne_zero_of_natDegree_eq_two_of_not_splits {k : Type*} [Field k]
    {f : k[X]} (hf : ¬ f.Splits) (hdeg : f.natDegree = 2) (z : k) : f.eval z ≠ 0 := by
  intro hz
  apply hf
  rcases Polynomial.dvd_iff_isRoot.mpr hz with ⟨g, hg⟩
  have hg0 : g ≠ 0 := by
    intro h; rw [h, mul_zero] at hg; rw [hg, Polynomial.natDegree_zero] at hdeg
    norm_num at hdeg
  have hdeg_g : g.natDegree = 1 := by
    have := congrArg Polynomial.natDegree hg
    rw [hdeg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hg0,
      Polynomial.natDegree_X_sub_C] at this
    omega
  rw [hg]
  exact (Polynomial.Splits.X_sub_C z).mul
    (Polynomial.Splits.of_natDegree_le_one (le_of_eq hdeg_g))

/-- A monic polynomial over `𝒪[K]` with no residue root has no root in `K`. -/
private theorem not_isRoot_map_of_monic_of_residue_eval_ne_zero {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (p : (𝒪[K])[X]) (hp_monic : p.Monic)
    (hp_res : ∀ z : IsLocalRing.ResidueField 𝒪[K],
      (p.map (IsLocalRing.residue 𝒪[K])).eval z ≠ 0) :
    ∀ r : K, ¬ (p.map (algebraMap 𝒪[K] K)).IsRoot r := by
  intro r hr
  rw [Polynomial.IsRoot.def] at hr
  have hr_int : IsIntegral 𝒪[K] r :=
    ⟨p, hp_monic, by rw [← Polynomial.eval_map]; exact hr⟩
  obtain ⟨r_int, hr_eq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
  apply hp_res (IsLocalRing.residue 𝒪[K] r_int)
  have hr0 : p.eval r_int = 0 := by
    apply IsFractionRing.injective 𝒪[K] K
    rw [map_zero]
    have hev : algebraMap 𝒪[K] K (p.eval r_int) = (p.map (algebraMap 𝒪[K] K)).eval r := by
      rw [← hr_eq, Polynomial.eval_map, Polynomial.eval₂_hom]
    rw [hev, hr]
  have := congrArg (IsLocalRing.residue 𝒪[K]) hr0
  rw [map_zero] at this
  simpa [Polynomial.eval_map, Polynomial.eval₂_hom] using this

/-- A root `θ : L` of `X² + a₁ X - a₂` with `a₁, a₂ ∈ 𝒪[K]` lies in `𝒪[L]`. -/
private theorem mem_integer_of_sq_add_mul_sub_eq_zero {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    {a₁ a₂ : K} (ha₁ : a₁ ∈ 𝒪[K]) (ha₂ : a₂ ∈ 𝒪[K]) {θ : L}
    (hθ_root : θ ^ 2 + algebraMap K L a₁ * θ - algebraMap K L a₂ = 0) : θ ∈ 𝒪[L] := by
  let := normalizedNormedField L
  have := normalizedNormedField_completeSpace L
  have := normalizedNormedField_isUltrametricDist L
  rw [← norm_le_one_iff_mem_integer]
  by_contra hgt; push Not at hgt
  have ha1_le : ‖algebraMap K L a₁‖ ≤ 1 := by
    rw [norm_le_one_iff_mem_integer, Valuation.mem_integer_iff,
      ValuativeExtension.valuation_algebraMap_le_one_iff (A := K) (B := L)]
    exact ha₁
  have ha2_le : ‖algebraMap K L a₂‖ ≤ 1 := by
    rw [norm_le_one_iff_mem_integer, Valuation.mem_integer_iff,
      ValuativeExtension.valuation_algebraMap_le_one_iff (A := K) (B := L)]
    exact ha₂
  have hlt1 : ‖algebraMap K L a₁ * θ‖ < ‖θ ^ 2‖ := by
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right ha1_le (norm_nonneg _)).trans_lt (by nlinarith)
  have hlt2 : ‖algebraMap K L a₂‖ < ‖θ ^ 2‖ := by
    rw [norm_pow]; exact ha2_le.trans_lt (by nlinarith)
  have hlt_rhs : ‖algebraMap K L a₁ * θ - algebraMap K L a₂‖ < ‖θ ^ 2‖ := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt hlt1 (by rw [norm_neg]; exact hlt2))
  have hsum_eq : ‖θ ^ 2 + (algebraMap K L a₁ * θ - algebraMap K L a₂)‖ = ‖θ ^ 2‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt_rhs.ne', max_eq_left hlt_rhs.le]
  have hzero : θ ^ 2 + (algebraMap K L a₁ * θ - algebraMap K L a₂) = 0 := by
    linear_combination hθ_root
  rw [hzero, norm_zero, norm_pow] at hsum_eq
  nlinarith

/-- A quadratic extension from a root of `X² + a₁ X - a₂` of unit discriminant is unramified. -/
private theorem isUnramified_of_sq_add_mul_sub_eq_zero {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Algebra.IsQuadraticExtension K L] (a₁ a₂ : 𝒪[K]) (hdisc_unit : IsUnit (a₁ ^ 2 + 4 * a₂))
    {θ : L} (hθ_root : θ ^ 2 + algebraMap K L (a₁ : K) * θ - algebraMap K L (a₂ : K) = 0)
    (hθ_notMem : θ ∉ Set.range (algebraMap K L)) (hθ_mem : θ ∈ 𝒪[L]) :
    IsUnramified K L := by
  let ω : 𝒪[L] := ⟨θ, hθ_mem⟩
  have hθ_quad : θ ^ 2 + algebraMap K L (a₁ : K) * θ + algebraMap K L (-(a₂ : K)) = 0 := by
    rw [map_neg, ← sub_eq_add_neg]; exact hθ_root
  have htr : (Algebra.trace 𝒪[K] 𝒪[L] ω : K) = -(a₁ : K) := by
    rw [coe_trace_integerRing,
      Algebra.IsQuadraticExtension.trace_eq_neg_of_sq_add_mul_add_eq_zero hθ_notMem hθ_quad]
  have hnm : (Algebra.norm 𝒪[K] ω : K) = -(a₂ : K) := by
    rw [coe_norm_integerRing,
      Algebra.IsQuadraticExtension.norm_eq_of_sq_add_mul_add_eq_zero hθ_notMem hθ_quad]
  have htr' : Algebra.trace 𝒪[K] 𝒪[L] ω = -a₁ := Subtype.ext htr
  have hnm' : Algebra.norm 𝒪[K] ω = -a₂ := Subtype.ext hnm
  have hdisc : IsUnit (Algebra.trace 𝒪[K] 𝒪[L] ω ^ 2 - 4 * Algebra.norm 𝒪[K] ω) := by
    rw [htr', hnm']
    convert hdisc_unit using 1
    ring
  exact isUnramified_of_isUnit_discrim hdisc

/-- Adjoins a root `θ` of the reduction quadratic `X² + M.a₁ X - M.a₂` when `M` is minimal with
non-split multiplicative reduction at `(0, 0)`, yielding an unramified quadratic extension `L / K`
in `SeparableClosure K`. -/
private theorem exists_quadRoot_intermediateField_unramified {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    (M : WeierstrassCurve K) [M.IsElliptic] [M.IsMinimal 𝒪[K]]
    (hsingM : (M.reduction 𝒪[K]).toAffine.IsSingular 0 0)
    (hM_mult : M.HasMultiplicativeReduction 𝒪[K])
    (hM_not_split : ¬ M.HasSplitMultiplicativeReduction 𝒪[K])
    (hb2_M_unit : IsUnit (M.integralModel 𝒪[K]).b₂) :
    ∃ (L : IntermediateField K (SeparableClosure K)) (_ : Module.Finite K L),
      letI := finiteIntermediateFieldValuativeRel K (SeparableClosure K) L
      letI := finiteIntermediateFieldTopology K (SeparableClosure K) L
      haveI := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) L
      haveI : ValuativeExtension K L := finiteIntermediateField_valuativeExtension K _ L
      ∃ (_ : Algebra.IsQuadraticExtension K L) (θ : L),
        θ ^ 2 + algebraMap K L M.a₁ * θ - algebraMap K L M.a₂ = 0 ∧
        θ ∉ Set.range (algebraMap K L) ∧
        IsUnramified K L := by
  let := normalizedNormedField K
  have := normalizedNormedField_completeSpace K
  have := normalizedNormedField_isUltrametricDist K
  have hb2_ne : (M.reduction 𝒪[K]).b₂ ≠ 0 :=
    (WeierstrassCurve.hasMultiplicativeReduction_iff_reduction_b₂_ne_zero 𝒪[K] hsingM).mp hM_mult
  have hq_not_splits : ¬ (Polynomial.X ^ 2 + Polynomial.C (M.reduction 𝒪[K]).a₁ * Polynomial.X -
      Polynomial.C (M.reduction 𝒪[K]).a₂).Splits :=
    fun hs => by
      rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff_reduction_b₂_ne_zero_and_splits 𝒪[K]
        hsingM] at hM_not_split
      exact hM_not_split ⟨hb2_ne, hs⟩
  let M_int := M.integralModel 𝒪[K]
  let q_poly : (𝒪[K])[X] := Polynomial.X ^ 2 + Polynomial.C M_int.a₁ * Polynomial.X -
    Polynomial.C M_int.a₂
  have hq_map_eq : q_poly.map (IsLocalRing.residue 𝒪[K]) =
      Polynomial.X ^ 2 + Polynomial.C (M.reduction 𝒪[K]).a₁ * Polynomial.X -
        Polynomial.C (M.reduction 𝒪[K]).a₂ := by
    dsimp [q_poly]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C]
    rfl
  have hq_no_res_root : ∀ z : IsLocalRing.ResidueField 𝒪[K],
      (q_poly.map (IsLocalRing.residue 𝒪[K])).eval z ≠ 0 := by
    rw [hq_map_eq]
    exact eval_ne_zero_of_natDegree_eq_two_of_not_splits hq_not_splits (by compute_degree!)
  let q_polyK : K[X] := q_poly.map (algebraMap 𝒪[K] K)
  have hdeg2 : q_polyK.natDegree = 2 := by
    dsimp [q_polyK, q_poly]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C]
    compute_degree!
  have hno_root : ∀ r : K, ¬ q_polyK.IsRoot r :=
    not_isRoot_map_of_monic_of_residue_eval_ne_zero q_poly (by dsimp [q_poly]; monicity!)
      hq_no_res_root
  have hqK_irr : Irreducible q_polyK :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg2]; simp) hno_root
  let F_raw := AdjoinRoot q_polyK
  have : Fact (Irreducible q_polyK) := ⟨hqK_irr⟩
  have hp0 : q_polyK ≠ 0 := hqK_irr.ne_zero
  have hfin_raw : Module.Finite K F_raw := PowerBasis.finite (AdjoinRoot.powerBasis hp0)
  have hrank_raw : Module.finrank K F_raw = 2 := by
    rw [(AdjoinRoot.powerBasis hp0).finrank, AdjoinRoot.powerBasis_dim, hdeg2]
  let τ : F_raw →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let L : IntermediateField K (SeparableClosure K) := τ.fieldRange
  have hrank_L : Module.finrank K L = 2 :=
    ((AlgEquiv.ofInjectiveField τ).toLinearEquiv.finrank_eq.symm).trans hrank_raw
  have : Module.Finite K L := Module.finite_of_finrank_eq_succ hrank_L
  let := finiteIntermediateFieldValuativeRel K (SeparableClosure K) L
  let := finiteIntermediateFieldTopology K (SeparableClosure K) L
  have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) L
  have : ValuativeExtension K L :=
    finiteIntermediateField_valuativeExtension K (SeparableClosure K) L
  have : Algebra.IsQuadraticExtension K L := ⟨hrank_L⟩
  let θ : L := ⟨τ (AdjoinRoot.root q_polyK), Set.mem_range_self _⟩
  have hθ_root : (θ : L) ^ 2 + algebraMap K L M.a₁ * (θ : L) - algebraMap K L M.a₂ = 0 := by
    apply Subtype.ext
    have hraw : AdjoinRoot.root q_polyK ^ 2 + algebraMap K F_raw M.a₁ * AdjoinRoot.root q_polyK -
        algebraMap K F_raw M.a₂ = 0 := by
      have h0 := AdjoinRoot.eval₂_root q_polyK
      dsimp [q_polyK, q_poly] at h0
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval₂_sub, Polynomial.eval₂_add,
        Polynomial.eval₂_pow, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at h0
      rw [WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq] at h0
      exact h0
    simpa [θ, map_sub, map_add, map_pow, map_mul, AlgHom.commutes] using congrArg τ hraw
  have hθ_notMem : θ ∉ Set.range (algebraMap K L) := by
    rintro ⟨c, hc⟩
    have hval : algebraMap K L (c ^ 2 + M.a₁ * c - M.a₂) = 0 := by
      rw [map_sub, map_add, map_pow, map_mul, hc]; exact hθ_root
    have hc0 : c ^ 2 + M.a₁ * c - M.a₂ = 0 := (algebraMap K L).injective (by rwa [map_zero])
    have hrc : q_polyK.eval c = 0 := by
      dsimp [q_polyK, q_poly]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      rw [WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq]
      exact hc0
    exact hno_root c hrc
  have hθ_mem : θ ∈ 𝒪[L] :=
    mem_integer_of_sq_add_mul_sub_eq_zero
      (by rw [← WeierstrassCurve.integralModel_a₁_eq 𝒪[K] M]; exact M_int.a₁.2)
      (by rw [← WeierstrassCurve.integralModel_a₂_eq 𝒪[K] M]; exact M_int.a₂.2)
      hθ_root
  have hb2_eq : M_int.b₂ = M_int.a₁ ^ 2 + 4 * M_int.a₂ := by
    apply Subtype.ext
    change algebraMap 𝒪[K] K M_int.b₂ = algebraMap 𝒪[K] K (M_int.a₁ ^ 2 + 4 * M_int.a₂)
    rw [WeierstrassCurve.integralModel_b₂_eq, map_add, map_pow, map_mul, map_ofNat,
      WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq]
    rfl
  have hunram : IsUnramified K L :=
    isUnramified_of_sq_add_mul_sub_eq_zero M_int.a₁ M_int.a₂
      (by rw [← hb2_eq]; exact hb2_M_unit)
      (by
        have ha₁ : (M_int.a₁ : K) = M.a₁ := WeierstrassCurve.integralModel_a₁_eq 𝒪[K] M
        have ha₂ : (M_int.a₂ : K) = M.a₂ := WeierstrassCurve.integralModel_a₂_eq 𝒪[K] M
        rw [ha₁, ha₂]; exact hθ_root)
      hθ_notMem hθ_mem
  exact ⟨L, inferInstance, inferInstance, θ, hθ_root, hθ_notMem, hunram⟩

private theorem lem_mult_nonsplit {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (E : WeierstrassCurve K) [E.IsElliptic] (hc4 : E.c₄ ≠ 0)
    (hE_not_pg : ¬ E.HasPotentialGoodReduction 𝒪[K])
    (hH_not_pg : ¬ (letI : (hessian E).IsElliptic := isElliptic_hessian E hc4;
      (hessian E).HasPotentialGoodReduction 𝒪[K]))
    (hmult : (E.minimal 𝒪[K]).HasMultiplicativeReduction 𝒪[K])
    (hsplit : ¬ (E.minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K]) :
    (letI : (hessian E).IsElliptic := isElliptic_hessian E hc4;
      ((hessian E).minimal 𝒪[K]).HasMultiplicativeReduction 𝒪[K] ∧
      ((E.minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K] ↔
        ((hessian E).minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K])) := by
  let := normalizedNormedField K
  have := normalizedNormedField_completeSpace K
  have := normalizedNormedField_isUltrametricDist K
  have : (hessian E).IsElliptic := isElliptic_hessian E hc4
  let E_min := E.minimal 𝒪[K]
  obtain ⟨r₀, t₀, hsingM⟩ :=
    WeierstrassCurve.exists_reduction_baseChange_smul_isSingular_zero 𝒪[K]
      hmult.not_hasGoodReduction
  let C_shift : WeierstrassCurve.VariableChange 𝒪[K] := ⟨1, r₀, 0, t₀⟩
  let M := C_shift.baseChange K • E_min
  have : M.IsMinimal 𝒪[K] :=
    (WeierstrassCurve.isMinimal_baseChange_smul_iff 𝒪[K] E_min C_shift).mpr inferInstance
  have : M.IsElliptic := inferInstance
  obtain ⟨CE, hCE⟩ := E.exists_smul_eq_minimal 𝒪[K]
  have hM_mult : M.HasMultiplicativeReduction 𝒪[K] := by
    have hΔ : ¬ IsUnit (M.integralModel 𝒪[K]).Δ := by
      intro hu; apply hE_not_pg
      rw [← WeierstrassCurve.hasGoodReduction_iff_isUnit_integralModel_Δ] at hu
      have hPG := hu.hasPotentialGoodReduction 𝒪[K]
      rw [WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j 𝒪[K],
        variableChange_j_eq_of_smul (C_shift.baseChange K) rfl,
        variableChange_j_eq_of_smul CE hCE,
        ← WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j 𝒪[K]] at hPG
      exact hPG
    have hc4_M : IsUnit (M.integralModel 𝒪[K]).c₄ := by
      have hm := hmult
      rw [WeierstrassCurve.hasMultiplicativeReduction_iff_not_isUnit_integralModel_Δ_and_isUnit_c₄]
        at hm
      rw [isUnit_integer_iff_valuation_eq_one, WeierstrassCurve.integralModel_c₄_eq,
        WeierstrassCurve.valuation_c₄_eq_of_isMinimal_smul 𝒪[K] (C_shift.baseChange K) rfl,
        ← WeierstrassCurve.integralModel_c₄_eq 𝒪[K] E_min, ← isUnit_integer_iff_valuation_eq_one]
      exact hm.2
    exact hasMultiplicativeReduction_of_isMinimal_of_isUnit_c₄_of_not_isUnit_Δ M hΔ hc4_M
  have hM_not_split : ¬ M.HasSplitMultiplicativeReduction 𝒪[K] := by
    intro hMs
    exact hsplit (WeierstrassCurve.HasSplitMultiplicativeReduction.of_isMinimal_smul 𝒪[K]
      (C_shift.baseChange K)⁻¹ (inv_smul_smul _ _) hMs)
  have hb2_ne : (M.reduction 𝒪[K]).b₂ ≠ 0 :=
    (WeierstrassCurve.hasMultiplicativeReduction_iff_reduction_b₂_ne_zero 𝒪[K] hsingM).mp hM_mult
  have hb2_M_unit : IsUnit (M.integralModel 𝒪[K]).b₂ := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    exact hb2_ne
  obtain ⟨L, hfin, hquad, θ, hθ_root, hθ_notMem, hunram⟩ :=
    exists_quadRoot_intermediateField_unramified M hsingM hM_mult hM_not_split hb2_M_unit
  let := finiteIntermediateFieldValuativeRel K (SeparableClosure K) L
  let := finiteIntermediateFieldTopology K (SeparableClosure K) L
  have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) L
  have : ValuativeExtension K L :=
    finiteIntermediateField_valuativeExtension K (SeparableClosure K) L
  let D_EM : WeierstrassCurve.VariableChange K := C_shift.baseChange K * CE
  have hD_EM : D_EM • E = M := by rw [mul_smul, hCE]
  exact lem_mult_nonsplit_step E M hc4 hH_not_pg hsplit D_EM hD_EM hsingM hM_mult
    hb2_ne hb2_M_unit θ hθ_root hθ_notMem hunram

namespace Impl

/-- **Lemma 3.3 (`lem_mult`).** If `E` is an elliptic curve over a local field `K` of
characteristic zero with `E.c₄ ≠ 0`, then `hessian E` is elliptic, potential bad reduction of `E`
implies potential bad reduction of `hessian E`, and multiplicative reduction of `E` implies
multiplicative reduction of `hessian E` with the same split/non-split status. -/
theorem lem_mult {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (E : WeierstrassCurve K) [E.IsElliptic] (hc4 : E.c₄ ≠ 0) :
    ∃ (_ : (hessian E).IsElliptic),
      (¬ E.HasPotentialGoodReduction 𝒪[K] → ¬ (hessian E).HasPotentialGoodReduction 𝒪[K]) ∧
      ((E.minimal 𝒪[K]).HasMultiplicativeReduction 𝒪[K] →
        ((hessian E).minimal 𝒪[K]).HasMultiplicativeReduction 𝒪[K] ∧
        ((E.minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K] ↔
          ((hessian E).minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K])) := by
  let := normalizedNormedField K
  have := normalizedNormedField_completeSpace K
  have := normalizedNormedField_isUltrametricDist K
  have : (hessian E).IsElliptic := isElliptic_hessian E hc4
  have hpot :
      ¬ E.HasPotentialGoodReduction 𝒪[K] → ¬ (hessian E).HasPotentialGoodReduction 𝒪[K] := by
    intro hE hH
    have hj_norm := one_lt_norm_j_of_not_hasPotentialGoodReduction E hE
    have hHj_le : ‖(hessian E).j‖ ≤ 1 := by
      rw [WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j 𝒪[K]] at hH
      obtain ⟨z, hz⟩ := hH
      rw [norm_le_one_iff_mem_integer, ← hz]
      exact z.2
    have hj0 : E.j ≠ 0 := (ne_zero_and_ne_1728_of_one_lt_norm hj_norm).1
    have hj_hess : (hessian E).j = -(E.j - 6912) ^ 3 / (27 * E.j ^ 2) := j_hessian E hc4
    have hrel : -(E.j - 6912) ^ 3 = (27 : K) * (hessian E).j * E.j ^ 2 := by
      rw [hj_hess]; field_simp [hj0]
    have hnorm_sub : ‖E.j - 6912‖ = ‖E.j‖ := by
      have h6912 : ‖(6912 : K)‖ < ‖E.j‖ :=
        (IsUltrametricDist.norm_natCast_le_one K 6912).trans_lt hj_norm
      rw [sub_eq_add_neg,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using h6912.ne'),
        norm_neg, max_eq_left h6912.le]
    have hLHS : ‖-(E.j - 6912) ^ 3‖ = ‖E.j‖ ^ 3 := by rw [norm_neg, norm_pow, hnorm_sub]
    have hRHS : ‖(27 : K) * (hessian E).j * E.j ^ 2‖ ≤ ‖E.j‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow]
      have h27 : ‖(27 : K)‖ * ‖(hessian E).j‖ ≤ 1 := by
        have hmul := mul_le_mul (IsUltrametricDist.norm_natCast_le_one K 27) hHj_le
          (norm_nonneg _) zero_le_one
        rwa [one_mul] at hmul
      calc ‖(27 : K)‖ * ‖(hessian E).j‖ * ‖E.j‖ ^ 2
          ≤ 1 * ‖E.j‖ ^ 2 := mul_le_mul_of_nonneg_right h27 (sq_nonneg _)
        _ = ‖E.j‖ ^ 2 := one_mul _
    have hlt : ‖E.j‖ ^ 2 < ‖E.j‖ ^ 3 := by
      have : 0 < ‖E.j‖ ^ 2 := pow_pos (lt_trans zero_lt_one hj_norm) 2
      nlinarith
    linarith [congrArg norm hrel]
  refine ⟨inferInstance, hpot, ?_⟩
  intro hmult
  by_cases hsplit : (E.minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K]
  · have hH_split := lem_mult_split E hc4 hsplit
    exact ⟨hH_split.toHasMultiplicativeReduction, ⟨fun _ => hH_split, fun _ => hsplit⟩⟩
  · have hE_not_pg : ¬ E.HasPotentialGoodReduction 𝒪[K] := fun hpg =>
      absurd ((hasPotentialGoodReduction_minimal_iff E).mpr hpg)
        hmult.not_hasPotentialGoodReduction
    exact lem_mult_nonsplit E hc4 hE_not_pg (hpot hE_not_pg) hmult hsplit

end Impl

end LemMult

end SelmerCompanions

end
