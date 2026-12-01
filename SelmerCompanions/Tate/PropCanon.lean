module

public import SelmerCompanions.Tate.CanonicalSubgroup
public import SelmerCompanions.Tate.LemMult

import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.NumberTheory.LocalField.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.NodalReduction
import TauCeti.NumberTheory.LocalField.NormedField

/-!
# Canonical Subgroups and the Hessian Isomorphism (`prop_canon`)

This file proves Proposition 3.7 (`Impl.prop_canon`): over a characteristic-zero nonarchimedean
local field `K`, if `E` and `hessian E` both have potentially multiplicative reduction, then any
`IsHessianTorsionMap` isomorphism `α : E[3] ≃+ (hessian E)[3]` maps the canonical subgroup of
`E[3]` onto the canonical subgroup of `(hessian E)[3]`.
-/

public section

noncomputable section

universe u

open TauCeti
open scoped WeierstrassCurve Classical ValuativeRel

namespace SelmerCompanions

section PropCanon

private theorem norm_sub_lt_one {M : Type*} [NormedField M] [IsUltrametricDist M]
    {x y : M} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x - y‖ < 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max x (-y)).trans_lt (by simpa [norm_neg] using max_lt hx hy)

private theorem norm_mul_lt_one_of_le_one_of_lt_one {M : Type*} [NormedField M]
    {a b : M} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]
  calc
    ‖a‖ * ‖b‖ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    _ < 1 := by simpa only [one_mul] using hb

private theorem variableChange_r_t_eq_zero_of_smul_nodal {k : Type*} [Field k]
    (C : WeierstrassCurve.VariableChange k)
    (hC : C • (⟨1, 0, 0, 0, 0⟩ : WeierstrassCurve k) = ⟨1, 0, 0, 0, 0⟩) :
    C.r = 0 ∧ C.t = 0 := by
  have h1 : (C.u : k)⁻¹ * (1 + 2 * C.s) = 1 := by
    simpa [WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val] using
      congrArg WeierstrassCurve.a₁ hC
  have h3 : (C.u : k)⁻¹ ^ 3 * (C.r + 2 * C.t) = 0 := by
    simpa [WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val] using
      congrArg WeierstrassCurve.a₃ hC
  have h4 : (C.u : k)⁻¹ ^ 4 * (-(C.t + C.r * C.s) + 3 * C.r ^ 2 - 2 * C.s * C.t) = 0 := by
    simpa [WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val] using
      congrArg WeierstrassCurve.a₄ hC
  have h6 : (C.u : k)⁻¹ ^ 6 * (C.r ^ 3 - C.t ^ 2 - C.r * C.t) = 0 := by
    simpa [WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val] using
      congrArg WeierstrassCurve.a₆ hC
  have hu1 : 1 + 2 * C.s = (C.u : k) := by
    have hmul := congrArg ((C.u : k) * ·) h1
    have hunit : (C.u : k) * (C.u : k)⁻¹ = 1 := mul_inv_cancel₀ C.u.ne_zero
    linear_combination hmul - (1 + 2 * C.s) * hunit
  have huinv : (C.u : k)⁻¹ ≠ 0 := inv_ne_zero C.u.ne_zero
  have ha3 : C.r + 2 * C.t = 0 := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 huinv)
  have ha4 : -(C.t + C.r * C.s) + 3 * C.r ^ 2 - 2 * C.s * C.t = 0 :=
    (mul_eq_zero.mp h4).resolve_left (pow_ne_zero 4 huinv)
  have ha6 : C.r ^ 3 - C.t ^ 2 - C.r * C.t = 0 :=
    (mul_eq_zero.mp h6).resolve_left (pow_ne_zero 6 huinv)
  have hr2 : C.r ^ 2 = 0 := by
    linear_combination 3 * (4 * ha6 + (C.r + 2 * C.t) * ha3) -
      2 * C.r * (2 * ha4 + (2 * C.s + 1) * ha3)
  have hr0 : C.r = 0 := sq_eq_zero_iff.mp hr2
  have htu : (C.u : k) * C.t = 0 := by
    linear_combination -C.t * hu1 - ha4 + (3 * C.r - C.s) * hr0
  exact ⟨hr0, (mul_eq_zero.mp htu).resolve_left C.u.ne_zero⟩

private theorem variableChange_r_t_lt_one_of_reduction_eq {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    {V₁ V₂ : WeierstrassCurve K} [V₁.IsElliptic] [V₁.IsMinimal 𝒪[K]] [V₂.IsMinimal 𝒪[K]]
    (hV₁ : V₁.reduction 𝒪[K] = ⟨1, 0, 0, 0, 0⟩)
    (hV₂ : V₂.reduction 𝒪[K] = ⟨1, 0, 0, 0, 0⟩)
    (D : WeierstrassCurve.VariableChange K) (hD : D • V₁ = V₂) :
    let _ := normalizedNormedField K
    have _ := normalizedNormedField_completeSpace K
    have _ := normalizedNormedField_isUltrametricDist K
    ‖(D.u : K)⁻¹‖ = 1 ∧ ‖D.r‖ < 1 ∧ ‖D.s‖ ≤ 1 ∧ ‖D.t‖ < 1 := by
  intro nK hCompK hUltraK
  obtain ⟨C, hC_eq, hC_int⟩ :=
    WeierstrassCurve.VariableChange.exists_baseChange_eq_and_smul_integralModel_eq_of_isMinimal_smul
      𝒪[K] D hD
  have hC_res : C.map (IsLocalRing.residue 𝒪[K]) • V₁.reduction 𝒪[K] = V₂.reduction 𝒪[K] := by
    rw [WeierstrassCurve.reduction, WeierstrassCurve.reduction, ← hC_int,
      WeierstrassCurve.map_variableChange]
  rw [hV₁, hV₂] at hC_res
  obtain ⟨hr_res, ht_res⟩ := variableChange_r_t_eq_zero_of_smul_nodal _ hC_res
  have hDr_eq : D.r = (C.r : K) := by rw [← hC_eq]; rfl
  have hDs_eq : D.s = (C.s : K) := by rw [← hC_eq]; rfl
  have hDt_eq : D.t = (C.t : K) := by rw [← hC_eq]; rfl
  have hDu_eq : (D.u : K) = (C.u : 𝒪[K]) := by rw [← hC_eq]; rfl
  have hDu_inv_eq : (D.u : K)⁻¹ = ((C.u⁻¹ : (𝒪[K])ˣ) : 𝒪[K]) := by
    rw [← Units.val_inv_eq_inv_val, ← hC_eq]; rfl
  have hDu_le : ‖(D.u : K)‖ ≤ 1 := by
    rw [norm_le_one_iff_mem_integer, hDu_eq]; exact (C.u : 𝒪[K]).2
  have hDu_inv_le : ‖(D.u : K)⁻¹‖ ≤ 1 := by
    rw [norm_le_one_iff_mem_integer, hDu_inv_eq]; exact ((C.u⁻¹ : (𝒪[K])ˣ) : 𝒪[K]).2
  have hDu_inv_norm : ‖(D.u : K)⁻¹‖ = 1 := by
    have hpos : 0 < ‖(D.u : K)‖ := norm_pos_iff.mpr D.u.ne_zero
    have hinv_ge : 1 ≤ ‖(D.u : K)⁻¹‖ := by
      rw [norm_inv]; exact (one_le_inv₀ hpos).mpr hDu_le
    exact le_antisymm hDu_inv_le hinv_ge
  refine ⟨hDu_inv_norm, ?_, ?_, ?_⟩
  · rw [hDr_eq, norm_lt_one_iff_mem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    exact hr_res
  · rw [norm_le_one_iff_mem_integer, hDs_eq]; exact C.s.2
  · rw [hDt_eq, norm_lt_one_iff_mem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    exact ht_res

private theorem variableChange_preserves_norm_lt_one {F M : Type u}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra F M] [ValuativeExtension F M]
    (ιM : M →ₐ[F] SeparableClosure F)
    {V₁ V₂ : WeierstrassCurve F} (D : WeierstrassCurve.VariableChange F) (hD : D • V₁ = V₂) :
    let _ := normalizedNormedField F
    have _ := normalizedNormedField_completeSpace F
    have _ := normalizedNormedField_isUltrametricDist F
    let _ := normalizedNormedField M
    have _ := normalizedNormedField_completeSpace M
    have _ := normalizedNormedField_isUltrametricDist M
    @norm F (normalizedNormedField F).toNorm (D.u : F)⁻¹ = 1 →
    @norm F (normalizedNormedField F).toNorm D.r < 1 →
    @norm F (normalizedNormedField F).toNorm D.s ≤ 1 →
    @norm F (normalizedNormedField F).toNorm D.t < 1 →
    ∀ (Q : V₁.TorsionCoeff 3) (xM yM : M)
      (hns₁ : (V₁⁄(SeparableClosure F)).toAffine.Nonsingular (ιM xM) (ιM yM)),
      V₁.pointCoeffEquiv.symm (Q : V₁.PointCoeff) = .some (ιM xM) (ιM yM) hns₁ →
      @norm M (normalizedNormedField M).toNorm xM < 1 →
      @norm M (normalizedNormedField M).toNorm yM < 1 →
      ∃ (X_M Y_M : M)
        (hns₂ : (V₂⁄(SeparableClosure F)).toAffine.Nonsingular (ιM X_M) (ιM Y_M)),
        V₂.pointCoeffEquiv.symm
            ((variableChangeTorsionCoeffEquiv V₁ V₂ D hD 3 Q : V₂.TorsionCoeff 3) :
              V₂.PointCoeff) =
          .some (ιM X_M) (ιM Y_M) hns₂ ∧
        @norm M (normalizedNormedField M).toNorm X_M < 1 ∧
        @norm M (normalizedNormedField M).toNorm Y_M < 1 := by
  intro nF hCompF hUltraF nM hCompM hUltraM hDu hDr hDs hDt Q xM yM hns₁ hQ hxM hyM
  let u₁ : M := algebraMap F M (D.u : F)⁻¹
  let rM : M := algebraMap F M D.r
  let sM : M := algebraMap F M D.s
  let tM : M := algebraMap F M D.t
  let X_M : M := u₁ ^ 2 * (xM - rM)
  let Y_M : M := u₁ ^ 3 * (yM - sM * (xM - rM) - tM)
  have hD_sep : (D • V₁)⁄(SeparableClosure F) = V₂⁄(SeparableClosure F) := by rw [hD]
  have hpt := pointCoeffEquiv_symm_variableChangeTorsionCoeffEquiv V₁ V₂ D hD 3 Q
  rw [hQ, WeierstrassCurve.pointEquivVariableChange_symm_some, addEquiv_cast_some hD_sep] at hpt
  rcases h_some : V₂.pointCoeffEquiv.symm
      ((variableChangeTorsionCoeffEquiv V₁ V₂ D hD 3 Q : V₂.TorsionCoeff 3) :
        V₂.PointCoeff) with _ | ⟨X', Y', hns'⟩
  · rw [h_some] at hpt; exact absurd hpt (by simp)
  · rw [h_some, WeierstrassCurve.Affine.Point.some.injEq] at hpt
    have hu_inv_alg : ιM u₁ = (ιM (algebraMap F M (D.u : F)))⁻¹ := by
      dsimp only [u₁]; rw [map_inv₀, map_inv₀]
    have hX_eq : X' = ιM X_M := by
      rw [hpt.1]
      simp only [WeierstrassCurve.VariableChange.baseChange,
        WeierstrassCurve.VariableChange.inv_def, WeierstrassCurve.VariableChange.map_u,
        WeierstrassCurve.VariableChange.map_r, Units.coe_map, MonoidHom.coe_ofClass,
        Units.val_inv_eq_inv_val, X_M, map_sub, map_mul, map_pow, hu_inv_alg, rM,
        ← AlgHom.commutes ιM]
      ring
    have hY_eq : Y' = ιM Y_M := by
      rw [hpt.2]
      simp only [WeierstrassCurve.VariableChange.baseChange,
        WeierstrassCurve.VariableChange.inv_def, WeierstrassCurve.VariableChange.map_u,
        WeierstrassCurve.VariableChange.map_r, WeierstrassCurve.VariableChange.map_s,
        WeierstrassCurve.VariableChange.map_t, Units.coe_map, MonoidHom.coe_ofClass,
        Units.val_inv_eq_inv_val, Y_M, map_sub, map_mul, map_pow, hu_inv_alg, rM, sM, tM,
        ← AlgHom.commutes ιM]
      ring
    have hns₂ : (V₂⁄(SeparableClosure F)).toAffine.Nonsingular (ιM X_M) (ιM Y_M) := by
      rw [← hX_eq, ← hY_eq]; exact hns'
    have hu₁_le : @norm M nM.toNorm u₁ ≤ 1 :=
      (algHom_norm_le_one_iff (Algebra.ofId F M) (D.u : F)⁻¹).mpr hDu.le
    have hu₁_sq : @norm M nM.toNorm (u₁ ^ 2) ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu₁_le
    have hu₁_cu : @norm M nM.toNorm (u₁ ^ 3) ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu₁_le
    have hx_sub : @norm M nM.toNorm (xM - rM) < 1 :=
      norm_sub_lt_one hxM ((algHom_norm_lt_one_iff (Algebra.ofId F M) D.r).mpr hDr)
    have hX_lt : @norm M nM.toNorm X_M < 1 :=
      norm_mul_lt_one_of_le_one_of_lt_one hu₁_sq hx_sub
    have hs_mul_lt : @norm M nM.toNorm (sM * (xM - rM)) < 1 :=
      norm_mul_lt_one_of_le_one_of_lt_one
        ((algHom_norm_le_one_iff (Algebra.ofId F M) D.s).mpr hDs) hx_sub
    have hy_sub : @norm M nM.toNorm (yM - sM * (xM - rM) - tM) < 1 :=
      norm_sub_lt_one (norm_sub_lt_one hyM hs_mul_lt)
        ((algHom_norm_lt_one_iff (Algebra.ofId F M) D.t).mpr hDt)
    have hY_lt : @norm M nM.toNorm Y_M < 1 :=
      norm_mul_lt_one_of_le_one_of_lt_one hu₁_cu hy_sub
    refine ⟨X_M, Y_M, hns₂, ?_, hX_lt, hY_lt⟩
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hX_eq, hY_eq⟩

private theorem tateHessianChange_coords_of_some {F M : Type u}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    [Field M] [Algebra F M] (ιM : M →ₐ[F] SeparableClosure F)
    (q : Fˣ) (hq : @norm F (normalizedNormedField F).toNorm (q.val : F) < 1)
    (H_tate : WeierstrassCurve F)
    (hH_tate :
      let _ := normalizedNormedField F
      have _ := normalizedNormedField_completeSpace F
      have _ := normalizedNormedField_isUltrametricDist F
      tateHessianChange (tateCurveAt q hq) • hessian (tateCurveAt q hq) = H_tate)
    (α_Eq :
      let _ := normalizedNormedField F
      have _ := normalizedNormedField_completeSpace F
      have _ := normalizedNormedField_isUltrametricDist F
      (tateCurveAt q hq).TorsionCoeff 3 ≃+ (hessian (tateCurveAt q hq)).TorsionCoeff 3)
    (hα_Eq :
      let _ := normalizedNormedField F
      have _ := normalizedNormedField_completeSpace F
      have _ := normalizedNormedField_isUltrametricDist F
      IsHessianTorsionMap (tateCurveAt q hq) α_Eq)
    (P_q :
      let _ := normalizedNormedField F
      have _ := normalizedNormedField_completeSpace F
      have _ := normalizedNormedField_isUltrametricDist F
      (tateCurveAt q hq).TorsionCoeff 3)
    (xM yM : M)
    (hns :
      let _ := normalizedNormedField F
      have _ := normalizedNormedField_completeSpace F
      have _ := normalizedNormedField_isUltrametricDist F
      ((tateCurveAt q hq)⁄(SeparableClosure F)).toAffine.Nonsingular (ιM xM) (ιM yM))
    (hP_q :
      let _ := normalizedNormedField F
      have _ := normalizedNormedField_completeSpace F
      have _ := normalizedNormedField_isUltrametricDist F
      (tateCurveAt q hq).pointCoeffEquiv.symm (P_q : (tateCurveAt q hq).PointCoeff) =
        .some (ιM xM) (ιM yM) hns)
    (hdenom_ne : 1 + 12 * xM ≠ 0) :
    let _ := normalizedNormedField F
    have _ := normalizedNormedField_completeSpace F
    have _ := normalizedNormedField_isUltrametricDist F
    let E_q := tateCurveAt q hq
    ∃ hns_t : (H_tate⁄(SeparableClosure F)).toAffine.Nonsingular
        (ιM (-3 * algebraMap F M E_q.c₄ ^ 2 * xM / (1 + 12 * xM)))
        (ιM (-3 * algebraMap F M E_q.c₄ ^ 2 * yM / (1 + 12 * xM))),
      H_tate.pointCoeffEquiv.symm
          ((variableChangeTorsionCoeffEquiv (hessian E_q) H_tate (tateHessianChange E_q)
            hH_tate 3 (α_Eq P_q) : H_tate.TorsionCoeff 3) : H_tate.PointCoeff) =
        .some (ιM (-3 * algebraMap F M E_q.c₄ ^ 2 * xM / (1 + 12 * xM)))
          (ιM (-3 * algebraMap F M E_q.c₄ ^ 2 * yM / (1 + 12 * xM))) hns_t := by
  let _ := normalizedNormedField F
  have _ := normalizedNormedField_completeSpace F
  have _ := normalizedNormedField_isUltrametricDist F
  set E_q := tateCurveAt q hq
  let c4M : M := algebraMap F M E_q.c₄
  let denom : M := 1 + 12 * xM
  let X_t : M := -3 * c4M ^ 2 * xM / denom
  let Y_t : M := -3 * c4M ^ 2 * yM / denom
  have _ := charZero_of_injective_algebraMap F M
  obtain ⟨x', y', hx', hα_pt, heq1, heq2⟩ := hα_Eq P_q (ιM xM) (ιM yM) hns hP_q
  have ha1 : E_q.a₁ = 1 := tateCurveAt_a₁ q hq
  have ha2 : E_q.a₂ = 0 := tateCurveAt_a₂ q hq
  have ha3 : E_q.a₃ = 0 := tateCurveAt_a₃ q hq
  have hb2 : E_q.b₂ = 1 := by rw [WeierstrassCurve.b₂, ha1, ha2]; ring
  have hι_denom_eq : (12 : SeparableClosure F) * ιM xM + algebraMap F (SeparableClosure F) E_q.b₂ =
      ιM denom := by
    rw [hb2, map_one]; simp only [denom, map_add, map_one, map_mul, map_ofNat]; ring
  have hι_denom_ne : ιM denom ≠ 0 := (map_ne_zero ιM).mpr hdenom_ne
  have hc4_sep : algebraMap F (SeparableClosure F) E_q.c₄ = ιM c4M :=
    (AlgHom.commutes ιM E_q.c₄).symm
  have hc4_ι : algebraMap F (SeparableClosure F) (E_q.c₄ ^ 2) = ιM (c4M ^ 2) := by
    rw [map_pow, hc4_sep, map_pow]
  have hx'_eq : x' = ιM (c4M ^ 2 / denom) := by
    rw [hι_denom_eq, hc4_ι] at heq1
    apply mul_left_cancel₀ hι_denom_ne
    rw [heq1, ← map_mul, mul_div_cancel₀ _ hdenom_ne]
  have hy'_eq : y' = ιM (24 * c4M ^ 2 * (yM + xM / 2) / denom) := by
    rw [hι_denom_eq, hc4_ι, ha1, ha3, map_one, map_zero, one_mul, add_zero] at heq2
    apply mul_left_cancel₀ hι_denom_ne
    rw [heq2, ← map_mul, mul_div_cancel₀ _ hdenom_ne]
    simp only [map_mul, map_add, map_div₀, map_ofNat]
  have hH_sep : (tateHessianChange E_q • hessian E_q)⁄(SeparableClosure F) =
      H_tate⁄(SeparableClosure F) := by rw [hH_tate]
  have hpt_tate := pointCoeffEquiv_symm_variableChangeTorsionCoeffEquiv (hessian E_q) H_tate
    (tateHessianChange E_q) hH_tate 3 (α_Eq P_q)
  rw [hα_pt, WeierstrassCurve.pointEquivVariableChange_symm_some,
    addEquiv_cast_some hH_sep] at hpt_tate
  rcases h_some : H_tate.pointCoeffEquiv.symm
      ((variableChangeTorsionCoeffEquiv (hessian E_q) H_tate (tateHessianChange E_q)
        hH_tate 3 (α_Eq P_q) : H_tate.TorsionCoeff 3) : H_tate.PointCoeff) with _ | ⟨Xt', Yt', hns'⟩
  · rw [h_some] at hpt_tate; exact absurd hpt_tate (by simp)
  · rw [h_some, WeierstrassCurve.Affine.Point.some.injEq] at hpt_tate
    have hdenom_alg : ιM denom = 1 + 12 * ιM xM := by
      simp only [denom, map_add, map_one, map_mul, map_ofNat]
    have hX_eq : Xt' = ιM X_t := by
      rw [hpt_tate.1, hx'_eq]
      simp only [tateHessianChange, WeierstrassCurve.VariableChange.baseChange,
        WeierstrassCurve.VariableChange.inv_def, WeierstrassCurve.VariableChange.map_u,
        WeierstrassCurve.VariableChange.map_r, Units.coe_map, MonoidHom.coe_ofClass,
        Units.val_inv_eq_inv_val, Units.val_mk0,
        X_t, map_div₀, map_pow, map_neg, map_mul, map_ofNat, ← hc4_sep]
      field_simp [hι_denom_ne]
      rw [hdenom_alg]; ring
    have hY_eq : Yt' = ιM Y_t := by
      rw [hpt_tate.2, hx'_eq, hy'_eq]
      simp only [tateHessianChange, WeierstrassCurve.VariableChange.baseChange,
        WeierstrassCurve.VariableChange.inv_def, WeierstrassCurve.VariableChange.map_u,
        WeierstrassCurve.VariableChange.map_r, WeierstrassCurve.VariableChange.map_s,
        WeierstrassCurve.VariableChange.map_t, Units.coe_map, MonoidHom.coe_ofClass,
        Units.val_inv_eq_inv_val, Units.val_mk0,
        Y_t, map_div₀, map_pow, map_neg, map_mul, map_add, map_zero, map_one,
        map_ofNat, ← hc4_sep]
      field_simp [hι_denom_ne]
      rw [hdenom_alg]; ring
    have hns_t : (H_tate⁄(SeparableClosure F)).toAffine.Nonsingular (ιM X_t) (ιM Y_t) := by
      rw [← hX_eq, ← hY_eq]; exact hns'
    refine ⟨hns_t, ?_⟩
    rw [h_some, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hX_eq, hY_eq⟩

private theorem tateHessianChange_preserves_norm_lt_one {F M : Type u}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra F M] [ValuativeExtension F M]
    (ιM : M →ₐ[F] SeparableClosure F)
    (q : Fˣ) (hq : @norm F (normalizedNormedField F).toNorm (q.val : F) < 1)
    (H_tate : WeierstrassCurve F)
    (hH_tate :
      let _ := normalizedNormedField F
      have _ := normalizedNormedField_completeSpace F
      have _ := normalizedNormedField_isUltrametricDist F
      tateHessianChange (tateCurveAt q hq) • hessian (tateCurveAt q hq) = H_tate)
    (α_Eq :
      let _ := normalizedNormedField F
      have _ := normalizedNormedField_completeSpace F
      have _ := normalizedNormedField_isUltrametricDist F
      (tateCurveAt q hq).TorsionCoeff 3 ≃+ (hessian (tateCurveAt q hq)).TorsionCoeff 3)
    (hα_Eq :
      let _ := normalizedNormedField F
      have _ := normalizedNormedField_completeSpace F
      have _ := normalizedNormedField_isUltrametricDist F
      IsHessianTorsionMap (tateCurveAt q hq) α_Eq) :
    let _ := normalizedNormedField F
    have _ := normalizedNormedField_completeSpace F
    have _ := normalizedNormedField_isUltrametricDist F
    let _ := normalizedNormedField M
    have _ := normalizedNormedField_completeSpace M
    have _ := normalizedNormedField_isUltrametricDist M
    let E_q := tateCurveAt q hq
    ∀ (P_q : E_q.TorsionCoeff 3) (xM yM : M)
      (hns : (E_q⁄(SeparableClosure F)).toAffine.Nonsingular (ιM xM) (ιM yM)),
      E_q.pointCoeffEquiv.symm (P_q : E_q.PointCoeff) = .some (ιM xM) (ιM yM) hns →
      @norm M (normalizedNormedField M).toNorm xM < 1 →
      @norm M (normalizedNormedField M).toNorm yM < 1 →
      ∃ (X_t Y_t : M)
        (hns_t : (H_tate⁄(SeparableClosure F)).toAffine.Nonsingular (ιM X_t) (ιM Y_t)),
        H_tate.pointCoeffEquiv.symm
            ((variableChangeTorsionCoeffEquiv (hessian E_q) H_tate (tateHessianChange E_q)
              hH_tate 3 (α_Eq P_q) : H_tate.TorsionCoeff 3) : H_tate.PointCoeff) =
          .some (ιM X_t) (ιM Y_t) hns_t ∧
        @norm M (normalizedNormedField M).toNorm X_t < 1 ∧
        @norm M (normalizedNormedField M).toNorm Y_t < 1 := by
  intro nF hCompF hUltraF nM hCompM hUltraM E_q P_q xM yM hns hP_q hxM hyM
  let denom : M := 1 + 12 * xM
  have h12x_lt : @norm M nM.toNorm (12 * xM) < @norm M nM.toNorm (1 : M) := by
    rw [norm_one]
    exact norm_mul_lt_one_of_le_one_of_lt_one (IsUltrametricDist.norm_natCast_le_one _ 12) hxM
  have hdenom_norm : @norm M nM.toNorm denom = 1 := by
    dsimp only [denom]
    rw [add_comm 1 (12 * xM), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h12x_lt.ne,
      max_eq_right h12x_lt.le, norm_one]
  have hdenom_ne : denom ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hdenom_norm; norm_num at hdenom_norm
  obtain ⟨hns_t, hpt⟩ :=
    tateHessianChange_coords_of_some ιM q hq H_tate hH_tate α_Eq hα_Eq P_q xM yM hns hP_q hdenom_ne
  let c4M : M := algebraMap F M E_q.c₄
  have hc4_norm : @norm F nF.toNorm E_q.c₄ = 1 := norm_tateCurveAt_c₄ q hq
  have hc4M_le : @norm M nM.toNorm c4M ≤ 1 :=
    (algHom_norm_le_one_iff (Algebra.ofId F M) E_q.c₄).mpr hc4_norm.le
  have h3c4_le : @norm M nM.toNorm (-3 * c4M ^ 2) ≤ 1 := by
    rw [norm_mul, norm_neg, norm_pow]
    exact (mul_le_mul (IsUltrametricDist.norm_natCast_le_one _ 3)
      (pow_le_one₀ (norm_nonneg _) hc4M_le) (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hdiv_lt : ∀ z : M, @norm M nM.toNorm z < 1 →
      @norm M nM.toNorm (-3 * c4M ^ 2 * z / denom) < 1 := by
    intro z hz
    rw [norm_div, hdenom_norm, div_one]
    exact norm_mul_lt_one_of_le_one_of_lt_one h3c4_le hz
  exact ⟨_, _, hns_t, hpt, hdiv_lt xM hxM, hdiv_lt yM hyM⟩

private theorem prop_canon_tate_step {F : Type*}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    (q q_H : Fˣ) :
    let _ := normalizedNormedField F
    have _ := normalizedNormedField_completeSpace F
    have _ := normalizedNormedField_isUltrametricDist F
    ∀ (hq : ‖(q.val : F)‖ < 1) (hq_H : ‖(q_H.val : F)‖ < 1)
      (H_tate : WeierstrassCurve F)
      (hH_tate : tateHessianChange (tateCurveAt q hq) • hessian (tateCurveAt q hq) = H_tate)
      (U : WeierstrassCurve.VariableChange F) (hU : U • H_tate = tateCurveAt q_H hq_H),
      (‖(U.u : F)⁻¹‖ = 1 ∧ ‖U.r‖ < 1 ∧ ‖U.s‖ ≤ 1 ∧ ‖U.t‖ < 1) →
      ∀ (α_Eq : (tateCurveAt q hq).TorsionCoeff 3 ≃+
        (hessian (tateCurveAt q hq)).TorsionCoeff 3),
      IsHessianTorsionMap (tateCurveAt q hq) α_Eq →
      ∀ (P_q : (tateCurveAt q hq).TorsionCoeff 3),
      ¬ InCanonicalSubgroup (tateCurveAt q hq) 3 P_q →
      let E_q := tateCurveAt q hq
      let E_qH := tateCurveAt q_H hq_H
      ¬ InCanonicalSubgroup E_qH 3
          (variableChangeTorsionCoeffEquiv H_tate E_qH U hU 3
            (variableChangeTorsionCoeffEquiv (hessian E_q) H_tate (tateHessianChange E_q)
              hH_tate 3 (α_Eq P_q))) := by
  intro _ _ _ hq hq_H H_tate hH_tate U hU hU_norms α_Eq hα_Eq P_q hnot_Pq E_q E_qH
  have : E_q.IsElliptic := isElliptic_tateCurveAt q hq
  have : E_qH.IsElliptic := isElliptic_tateCurveAt q_H hq_H
  obtain ⟨M, _hM_fin, xM, yM, hnsM, hP_q_eq, hxM, hyM⟩ :=
    tateCurveAt_three_torsion_node_of_not_inCanonicalSubgroup q hq P_q hnot_Pq
  let _ := finiteIntermediateFieldValuativeRel F (SeparableClosure F) M
  let _ := finiteIntermediateFieldTopology F (SeparableClosure F) M
  have _ := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure F) M
  have _ : ValuativeExtension F M := finiteIntermediateField_valuativeExtension F _ M
  obtain ⟨X_t, Y_t, hns_t, hQt_eq, hXt_lt, hYt_lt⟩ :=
    tateHessianChange_preserves_norm_lt_one M.val q hq H_tate hH_tate α_Eq hα_Eq
      P_q xM yM hnsM hP_q_eq hxM hyM
  obtain ⟨hUu, hUr, hUs, hUt⟩ := hU_norms
  obtain ⟨X_H, Y_H, hns_H, hQH_eq, hXH_lt, hYH_lt⟩ :=
    variableChange_preserves_norm_lt_one M.val U hU hUu hUr hUs hUt
      (variableChangeTorsionCoeffEquiv (hessian E_q) H_tate (tateHessianChange E_q) hH_tate 3
        (α_Eq P_q))
      X_t Y_t hns_t hQt_eq hXt_lt hYt_lt
  exact not_inCanonicalSubgroup_of_norm_lt_one q_H hq_H M.val (by norm_num) _
    hQH_eq hXH_lt hYH_lt

private theorem exists_tate_model_hessian {F : Type*}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    (E_F : WeierstrassCurve F) [E_F.IsElliptic] [(hessian E_F).IsElliptic] :
    let _ := normalizedNormedField F
    have _ := normalizedNormedField_completeSpace F
    have _ := normalizedNormedField_isUltrametricDist F
    ∀ (q : Fˣ) (hq : ‖(q : F)‖ < 1) (C_E : WeierstrassCurve.VariableChange F),
      C_E • tateCurveAt q hq = E_F →
      let E_q := tateCurveAt q hq
      let H_tate := tateHessianChange E_q • hessian E_q
      ∃ (q_H : Fˣ) (hq_H : ‖(q_H : F)‖ < 1) (U : WeierstrassCurve.VariableChange F),
        H_tate.IsElliptic ∧ U • H_tate = tateCurveAt q_H hq_H ∧
        (‖(U.u : F)⁻¹‖ = 1 ∧ ‖U.r‖ < 1 ∧ ‖U.s‖ ≤ 1 ∧ ‖U.t‖ < 1) := by
  intro nF hCompF hUltraF q hq C_E hC_E E_q H_tate
  have : E_q.IsElliptic := isElliptic_tateCurveAt q hq
  have hc4_Eq_norm : @norm F nF.toNorm E_q.c₄ = 1 := norm_tateCurveAt_c₄ q hq
  have hc4_Eq : E_q.c₄ ≠ 0 := by
    intro h0; have h0' := hc4_Eq_norm; rw [h0, norm_zero] at h0'; norm_num at h0'
  have : (hessian E_q).IsElliptic := isElliptic_hessian E_q hc4_Eq
  obtain ⟨hHt_min, hHt_ell, hHt_res, hHt_split⟩ := tateHessianChange_isMinimal_reduction q hq
  have : H_tate.IsMinimal 𝒪[F] := hHt_min
  have hHE_split : ((hessian E_F).minimal 𝒪[F]).HasSplitMultiplicativeReduction 𝒪[F] := by
    obtain ⟨CH, hCH⟩ := (hessian E_F).exists_smul_eq_minimal 𝒪[F]
    have hHt_smul : (CH * ⟨C_E.u ^ 3, 0, 0, 0⟩ * (tateHessianChange E_q)⁻¹) • H_tate =
        (hessian E_F).minimal 𝒪[F] := by
      rw [mul_smul, mul_smul]
      dsimp only [H_tate]
      rw [inv_smul_smul, ← hessian_smul, hC_E, hCH]
    exact WeierstrassCurve.HasSplitMultiplicativeReduction.of_isMinimal_smul 𝒪[F] _ hHt_smul
      hHt_split
  obtain ⟨q_H, hq_H, C_H, hC_H⟩ :=
    exists_tateCurve_iso_of_hasSplitMultiplicativeReduction (hessian E_F) hHE_split
  let E_qH : WeierstrassCurve F := tateCurveAt q_H hq_H
  have : E_qH.IsElliptic := isElliptic_tateCurveAt q_H hq_H
  obtain ⟨hEqH_min, hEqH_res, -⟩ := tateCurveAt_isMinimal_and_reduction_eq q_H hq_H
  have : E_qH.IsMinimal 𝒪[F] := hEqH_min
  let U : WeierstrassCurve.VariableChange F :=
    C_H⁻¹ * ⟨C_E.u ^ 3, 0, 0, 0⟩ * (tateHessianChange E_q)⁻¹
  have hU : U • H_tate = E_qH := by
    dsimp only [U, H_tate]
    rw [mul_smul, mul_smul, inv_smul_smul, ← hessian_smul, hC_E, ← hC_H, inv_smul_smul]
  exact ⟨q_H, hq_H, U, hHt_ell, hU,
    variableChange_r_t_lt_one_of_reduction_eq hHt_res hEqH_res U hU⟩

private theorem iff_of_not_imp_not_of_card_eq {A B : Type*} (α : A ≃ B)
    (P : A → Prop) (Q : B → Prop)
    (hcardA : Nat.card A = 9) (hcardB : Nat.card B = 9)
    (hcardP : Nat.card { a : A // P a } = 3) (hcardQ : Nat.card { b : B // Q b } = 3)
    (hfwd : ∀ a : A, ¬ P a → ¬ Q (α a)) :
    ∀ a : A, P a ↔ Q (α a) := by
  classical
  have hfinA : Finite A := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card A)).2
  have hfinB : Finite B := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card B)).2
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  have hcard_complA : Nat.card { a : A // ¬ P a } = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardA, hcardP]
  have hcard_complB : Nat.card { b : B // ¬ Q b } = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardB, hcardQ]
  let f : { a : A // ¬ P a } → { b : B // ¬ Q b } := fun a => ⟨α a.1, hfwd a.1 a.2⟩
  have hf_inj : Function.Injective f := fun a₁ a₂ h =>
    Subtype.ext (α.injective (congrArg Subtype.val h))
  have hf_bij : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [hcard_complA, hcard_complB]⟩
  intro a
  rw [← not_iff_not]
  refine ⟨hfwd a, fun hnotB => ?_⟩
  obtain ⟨a', ha'⟩ := hf_bij.2 ⟨α a, hnotB⟩
  rw [← α.injective (congrArg Subtype.val ha')]
  exact a'.2

namespace Impl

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
      InCanonicalSubgroup E 3 P ↔ InCanonicalSubgroup (hessian E) 3 (α P) := by
  obtain ⟨F, _hF_fin, q, hq, C_E, -, hC_E⟩ :=
    exists_finiteIntermediateField_tateCurve_iso_of_not_hasPotentialGoodReduction E hE
  let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) F
  let _ := finiteIntermediateFieldTopology K (SeparableClosure K) F
  have _ := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) F
  have _ : ValuativeExtension K F := finiteIntermediateField_valuativeExtension K _ F
  have _ := charZero_of_injective_algebraMap K F
  have : (hessian (E⁄F)).IsElliptic := by rw [hessian_baseChange]; infer_instance
  let _ := normalizedNormedField F
  have _ := normalizedNormedField_completeSpace F
  have _ := normalizedNormedField_isUltrametricDist F
  let E_q := tateCurveAt q hq
  let H_tate := tateHessianChange E_q • hessian E_q
  obtain ⟨q_H, hq_H, U, hHt_ell, hU, hU_norms⟩ := exists_tate_model_hessian (E⁄F) q hq C_E hC_E
  have : H_tate.IsElliptic := hHt_ell
  have : (hessian E_q).IsElliptic :=
    (inv_smul_smul (tateHessianChange E_q) (hessian E_q)) ▸
      (inferInstance : ((tateHessianChange E_q)⁻¹ • H_tate).IsElliptic)
  have : E_q.IsElliptic := isElliptic_tateCurveAt q hq
  have : (tateCurveAt q_H hq_H).IsElliptic := isElliptic_tateCurveAt q_H hq_H
  let τ : SeparableClosure K →ₐ[K] SeparableClosure F := IsSepClosed.lift
  let eE := AddEquiv.ofBijective (E.torsionCoeffBaseChange τ 3)
    (torsionCoeffBaseChange_bijective_three E τ)
  let eH := (AddEquiv.ofBijective ((hessian E).torsionCoeffBaseChange τ 3)
    (torsionCoeffBaseChange_bijective_three (hessian E) τ)).trans
    (AddEquiv.cast (M := fun V : WeierstrassCurve F => V.TorsionCoeff 3)
      (hessian_baseChange E).symm)
  let α_Eq : E_q.TorsionCoeff 3 ≃+ (hessian E_q).TorsionCoeff 3 :=
    (variableChangeTorsionCoeffEquiv E_q (E⁄F) C_E hC_E 3).trans
      ((eE.symm.trans (α.trans eH)).trans
        (variableChangeTorsionCoeffEquiv (hessian E_q) (hessian (E⁄F))
          ⟨C_E.u ^ 3, 0, 0, 0⟩ (by rw [← hessian_smul, hC_E]) 3).symm)
  have hα_Eq : IsHessianTorsionMap E_q α_Eq :=
    isHessianTorsionMap_of_smul C_E hC_E (isHessianTorsionMap_baseChange E τ hα)
  have hfwd_compl : ∀ P : E.TorsionCoeff 3,
      ¬ InCanonicalSubgroup E 3 P → ¬ InCanonicalSubgroup (hessian E) 3 (α P) := by
    intro P hnotP hcanonH
    let e_CE := variableChangeTorsionCoeffEquiv E_q (E⁄F) C_E hC_E 3
    let e_CE3 := variableChangeTorsionCoeffEquiv (hessian E_q) (hessian (E⁄F))
      ⟨C_E.u ^ 3, 0, 0, 0⟩ (by rw [← hessian_smul, hC_E]) 3
    let P_q : E_q.TorsionCoeff 3 := e_CE.symm (eE P)
    have hnot_Pq : ¬ InCanonicalSubgroup E_q 3 P_q := by
      intro hPq
      apply hnotP
      rw [inCanonicalSubgroup_iff_baseChange F τ E 3 P]
      change InCanonicalSubgroup (E⁄F) 3 (eE P)
      rw [← e_CE.apply_symm_apply (eE P), ← inCanonicalSubgroup_of_smul C_E hC_E 3]
      exact hPq
    have hnot_QH :=
      prop_canon_tate_step q q_H hq hq_H H_tate rfl U hU hU_norms α_Eq hα_Eq P_q hnot_Pq
    apply hnot_QH
    rw [← inCanonicalSubgroup_of_smul U hU 3,
      ← inCanonicalSubgroup_of_smul (tateHessianChange E_q) rfl 3,
      show α_Eq P_q = e_CE3.symm (eH (α P)) from by
        dsimp only [α_Eq, P_q, AddEquiv.trans_apply]
        rw [(variableChangeTorsionCoeffEquiv E_q (E⁄F) C_E hC_E 3).apply_symm_apply,
          eE.symm_apply_apply],
      inCanonicalSubgroup_of_smul ⟨C_E.u ^ 3, 0, 0, 0⟩ (by rw [← hessian_smul, hC_E]) 3]
    change InCanonicalSubgroup (hessian (E⁄F)) 3 (e_CE3 (e_CE3.symm (eH (α P))))
    rw [e_CE3.apply_symm_apply]
    dsimp only [eH, AddEquiv.trans_apply]
    rw [← inCanonicalSubgroup_cast (hessian_baseChange E).symm 3]
    change InCanonicalSubgroup ((hessian E)⁄F) 3 ((hessian E).torsionCoeffBaseChange τ 3 (α P))
    rw [← inCanonicalSubgroup_iff_baseChange F τ (hessian E) 3 (α P)]
    exact hcanonH
  have hcardE_tot : Nat.card (E.TorsionCoeff 3) = 9 := by
    simpa using WeierstrassCurve.natCard_torsionCoeff E (m := 3)
      (isUnit_iff_ne_zero.mpr (by norm_num))
  have hcardH_tot : Nat.card ((hessian E).TorsionCoeff 3) = 9 := by
    simpa using WeierstrassCurve.natCard_torsionCoeff (hessian E) (m := 3)
      (isUnit_iff_ne_zero.mpr (by norm_num))
  exact iff_of_not_imp_not_of_card_eq α.toEquiv
    (InCanonicalSubgroup E 3) (InCanonicalSubgroup (hessian E) 3)
    hcardE_tot hcardH_tot
    (card_inCanonicalSubgroup_eq_three_of_not_hasPotentialGoodReduction E hE)
    (card_inCanonicalSubgroup_eq_three_of_not_hasPotentialGoodReduction (hessian E) hH)
    hfwd_compl

end Impl

end PropCanon

end SelmerCompanions

end
