module

public import SelmerCompanions.Defs
public import SelmerCompanions.Hessian
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction

import Mathlib.FieldTheory.IsSepClosed

/-!
# Variable Change and Torsion Transport Helpers

Shared cast lemmas, `variableChangePointCoeffEquiv`, `variableChangeTorsionCoeffEquiv`,
equivariance and base-change compatibility for `IsHessianTorsionMap`, and `SeparableClosure`
embedding bijectivity.
-/

public section

noncomputable section

open TauCeti
open scoped TauCeti WeierstrassCurve Classical Polynomial ValuativeRel

namespace SelmerCompanions

section VariableChangeTorsion

/-- Base-changing a Weierstrass curve to its own base ring is the identity. -/
theorem weierstrassCurve_baseChange_self {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    W⁄R = W := by
  change W.map (algebraMap R R) = W
  exact W.map_id

/-- Transporting the zero point across an equality of Weierstrass curves gives zero. -/
theorem cast_point_zero {F : Type*} [Field F] {V₁ V₂ : WeierstrassCurve F}
    (hV : V₁ = V₂) {hP : V₁.toAffine.Point = V₂.toAffine.Point} :
    cast hP (WeierstrassCurve.Affine.Point.zero : V₁.toAffine.Point) =
      WeierstrassCurve.Affine.Point.zero := by
  subst hV; rfl

/-- Evaluating `AddEquiv.cast` on `.some x y hns` preserves `(x, y)` coordinates. -/
theorem addEquiv_cast_some {F : Type*} [Field F]
    {instA : ∀ V : WeierstrassCurve F, Add V.toAffine.Point} {V₁ V₂ : WeierstrassCurve F}
    (hV : V₁ = V₂) (x y : F) (hns : V₁.toAffine.Nonsingular x y) :
    @AddEquiv.cast (WeierstrassCurve F) (fun V => V.toAffine.Point) instA V₁ V₂ hV
        (.some x y hns) =
      .some x y (hV ▸ hns) := by
  subst hV; rfl

/-- Evaluating `AddEquiv.cast` on `0` yields `0`. -/
theorem addEquiv_cast_zero {F : Type*} [Field F]
    {instA : ∀ V : WeierstrassCurve F, Add V.toAffine.Point} {V₁ V₂ : WeierstrassCurve F}
    (hV : V₁ = V₂) :
    @AddEquiv.cast (WeierstrassCurve F) (fun V => V.toAffine.Point) instA V₁ V₂ hV 0 = 0 := by
  subst hV; rfl

/-- Point mapping along an algebra homomorphism commutes with `AddEquiv.cast` on base-changed
Weierstrass curves. -/
theorem point_map_addEquiv_cast {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] {V₁ V₂ : WeierstrassCurve K} (hV : V₁ = V₂)
    (φ : L →ₐ[K] M) (Q : (V₁⁄L).toAffine.Point) :
    AddEquiv.cast (M := fun V : WeierstrassCurve M => V.toAffine.Point)
        (by rw [hV] : V₁⁄M = V₂⁄M) (WeierstrassCurve.Affine.Point.map φ Q) =
      WeierstrassCurve.Affine.Point.map φ
        (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point)
          (by rw [hV] : V₁⁄L = V₂⁄L) Q) := by
  subst hV; rfl

/-- Transporting geometric points along `D • W₁ = W₂` induces an additive equivalence on
`Kˢ`-points. -/
@[expose] def variableChangePointCoeffEquiv {K : Type*} [Field K]
    (W₁ W₂ : WeierstrassCurve K) (D : WeierstrassCurve.VariableChange K)
    (hD : D • W₁ = W₂) : W₁.PointCoeff ≃+ W₂.PointCoeff :=
  W₁.pointCoeffEquiv.symm.trans
    (((W₁.pointEquivVariableChange (SeparableClosure K) D).symm.trans
      (AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure K) => V.toAffine.Point)
        (by rw [hD])))
      |>.trans W₂.pointCoeffEquiv)

/-- Transporting `m`-torsion points along `D • W₁ = W₂` induces an additive equivalence
`W₁.TorsionCoeff m ≃+ W₂.TorsionCoeff m`. -/
@[expose] def variableChangeTorsionCoeffEquiv {K : Type*} [Field K]
    (W₁ W₂ : WeierstrassCurve K) (D : WeierstrassCurve.VariableChange K)
    (hD : D • W₁ = W₂) (m : ℕ) : W₁.TorsionCoeff m ≃+ W₂.TorsionCoeff m :=
  (variableChangePointCoeffEquiv W₁ W₂ D hD).torsionByCongr m

/-- Unfolding `W₂.pointCoeffEquiv.symm` applied to `variableChangeTorsionCoeffEquiv`. -/
theorem pointCoeffEquiv_symm_variableChangeTorsionCoeffEquiv {K : Type*} [Field K]
    (W₁ W₂ : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K) (hC : C • W₁ = W₂)
    (m : ℕ) (P : W₁.TorsionCoeff m) :
    W₂.pointCoeffEquiv.symm ((variableChangeTorsionCoeffEquiv W₁ W₂ C hC m P :
        W₂.TorsionCoeff m) : W₂.PointCoeff) =
      AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure K) => V.toAffine.Point)
        (by rw [hC] : (C • W₁)⁄(SeparableClosure K) = W₂⁄(SeparableClosure K))
        ((W₁.pointEquivVariableChange (SeparableClosure K) C).symm
          (W₁.pointCoeffEquiv.symm (P : W₁.PointCoeff))) := by
  dsimp only [variableChangeTorsionCoeffEquiv]
  rw [AddEquiv.torsionByCongr_apply_coe]
  simp only [variableChangePointCoeffEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]

/-- `variableChangeTorsionCoeffEquiv` is `G_K`-equivariant. -/
theorem variableChangeTorsionCoeffEquiv_gal {K : Type*} [Field K]
    (W₁ W₂ : WeierstrassCurve K) (D : WeierstrassCurve.VariableChange K)
    (hD : D • W₁ = W₂) (m : ℕ) (g : AbsoluteGaloisGroup K) (P : W₁.TorsionCoeff m) :
    variableChangeTorsionCoeffEquiv W₁ W₂ D hD m (g • P) =
      g • variableChangeTorsionCoeffEquiv W₁ W₂ D hD m P := by
  ext : 1
  apply W₂.pointCoeffEquiv.symm.injective
  dsimp only [variableChangeTorsionCoeffEquiv]
  rw [AddEquiv.torsionByCongr_apply_coe, W₂.coe_smul_torsionCoeff,
    AddEquiv.torsionByCongr_apply_coe, W₁.coe_smul_torsionCoeff,
    W₂.pointCoeffEquiv_symm_smul g]
  simp only [variableChangePointCoeffEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  rw [W₁.pointCoeffEquiv_symm_smul g]
  have hcast_map := point_map_addEquiv_cast hD
    (g : SeparableClosure K →ₐ[K] SeparableClosure K)
    ((W₁.pointEquivVariableChange (SeparableClosure K) D).symm
      (W₁.pointCoeffEquiv.symm (P : W₁.PointCoeff)))
  have hsym := WeierstrassCurve.map_pointEquivVariableChange_symm W₁ (SeparableClosure K) D
    (g : SeparableClosure K →ₐ[K] SeparableClosure K)
    (W₁.pointCoeffEquiv.symm (P : W₁.PointCoeff))
  exact hsym.symm ▸ hcast_map

/-- `variableChangeTorsionCoeffEquiv` commutes with base change along `τ : Kˢ →ₐ[K] Lˢ`. -/
theorem variableChangeTorsionCoeffEquiv_baseChange {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W₁ W₂ : WeierstrassCurve K) (D : WeierstrassCurve.VariableChange K) (hD : D • W₁ = W₂)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) (m : ℕ) (P : W₁.TorsionCoeff m) :
    W₂.torsionCoeffBaseChange τ m (variableChangeTorsionCoeffEquiv W₁ W₂ D hD m P) =
      variableChangeTorsionCoeffEquiv (W₁⁄L) (W₂⁄L) (D.baseChange L)
        (by
          change D.map (algebraMap K L) • W₁.map (algebraMap K L) = W₂.map (algebraMap K L)
          rw [WeierstrassCurve.map_variableChange, hD]) m
        (W₁.torsionCoeffBaseChange τ m P) := by
  ext : 1
  apply (W₂⁄L).pointCoeffEquiv.symm.injective
  dsimp only [variableChangeTorsionCoeffEquiv]
  rw [W₂.coe_torsionCoeffBaseChange, AddEquiv.torsionByCongr_apply_coe,
    AddEquiv.torsionByCongr_apply_coe, W₁.coe_torsionCoeffBaseChange]
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : (W₁⁄(SeparableClosure K)).toAffine.Point,
      (P : W₁.PointCoeff) = W₁.pointCoeffEquiv P₀ :=
    ⟨W₁.pointCoeffEquiv.symm P, (W₁.pointCoeffEquiv.apply_symm_apply _).symm⟩
  rw [hP₀]
  simp only [variableChangePointCoeffEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  have hD_L : (D.baseChange L • W₁⁄L)⁄(SeparableClosure L) = (W₂⁄L)⁄(SeparableClosure L) := by
    congr 1
    change D.map (algebraMap K L) • W₁.map (algebraMap K L) = W₂.map (algebraMap K L)
    rw [WeierstrassCurve.map_variableChange, hD]
  rcases P₀ with _ | ⟨x, y, hns⟩
  · change (W₂⁄L).pointCoeffEquiv.symm (W₂.pointCoeffBaseChange τ
        (W₂.pointCoeffEquiv (AddEquiv.cast _ ((W₁.pointEquivVariableChange _ D).symm 0)))) =
      (AddEquiv.cast _ (((W₁⁄L).pointEquivVariableChange _ (D.baseChange L)).symm
        ((W₁⁄L).pointCoeffEquiv.symm (W₁.pointCoeffBaseChange τ (W₁.pointCoeffEquiv 0)))))
    simp only [map_zero]
  · rw [WeierstrassCurve.pointEquivVariableChange_symm_some, addEquiv_cast_some,
      W₂.pointCoeffBaseChange_pointCoeffEquiv_some τ, AddEquiv.symm_apply_apply,
      W₁.pointCoeffBaseChange_pointCoeffEquiv_some τ, AddEquiv.symm_apply_apply,
      WeierstrassCurve.pointEquivVariableChange_symm_some, addEquiv_cast_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    simp only [WeierstrassCurve.VariableChange.inv_def,
      WeierstrassCurve.VariableChange.baseChange,
      Units.val_inv_eq_inv_val, map_add, map_mul, map_pow, map_inv₀, map_neg, map_sub]
    constructor <;> simp [IsScalarTower.algebraMap_eq K L (SeparableClosure L)]

/-- `IsHessianTorsionMap` transfers across a change of variables `C • W₁ = W₂` via
`hessian_smul`. -/
theorem isHessianTorsionMap_of_smul {K : Type*} [Field K] [CharZero K]
    {W₁ W₂ : WeierstrassCurve K} (C : WeierstrassCurve.VariableChange K) (hC : C • W₁ = W₂)
    {α : W₂.TorsionCoeff 3 ≃+ (hessian W₂).TorsionCoeff 3} (hα : IsHessianTorsionMap W₂ α) :
    let e₁ := variableChangeTorsionCoeffEquiv W₁ W₂ C hC 3
    let e₂ := variableChangeTorsionCoeffEquiv (hessian W₁) (hessian W₂)
      ⟨C.u ^ 3, 0, 0, 0⟩ (by rw [← hessian_smul, hC]) 3
    IsHessianTorsionMap W₁ (e₁.trans (α.trans e₂.symm)) := by
  intro e₁ e₂ P x y hx hP
  have hC_sep : (C • W₁)⁄(SeparableClosure K) = W₂⁄(SeparableClosure K) := by rw [hC]
  have hP_e1 := pointCoeffEquiv_symm_variableChangeTorsionCoeffEquiv W₁ W₂ C hC 3 P
  rw [hP, WeierstrassCurve.pointEquivVariableChange_symm_some, addEquiv_cast_some hC_sep] at hP_e1
  have hnot_zero : W₂.pointCoeffEquiv.symm ((e₁ P : W₂.TorsionCoeff 3) : W₂.PointCoeff) ≠ 0 := by
    rw [hP_e1]; simp
  rcases hXY : W₂.pointCoeffEquiv.symm ((e₁ P : W₂.TorsionCoeff 3) : W₂.PointCoeff) with
      _ | ⟨X, Y, hXY_ns⟩
  · exact absurd hXY hnot_zero
  · have hback : (W₁.pointEquivVariableChange (SeparableClosure K) C)
        (AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure K) => V.toAffine.Point)
          hC_sep.symm (.some X Y hXY_ns)) = .some x y hx := by
      have hh : AddEquiv.cast
            (M := fun V : WeierstrassCurve (SeparableClosure K) => V.toAffine.Point)
            hC_sep.symm (.some X Y hXY_ns) =
          (W₁.pointEquivVariableChange (SeparableClosure K) C).symm (.some x y hx) := by
        rw [addEquiv_cast_some hC_sep.symm]
        rw [hXY, WeierstrassCurve.Affine.Point.some.injEq] at hP_e1
        rw [WeierstrassCurve.pointEquivVariableChange_symm_some,
          WeierstrassCurve.Affine.Point.some.injEq]
        exact hP_e1
      rw [hh, AddEquiv.apply_symm_apply]
    rw [addEquiv_cast_some hC_sep.symm, WeierstrassCurve.pointEquivVariableChange_some,
      WeierstrassCurve.Affine.Point.some.injEq] at hback
    obtain ⟨hx_eq, hy_eq⟩ := hback
    obtain ⟨X', Y', hX'_ns, hα_pt, heq1, heq2⟩ := hα (e₁ P) X Y hXY_ns hXY
    have hHC_sep : (({ u := C.u ^ 3, r := 0, s := 0, t := 0 } : WeierstrassCurve.VariableChange K) •
        hessian W₁)⁄(SeparableClosure K) = (hessian W₂)⁄(SeparableClosure K) := by
      rw [← hessian_smul, hC]
    have he2_pt : (hessian W₁).pointCoeffEquiv.symm
        (((e₁.trans (α.trans e₂.symm)) P : (hessian W₁).TorsionCoeff 3) :
          (hessian W₁).PointCoeff) =
        ((hessian W₁).pointEquivVariableChange (SeparableClosure K) ⟨C.u ^ 3, 0, 0, 0⟩)
          (AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure K) => V.toAffine.Point)
            hHC_sep.symm (.some X' Y' hX'_ns)) := by
      dsimp only [AddEquiv.trans_apply, e₂, variableChangeTorsionCoeffEquiv]
      rw [AddEquiv.torsionByCongr_symm_apply_coe]
      simp only [variableChangePointCoeffEquiv, AddEquiv.symm_trans_apply,
        AddEquiv.apply_symm_apply, hα_pt]
      rfl
    rw [addEquiv_cast_some hHC_sep.symm, WeierstrassCurve.pointEquivVariableChange_some] at he2_pt
    set u : SeparableClosure K := algebraMap K (SeparableClosure K) (C.u : K)
    have hu0 : u ≠ 0 := by simp [u]
    have hb2_W2 : W₂.b₂ = ((C.u⁻¹ : Kˣ) : K) ^ 2 * (W₁.b₂ + 12 * C.r) := by
      rw [← hC]; exact WeierstrassCurve.variableChange_b₂ W₁ C
    have hc4_W2 : W₂.c₄ = ((C.u⁻¹ : Kˣ) : K) ^ 4 * W₁.c₄ := by
      rw [← hC]; exact WeierstrassCurve.variableChange_c₄ W₁ C
    have h12x : (12 : SeparableClosure K) * x + algebraMap K (SeparableClosure K) W₁.b₂ =
        u ^ 2 * (12 * X + algebraMap K (SeparableClosure K) W₂.b₂) := by
      rw [hb2_W2, ← hx_eq]
      simp only [WeierstrassCurve.VariableChange.baseChange,
        WeierstrassCurve.VariableChange.map_u, WeierstrassCurve.VariableChange.map_r,
        Units.coe_map, MonoidHom.coe_ofClass, Units.val_inv_eq_inv_val, map_mul, map_pow,
        map_inv₀, map_add, map_ofNat]
      change 12 * (u ^ 2 * X + algebraMap K _ C.r) + algebraMap K _ W₁.b₂ =
        u ^ 2 * (12 * X + u⁻¹ ^ 2 * (algebraMap K _ W₁.b₂ + 12 * algebraMap K _ C.r))
      field_simp [hu0]; ring
    have hc4_eq : algebraMap K (SeparableClosure K) (W₁.c₄ ^ 2) =
        u ^ 8 * algebraMap K (SeparableClosure K) (W₂.c₄ ^ 2) := by
      rw [hc4_W2, mul_pow]
      simp only [map_pow, map_mul, Units.val_inv_eq_inv_val, map_inv₀]
      change algebraMap K _ W₁.c₄ ^ 2 = u ^ 8 * ((u⁻¹ ^ 4) ^ 2 * algebraMap K _ W₁.c₄ ^ 2)
      field_simp [hu0]
    refine ⟨_, _, _, he2_pt, ?_, ?_⟩
    · simp only [WeierstrassCurve.VariableChange.baseChange, WeierstrassCurve.VariableChange.map_u,
        WeierstrassCurve.VariableChange.map_r, Units.val_pow_eq_pow_val, Units.coe_map,
        MonoidHom.coe_ofClass, map_pow, map_zero, add_zero]
      rw [← map_pow (algebraMap K (SeparableClosure K)) W₁.c₄ 2]
      change (12 * x + algebraMap K _ W₁.b₂) * ((u ^ 3) ^ 2 * X') =
        algebraMap K _ (W₁.c₄ ^ 2)
      rw [h12x, hc4_eq]
      calc (u ^ 2 * (12 * X + algebraMap K (SeparableClosure K) W₂.b₂)) * ((u ^ 3) ^ 2 * X')
          = u ^ 8 * ((12 * X + algebraMap K (SeparableClosure K) W₂.b₂) * X') := by ring
        _ = u ^ 8 * algebraMap K (SeparableClosure K) (W₂.c₄ ^ 2) := by rw [heq1]
    · have ha1_W2 : W₂.a₁ = ((C.u⁻¹ : Kˣ) : K) * (W₁.a₁ + 2 * C.s) := by
        rw [← hC]; exact WeierstrassCurve.variableChange_a₁ W₁ C
      have ha3_W2 : W₂.a₃ = ((C.u⁻¹ : Kˣ) : K) ^ 3 * (W₁.a₃ + C.r * W₁.a₁ + 2 * C.t) := by
        rw [← hC]; exact WeierstrassCurve.variableChange_a₃ W₁ C
      have hy_lin : y + (algebraMap K (SeparableClosure K) W₁.a₁ * x +
            algebraMap K (SeparableClosure K) W₁.a₃) / 2 =
          u ^ 3 * (Y + (algebraMap K (SeparableClosure K) W₂.a₁ * X +
            algebraMap K (SeparableClosure K) W₂.a₃) / 2) := by
        rw [← hx_eq, ← hy_eq, ha1_W2, ha3_W2]
        simp only [WeierstrassCurve.VariableChange.baseChange,
          WeierstrassCurve.VariableChange.map_u, WeierstrassCurve.VariableChange.map_r,
          WeierstrassCurve.VariableChange.map_s, WeierstrassCurve.VariableChange.map_t,
          Units.coe_map, MonoidHom.coe_ofClass, Units.val_inv_eq_inv_val, map_mul, map_pow,
          map_inv₀, map_add, map_ofNat]
        change (u ^ 3 * Y + u ^ 2 * algebraMap K _ C.s * X + algebraMap K _ C.t) +
            (algebraMap K _ W₁.a₁ * (u ^ 2 * X + algebraMap K _ C.r) + algebraMap K _ W₁.a₃) / 2 =
          u ^ 3 * (Y + (u⁻¹ * (algebraMap K _ W₁.a₁ + 2 * algebraMap K _ C.s) * X +
            u⁻¹ ^ 3 * (algebraMap K _ W₁.a₃ + algebraMap K _ C.r * algebraMap K _ W₁.a₁ +
              2 * algebraMap K _ C.t)) / 2)
        field_simp [hu0]; ring
      simp only [WeierstrassCurve.VariableChange.baseChange, WeierstrassCurve.VariableChange.map_u,
        WeierstrassCurve.VariableChange.map_s, WeierstrassCurve.VariableChange.map_t,
        Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_ofClass, map_pow, map_zero,
        mul_zero, zero_mul, add_zero]
      rw [← map_pow (algebraMap K (SeparableClosure K)) W₁.c₄ 2]
      change (12 * x + algebraMap K _ W₁.b₂) * ((u ^ 3) ^ 3 * Y') =
        24 * algebraMap K _ (W₁.c₄ ^ 2) *
          (y + (algebraMap K _ W₁.a₁ * x + algebraMap K _ W₁.a₃) / 2)
      rw [h12x, hc4_eq, hy_lin]
      calc (u ^ 2 * (12 * X + algebraMap K (SeparableClosure K) W₂.b₂)) * ((u ^ 3) ^ 3 * Y')
          = u ^ 11 * ((12 * X + algebraMap K (SeparableClosure K) W₂.b₂) * Y') := by ring
        _ = u ^ 11 * (24 * algebraMap K (SeparableClosure K) (W₂.c₄ ^ 2) *
            (Y + (algebraMap K (SeparableClosure K) W₂.a₁ * X +
              algebraMap K (SeparableClosure K) W₂.a₃) / 2)) := by rw [heq2]
        _ = 24 * (u ^ 8 * algebraMap K (SeparableClosure K) (W₂.c₄ ^ 2)) *
            (u ^ 3 * (Y + (algebraMap K (SeparableClosure K) W₂.a₁ * X +
              algebraMap K (SeparableClosure K) W₂.a₃) / 2)) := by ring

/-- Base change of `3`-torsion points along any embedding `τ : Kˢ →ₐ[K] Lˢ` is bijective in
characteristic zero. -/
theorem torsionCoeffBaseChange_bijective_three {K L : Type*} [Field K] [CharZero K]
    [Field L] [Algebra K L] (W : WeierstrassCurve K) [W.IsElliptic]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    Function.Bijective (W.torsionCoeffBaseChange τ 3) := by
  have hinj : Function.Injective (W.torsionCoeffBaseChange τ 3) := by
    intro P Q hPQ
    have h1 : W.pointCoeffBaseChange τ (P : W.PointCoeff) =
        W.pointCoeffBaseChange τ (Q : W.PointCoeff) := by
      simpa only [← W.coe_torsionCoeffBaseChange τ 3] using congrArg Subtype.val hPQ
    have hcast_eq : (W⁄L)⁄(SeparableClosure L) = W⁄(SeparableClosure L) :=
      W.map_baseChange (IsScalarTower.toAlgHom K L (SeparableClosure L))
    ext : 1
    apply W.pointCoeffEquiv.symm.injective
    apply WeierstrassCurve.Affine.Point.map_injective τ
    apply (AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure L) => V.toAffine.Point)
      hcast_eq.symm).injective
    apply (W⁄L).pointCoeffEquiv.injective
    rw [← W.pointCoeffBaseChange_pointCoeffEquiv τ, ← W.pointCoeffBaseChange_pointCoeffEquiv τ,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, h1]
  have hcardK : Nat.card (W.TorsionCoeff 3) = 9 := by
    have hu : IsUnit ((3 : ℕ) : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa using W.natCard_torsionCoeff (m := 3) hu
  have hcardL : Nat.card ((W⁄L).TorsionCoeff 3) = 9 := by
    have _ : CharZero L := ⟨fun m n h =>
      Nat.cast_injective ((algebraMap K L).injective (by simpa only [map_natCast] using h))⟩
    have hu : IsUnit ((3 : ℕ) : L) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa using (W⁄L).natCard_torsionCoeff (m := 3) hu
  have _ : Finite (W.TorsionCoeff 3) := Nat.finite_of_card_ne_zero (by omega)
  have _ : Finite ((W⁄L).TorsionCoeff 3) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (W.TorsionCoeff 3) := Fintype.ofFinite _
  let _ : Fintype ((W⁄L).TorsionCoeff 3) := Fintype.ofFinite _
  exact (Fintype.bijective_iff_injective_and_card (W.torsionCoeffBaseChange τ 3)).mpr
    ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardK, hcardL]⟩

/-- `IsHessianTorsionMap` transfers across any field extension `L / K` via
`torsionCoeffBaseChange`. -/
theorem isHessianTorsionMap_baseChange {K L : Type*} [Field K] [CharZero K]
    [Field L] [Algebra K L] (E : WeierstrassCurve K) [E.IsElliptic] [(hessian E).IsElliptic]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    {α : E.TorsionCoeff 3 ≃+ (hessian E).TorsionCoeff 3} (hα : IsHessianTorsionMap E α) :
    let eE := AddEquiv.ofBijective (E.torsionCoeffBaseChange τ 3)
      (torsionCoeffBaseChange_bijective_three E τ)
    let eH := (AddEquiv.ofBijective ((hessian E).torsionCoeffBaseChange τ 3)
      (torsionCoeffBaseChange_bijective_three (hessian E) τ)).trans
      (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.TorsionCoeff 3)
        (hessian_baseChange E).symm)
    IsHessianTorsionMap (E⁄L) (eE.symm.trans (α.trans eH)) := by
  intro eE eH Q xL yL hxL hQ
  set P : E.TorsionCoeff 3 := eE.symm Q
  have hQP : Q = E.torsionCoeffBaseChange τ 3 P := (eE.apply_symm_apply Q).symm
  rcases hP : E.pointCoeffEquiv.symm (P : E.PointCoeff) with _ | ⟨x, y, hx⟩
  · have hP0 : (P : E.PointCoeff) = 0 := by
      rw [← WeierstrassCurve.Affine.Point.zero_def] at hP
      simpa only [map_zero] using E.pointCoeffEquiv.symm_apply_eq.mp hP
    have hQ0 : (Q : (E⁄L).PointCoeff) = 0 := by
      rw [hQP, E.coe_torsionCoeffBaseChange, hP0, map_zero]
    rw [hQ0, map_zero] at hQ
    exact absurd hQ (by simp)
  · have hP' : (P : E.PointCoeff) = E.pointCoeffEquiv (.some x y hx) :=
      E.pointCoeffEquiv.symm_apply_eq.mp hP
    have hE_pt := E.pointCoeffBaseChange_pointCoeffEquiv_some τ hx
    rw [← hP', ← E.coe_torsionCoeffBaseChange τ 3, ← hQP] at hE_pt
    have hE_pt' := congrArg (E⁄L).pointCoeffEquiv.symm hE_pt
    rw [AddEquiv.symm_apply_apply, hQ, WeierstrassCurve.Affine.Point.some.injEq] at hE_pt'
    obtain ⟨hx_eq, hy_eq⟩ := hE_pt'
    obtain ⟨x', y', hx', hα_pt, heq1, heq2⟩ := hα P x y hx hP
    have hα_pt' : ((α P : (hessian E).TorsionCoeff 3) : (hessian E).PointCoeff) =
        (hessian E).pointCoeffEquiv (.some x' y' hx') :=
      (hessian E).pointCoeffEquiv.symm_apply_eq.mp hα_pt
    have hH_base := (hessian E).pointCoeffBaseChange_pointCoeffEquiv_some τ hx'
    rw [← hα_pt', ← (hessian E).coe_torsionCoeffBaseChange τ 3] at hH_base
    have hcast_some : ∀ {V₁ V₂ : WeierstrassCurve L} (hV : V₁ = V₂)
        {R : V₁.TorsionCoeff 3} {a b : SeparableClosure L}
        {hab : (V₁⁄(SeparableClosure L)).toAffine.Nonsingular a b},
        V₁.pointCoeffEquiv.symm (R : V₁.PointCoeff) = .some a b hab →
        ∃ h' : (V₂⁄(SeparableClosure L)).toAffine.Nonsingular a b,
          V₂.pointCoeffEquiv.symm
            ((AddEquiv.cast (M := fun V : WeierstrassCurve L => V.TorsionCoeff 3)
              hV R : V₂.TorsionCoeff 3) : V₂.PointCoeff) = .some a b h' := by
      rintro V₁ _ rfl R a b hab hR; exact ⟨hab, hR⟩
    have hH_symm := congrArg ((hessian E)⁄L).pointCoeffEquiv.symm hH_base
    rw [AddEquiv.symm_apply_apply] at hH_symm
    obtain ⟨hx'_L, hH_pt⟩ := hcast_some (hessian_baseChange E).symm hH_symm
    refine ⟨τ x', τ y', hx'_L, ?_, ?_, ?_⟩
    · simpa [eH, AddEquiv.trans_apply] using hH_pt
    · have h1 := congrArg τ heq1
      simp only [map_mul, map_add, map_pow, map_ofNat, AlgHom.commutes] at h1
      rw [hx_eq]
      simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂,
        WeierstrassCurve.map_c₄, IsScalarTower.algebraMap_eq K L (SeparableClosure L),
        RingHom.comp_apply, map_pow] using h1
    · have h2 := congrArg τ heq2
      simp only [map_mul, map_add, map_pow, map_div₀, map_ofNat, AlgHom.commutes] at h2
      rw [hx_eq, hy_eq]
      simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂,
        WeierstrassCurve.map_c₄, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
        IsScalarTower.algebraMap_eq K L (SeparableClosure L), RingHom.comp_apply, map_pow] using h2

/-- Inverse of `W.pointEquivVariableChange L W.negVariableChange` corresponds to negation of
points (cast along `negVariableChange_smul_self`). -/
theorem pointEquivVariableChange_negVariableChange_symm {K : Type*} [Field K]
    (W : WeierstrassCurve K) {L : Type*} [Field L] [DecidableEq L] [Algebra K L]
    (P : (W⁄L).toAffine.Point) :
    (W.pointEquivVariableChange L W.negVariableChange).symm P =
      AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point)
        (by
          change W.map (algebraMap K L) = (W.negVariableChange • W).map (algebraMap K L)
          rw [WeierstrassCurve.negVariableChange_smul_self]) (-P) := by
  have hnegW : W⁄L = (W.negVariableChange • W)⁄L := by
    change W.map (algebraMap K L) = (W.negVariableChange • W).map (algebraMap K L)
    rw [WeierstrassCurve.negVariableChange_smul_self]
  apply (W.pointEquivVariableChange L W.negVariableChange).injective
  rw [AddEquiv.apply_symm_apply]
  rcases P with _ | ⟨x, y, hns⟩
  · change 0 = (W.pointEquivVariableChange L W.negVariableChange)
      (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hnegW (-0))
    rw [neg_zero, AddEquiv.cast_apply, WeierstrassCurve.Affine.Point.zero_def,
      cast_point_zero hnegW]
    change 0 = (W.pointEquivVariableChange L W.negVariableChange) 0
    exact (map_zero _).symm
  · change (WeierstrassCurve.Affine.Point.some x y hns : (W⁄L).toAffine.Point) =
      (W.pointEquivVariableChange L W.negVariableChange)
        (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hnegW
          (.some x ((W⁄L).toAffine.negY x y) _))
    rw [addEquiv_cast_some hnegW, WeierstrassCurve.pointEquivVariableChange_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    refine ⟨by simp [WeierstrassCurve.VariableChange.baseChange], ?_⟩
    simp [WeierstrassCurve.VariableChange.baseChange, WeierstrassCurve.Affine.negY]
    ring

/-- Any `K`-algebra homomorphism between separable closures over an algebraic extension `L / K` in
characteristic zero is bijective. -/
theorem algHom_isSepClosed_bijective {K L : Type*} [Field K] [CharZero K]
    [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    Function.Bijective τ := by
  let := τ.toRingHom.toAlgebra
  have : IsScalarTower K (SeparableClosure K) (SeparableClosure L) :=
    IsScalarTower.of_algebraMap_eq fun r => (τ.commutes r).symm
  have : Algebra.IsAlgebraic K (SeparableClosure L) := Algebra.IsAlgebraic.trans K L _
  have : Algebra.IsIntegral K (SeparableClosure L) := Algebra.IsAlgebraic.isIntegral
  have : Algebra.IsSeparable K (SeparableClosure L) :=
    Algebra.IsSeparable.of_integral K (SeparableClosure L)
  have : Algebra.IsSeparable (SeparableClosure K) (SeparableClosure L) :=
    Algebra.isSeparable_tower_top_of_isSeparable K (SeparableClosure K) (SeparableClosure L)
  exact IsSepClosed.algebraMap_bijective (SeparableClosure K) (SeparableClosure L)

end VariableChangeTorsion

end SelmerCompanions

end
