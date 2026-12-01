module

public import SelmerCompanions.Defs

import Mathlib.FieldTheory.Normal.Closure
import SelmerCompanions.Isogeny.TateNoCM
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Neg
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension

/-!
# Galois Descent of Geometric Isogenies over `ℚ` to a Quadratic Twist

This module proves `lem_Q_isog_core`: if `E` and `H` are elliptic curves over `ℚ` with
`¬ E.HasGeometricCM` and a geometric isogeny `φ : (E⁄ℚbar) ⟶ (H⁄ℚbar)`, then `E` is `ℚ`-isogenous
to some quadratic twist `H'` of `H`.
-/

public section

noncomputable section

open TauCeti
-- `Classical` supplies decidable equality on `AlgebraicClosure` / `SeparableClosure`.
open scoped WeierstrassCurve Classical

namespace SelmerCompanions

private lemma endomorphism_mem_range_intCast_of_not_hasGeometricCM
    {E : WeierstrassCurve ℚ} [E.IsElliptic] (hcm : ¬ E.HasGeometricCM)
    (f : Isogeny.Hom (E⁄(AlgebraicClosure ℚ)).toAffine (E⁄(AlgebraicClosure ℚ)).toAffine) :
    f ∈ Set.range ((↑) : ℤ → Isogeny.Hom (E⁄(AlgebraicClosure ℚ)).toAffine
      (E⁄(AlgebraicClosure ℚ)).toAffine) := by
  by_contra hf
  let Ω := AlgebraicClosure ℚ
  let S := SeparableClosure ℚ
  have : IsAlgClosed S := IsSepClosed.isAlgClosed_of_perfectField S
  let ι : Ω →ₐ[ℚ] S := IsAlgClosed.lift
  have hES : (E⁄Ω).map ι.toRingHom = E⁄S := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.baseChange]
    congr 1
    exact ι.comp_algebraMap
  obtain ⟨fS, hfS⟩ := exists_endomorphism_notMem_range_intCast_of_eq
    (congrArg WeierstrassCurve.toAffine hES) (f.map ι.toRingHom)
    (map_notMem_range_intCast ι.toRingHom f hf)
  exact hcm (WeierstrassCurve.hasGeometricCM_iff.mpr ⟨fS, hfS⟩)

private lemma degree_galoisConj {F K : Type*} [Field F] [Field K] [Algebra F K]
    (W₁ W₂ : WeierstrassCurve F) (φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine)
    (σ : K ≃ₐ[F] K) :
    (φ.galoisConj W₁ W₂ σ).degree = φ.degree := by
  let g := W₁.functionFieldGaloisAction σ
  let h := W₂.functionFieldGaloisAction σ
  let R₁ := φ.fieldPullback.fieldRange
  let R₂ := (φ.galoisConj W₁ W₂ σ).fieldPullback.fieldRange
  have hmem : ∀ x ∈ R₁, g x ∈ R₂ := by
    rintro _ ⟨z, rfl⟩
    exact AlgHom.mem_fieldRange.mpr ⟨h z, Isogeny.galoisConj_fieldPullback W₁ W₂ φ σ z⟩
  have hmem_inv : ∀ y ∈ R₂, g.symm y ∈ R₁ := by
    rintro _ ⟨w, rfl⟩
    refine AlgHom.mem_fieldRange.mpr ⟨h.symm w, ?_⟩
    have hfp := Isogeny.galoisConj_fieldPullback W₁ W₂ φ σ (h.symm w)
    have hh : h (h.symm w) = w := RingEquiv.apply_symm_apply h w
    change (φ.galoisConj W₁ W₂ σ).fieldPullback (h (h.symm w)) =
      g (φ.fieldPullback (h.symm w)) at hfp
    rw [hh] at hfp
    change φ.fieldPullback (h.symm w) = g.symm ((φ.galoisConj W₁ W₂ σ).fieldPullback w)
    rw [hfp, RingEquiv.symm_apply_apply]
  let _ : FiniteDimensional R₁ (W₁⁄K).toAffine.FunctionField := φ.finiteDimensional
  let _ : FiniteDimensional R₂ (W₁⁄K).toAffine.FunctionField :=
    (φ.galoisConj W₁ W₂ σ).finiteDimensional
  let b := Module.finBasis R₁ (W₁⁄K).toAffine.FunctionField
  let b' : _ → (W₁⁄K).toAffine.FunctionField := fun i ↦ g (b i)
  have hb'_li : LinearIndependent R₂ b' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum0 : (∑ j, (⟨g.symm (c j).1, hmem_inv (c j).1 (c j).2⟩ : R₁) • b j) = 0 := by
      apply g.injective
      rw [map_zero, map_sum]
      simpa [Algebra.smul_def, map_mul, b'] using hc
    have hci0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum0 i
    exact Subtype.ext (g.symm.injective (by simpa using congrArg Subtype.val hci0))
  have hb'_span : ⊤ ≤ Submodule.span R₂ (Set.range b') := by
    intro y _
    have hy := b.sum_repr (g.symm y)
    have hy' : y = ∑ i, (⟨g (b.repr (g.symm y) i).1,
        hmem (b.repr (g.symm y) i).1 (b.repr (g.symm y) i).2⟩ : R₂) • b' i := by
      have hg := congrArg g hy
      rw [RingEquiv.apply_symm_apply, map_sum] at hg
      refine hg.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp [Algebra.smul_def, map_mul, b']
    rw [hy']
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b₂ := Module.Basis.mk hb'_li hb'_span
  rw [Isogeny.degree_def, Isogeny.degree_def, Module.finrank_eq_card_basis b,
    Module.finrank_eq_card_basis b₂]

private lemma galoisConj_negIsogeny {F K : Type*} [Field F] [Field K] [Algebra F K]
    (H : WeierstrassCurve F) (σ : K ≃ₐ[F] K) :
    (Isogeny.negIsogeny (H⁄K).toAffine).galoisConj H H σ =
      Isogeny.negIsogeny (H⁄K).toAffine := by
  rw [Isogeny.galoisConj_eq_iff_fieldPullback_equivariant]
  intro z
  let lhs : (H⁄K).toAffine.FunctionField →+* (H⁄K).toAffine.FunctionField :=
    (H.functionFieldGaloisAction σ).toRingHom.comp
      (Isogeny.negIsogeny (H⁄K).toAffine).fieldPullback.toRingHom
  let rhs : (H⁄K).toAffine.FunctionField →+* (H⁄K).toAffine.FunctionField :=
    (Isogeny.negIsogeny (H⁄K).toAffine).fieldPullback.toRingHom.comp
      (H.functionFieldGaloisAction σ).toRingHom
  change lhs z = rhs z
  have heq : lhs = rhs := by
    apply WeierstrassCurve.Affine.FunctionField.ringHom_ext
    · intro a
      simp only [lhs, rhs, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        WeierstrassCurve.functionFieldGaloisAction_algebraMap, AlgHom.commutes]
    · simp only [lhs, rhs, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Isogeny.fieldPullback_negIsogeny_genericX,
        WeierstrassCurve.functionFieldGaloisAction_genericX]
    · dsimp only [lhs, rhs]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Isogeny.fieldPullback_negIsogeny_genericY, WeierstrassCurve.Affine.negY]
      have ha₁ : (WeierstrassCurve.toAffine
            ((H⁄K).toAffine.baseChange (H⁄K).toAffine.FunctionField)).a₁ =
          algebraMap K (H⁄K).toAffine.FunctionField (algebraMap F K H.a₁) := rfl
      have ha₃ : (WeierstrassCurve.toAffine
            ((H⁄K).toAffine.baseChange (H⁄K).toAffine.FunctionField)).a₃ =
          algebraMap K (H⁄K).toAffine.FunctionField (algebraMap F K H.a₃) := rfl
      rw [ha₁, ha₃, map_sub, map_sub, map_neg, map_mul,
        WeierstrassCurve.functionFieldGaloisAction_genericY,
        WeierstrassCurve.functionFieldGaloisAction_genericX,
        WeierstrassCurve.functionFieldGaloisAction_algebraMap,
        WeierstrassCurve.functionFieldGaloisAction_algebraMap, σ.commutes, σ.commutes]
      symm
      rw [Isogeny.fieldPullback_negIsogeny_genericY, WeierstrassCurve.Affine.negY, ha₁, ha₃]
  exact RingHom.congr_fun heq z

private lemma galoisConj_variableChangeIsogeny {F K : Type*} [Field F] [Field K] [Algebra F K]
    (H H' : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange K)
    (hC : C • (H⁄K).toAffine = (H'⁄K).toAffine) (σ : K ≃ₐ[F] K)
    (hC' : C.map σ.toRingHom • (H⁄K).toAffine = (H'⁄K).toAffine) :
    (Isogeny.variableChangeIsogeny C hC).galoisConj H H' σ =
      Isogeny.variableChangeIsogeny (C.map σ.toRingHom) hC' := by
  let φ := Isogeny.variableChangeIsogeny C hC
  let ψ := Isogeny.variableChangeIsogeny (C.map σ.toRingHom) hC'
  have hCinv : C⁻¹ • (H'⁄K).toAffine = (H⁄K).toAffine := by rw [← hC, inv_smul_smul]
  have hCσinv : (C.map σ.toRingHom)⁻¹ • (H'⁄K).toAffine = (H⁄K).toAffine := by
    rw [← hC', inv_smul_smul]
  have he1 : (WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv C hC).symm =
      WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv C⁻¹ hCinv :=
    WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm C hC hCinv
  have he2 : (WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv
      (C.map σ.toRingHom) hC').symm =
      WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv (C.map σ.toRingHom)⁻¹ hCσinv :=
    WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm
      (C.map σ.toRingHom) hC' hCσinv
  let HK : WeierstrassCurve K := (H⁄K).toAffine
  have hgal_const : ∀ c : K,
      (H.functionFieldGaloisAction σ)
        (algebraMap (H⁄K).toAffine.CoordinateRing (H⁄K).toAffine.FunctionField
          (algebraMap K HK.toAffine.CoordinateRing c)) =
      algebraMap (H⁄K).toAffine.CoordinateRing (H⁄K).toAffine.FunctionField
        (algebraMap K HK.toAffine.CoordinateRing (σ c)) := fun c ↦ by
    rw [← IsScalarTower.algebraMap_apply K (H⁄K).toAffine.CoordinateRing
        (H⁄K).toAffine.FunctionField,
      WeierstrassCurve.functionFieldGaloisAction_algebraMap,
      IsScalarTower.algebraMap_apply K (H⁄K).toAffine.CoordinateRing
        (H⁄K).toAffine.FunctionField]
  have hgal_X :
      (H.functionFieldGaloisAction σ)
        (algebraMap (H⁄K).toAffine.CoordinateRing (H⁄K).toAffine.FunctionField
          (AdjoinRoot.of HK.toAffine.polynomial Polynomial.X)) =
      algebraMap (H⁄K).toAffine.CoordinateRing (H⁄K).toAffine.FunctionField
        (AdjoinRoot.of HK.toAffine.polynomial Polynomial.X) := by
    have hx_def : algebraMap (H⁄K).toAffine.CoordinateRing (H⁄K).toAffine.FunctionField
        (AdjoinRoot.of HK.toAffine.polynomial Polynomial.X) = (H⁄K).toAffine.genericX := by
      rw [WeierstrassCurve.Affine.genericX_def]
      rfl
    rw [hx_def, WeierstrassCurve.functionFieldGaloisAction_genericX]
  have hgal_Y :
      (H.functionFieldGaloisAction σ)
        (algebraMap (H⁄K).toAffine.CoordinateRing (H⁄K).toAffine.FunctionField
          (AdjoinRoot.root HK.toAffine.polynomial)) =
      algebraMap (H⁄K).toAffine.CoordinateRing (H⁄K).toAffine.FunctionField
        (AdjoinRoot.root HK.toAffine.polynomial) := by
    have hy_def : algebraMap (H⁄K).toAffine.CoordinateRing (H⁄K).toAffine.FunctionField
        (AdjoinRoot.root HK.toAffine.polynomial) = (H⁄K).toAffine.genericY := by
      rw [WeierstrassCurve.Affine.genericY_def]
      rfl
    rw [hy_def, WeierstrassCurve.functionFieldGaloisAction_genericY]
  apply Isogeny.ext
  apply WeierstrassCurve.Affine.CoordinateRing.algHom_ext
  · have hfp := Isogeny.galoisConj_fieldPullback H H' φ σ ((H'⁄K).toAffine.genericX)
    rw [WeierstrassCurve.functionFieldGaloisAction_genericX, WeierstrassCurve.Affine.genericX_def,
      Isogeny.fieldPullback_algebraMap, Isogeny.fieldPullback_algebraMap] at hfp
    change (φ.galoisConj H H' σ).pullback (AdjoinRoot.of _ Polynomial.X) =
      H.functionFieldGaloisAction σ (φ.pullback (AdjoinRoot.of _ Polynomial.X)) at hfp
    rw [hfp]
    dsimp only [φ, ψ]
    rw [Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangePullback_apply,
      he1, WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_of_X,
      Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangePullback_apply,
      he2, WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_of_X]
    simp only [map_add, map_mul, map_pow]
    rw [hgal_const, hgal_const, hgal_X]
    simp only [← WeierstrassCurve.VariableChange.map_inv,
      WeierstrassCurve.VariableChange.map_u, WeierstrassCurve.VariableChange.map_r]
    rfl
  · have hfp := Isogeny.galoisConj_fieldPullback H H' φ σ ((H'⁄K).toAffine.genericY)
    rw [WeierstrassCurve.functionFieldGaloisAction_genericY, WeierstrassCurve.Affine.genericY_def,
      Isogeny.fieldPullback_algebraMap, Isogeny.fieldPullback_algebraMap] at hfp
    change (φ.galoisConj H H' σ).pullback (AdjoinRoot.root _) =
      H.functionFieldGaloisAction σ (φ.pullback (AdjoinRoot.root _)) at hfp
    rw [hfp]
    dsimp only [φ, ψ]
    rw [Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangePullback_apply,
      he1, WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_root,
      Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangePullback_apply,
      he2, WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_root]
    simp only [map_add, map_mul, map_pow]
    rw [hgal_const, hgal_const, hgal_const, hgal_X, hgal_Y]
    simp only [← WeierstrassCurve.VariableChange.map_inv,
      WeierstrassCurve.VariableChange.map_u, WeierstrassCurve.VariableChange.map_s,
      WeierstrassCurve.VariableChange.map_t]
    rfl

private lemma descend_quadraticTwist_case (E H H' : WeierstrassCurve ℚ)
    (φ : Isogeny (E⁄(AlgebraicClosure ℚ)).toAffine (H⁄(AlgebraicClosure ℚ)).toAffine)
    {M : IntermediateField ℚ (AlgebraicClosure ℚ)} [FiniteDimensional ℚ M] [IsGalois ℚ M]
    (ε : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* ℤˣ)
    (hε_def : ∀ σ, (ε σ = 1 → φ.galoisConj E H σ = φ) ∧
      (ε σ = -1 → φ.galoisConj E H σ =
        (Isogeny.negIsogeny (H⁄(AlgebraicClosure ℚ)).toAffine).comp φ))
    (εM : (M ≃ₐ[ℚ] M) →* ℤˣ) (hε_eq : ∀ σ, ε σ = εM (σ.restrictNormal M))
    {K : Subgroup (M ≃ₐ[ℚ] M)} (hK : K = εM.ker)
    {L : IntermediateField ℚ M} (hL : L = IntermediateField.fixedField K)
    [IsGalois ℚ L] (hfin_L : Module.finrank ℚ L = 2)
    (τ : L ≃ₐ[ℚ] L) (hτ_ne1 : τ ≠ 1) (C_L : WeierstrassCurve.VariableChange L)
    (hC_L : C_L • (H'.baseChange L) = H.baseChange L)
    (hC_L_map : C_L.map τ.toRingHom = (H.baseChange L).negVariableChange * C_L) :
    Nonempty (Isogeny E.toAffine H'.toAffine) := by
  let Ω := AlgebraicClosure ℚ
  let ιL : L →ₐ[ℚ] Ω := M.val.comp L.val
  let C_Ω : WeierstrassCurve.VariableChange Ω := C_L⁻¹.map ιL.toRingHom
  have hC_Ω : C_Ω • (H⁄Ω) = H'⁄Ω := by
    have hCL_inv : C_L⁻¹ • (H.baseChange L) = H'.baseChange L :=
      inv_smul_eq_iff.mpr hC_L.symm
    have h1 := congrArg (fun V : WeierstrassCurve L ↦ V.map ιL.toRingHom) hCL_inv
    change (C_L⁻¹ • (H.baseChange L)).map ιL.toRingHom = (H'.baseChange L).map ιL.toRingHom at h1
    rw [← WeierstrassCurve.map_variableChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map] at h1
    have hcomp : ιL.toRingHom.comp (algebraMap ℚ L) = algebraMap ℚ Ω := ιL.comp_algebraMap
    rw [hcomp] at h1
    exact h1
  let iso : Isogeny (H⁄Ω).toAffine (H'⁄Ω).toAffine :=
    Isogeny.variableChangeIsogeny C_Ω (congrArg WeierstrassCurve.toAffine hC_Ω)
  have hiso_conj : ∀ σ : Ω ≃ₐ[ℚ] Ω, (iso.comp φ).galoisConj E H' σ = iso.comp φ := by
    intro σ
    rw [Isogeny.galoisConj_comp]
    let σL : L ≃ₐ[ℚ] L := (σ.restrictNormal M).restrictNormal L
    have hσ_ι : σ.toRingHom.comp ιL.toRingHom = ιL.toRingHom.comp σL.toRingHom := by
      ext x
      have h1 : σ ((x : M) : Ω) = ((σ.restrictNormal M (x : M)) : Ω) :=
        (AlgEquiv.restrictNormal_commutes σ M (x : M)).symm
      have h2 : σ.restrictNormal M (x : M) = ((σL x : L) : M) :=
        (AlgEquiv.restrictNormal_commutes (σ.restrictNormal M) L x).symm
      exact h1.trans (congrArg Subtype.val h2)
    have hCσ_map : C_Ω.map σ.toRingHom = (C_L⁻¹.map σL.toRingHom).map ιL.toRingHom := by
      dsimp only [C_Ω]
      rw [WeierstrassCurve.VariableChange.map_map, hσ_ι, ← WeierstrassCurve.VariableChange.map_map]
    rcases Int.units_eq_one_or (ε σ) with hε_1 | hε_neg
    · have hmem_K : σ.restrictNormal M ∈ K := by rw [hK, MonoidHom.mem_ker, ← hε_eq σ, hε_1]
      have hσL_1 : σL = 1 := by
        ext x
        have hxL : (x : M) ∈ IntermediateField.fixedField K := hL ▸ x.2
        have hx_fix : (σ.restrictNormal M) (x : M) = (x : M) :=
          (IntermediateField.mem_fixedField_iff K (x : M)).mp hxL _ hmem_K
        exact congrArg (fun (y : M) ↦ (y : Ω))
          ((AlgEquiv.restrictNormal_commutes (σ.restrictNormal M) L x).trans hx_fix)
      have hC_fix : C_Ω.map σ.toRingHom = C_Ω := by
        rw [hCσ_map, hσL_1]
        simp [C_Ω, show ((1 : L ≃ₐ[ℚ] L) : L →+* L) = RingHom.id L from rfl]
      have hiso_fix : iso.galoisConj H H' σ = iso := by
        have hC' : C_Ω.map σ.toRingHom • (H⁄Ω).toAffine = (H'⁄Ω).toAffine := by
          rw [hC_fix]; exact congrArg WeierstrassCurve.toAffine hC_Ω
        rw [galoisConj_variableChangeIsogeny H H' C_Ω _ σ hC']
        simp_rw [hC_fix]
        rfl
      rw [hiso_fix, (hε_def σ).1 hε_1]
    · have hnmem_K : σ.restrictNormal M ∉ K := by
        rw [hK, MonoidHom.mem_ker, ← hε_eq σ, hε_neg]
        decide
      have hσL_ne1 : σL ≠ 1 := fun h1 ↦ hnmem_K <| by
        have hfix_sub : L.fixingSubgroup = K := by
          rw [hL]; exact IntermediateField.fixingSubgroup_fixedField K
        rw [← hfix_sub]
        intro x
        have hx : (σL x : M) = (x : M) := congrArg (fun (f : L ≃ₐ[ℚ] L) ↦ (f x : M)) h1
        exact (AlgEquiv.restrictNormal_commutes (σ.restrictNormal M) L x).symm.trans hx
      have hcard_L : Nat.card (L ≃ₐ[ℚ] L) = 2 := by rw [IsGalois.card_aut_eq_finrank, hfin_L]
      have hσL_eq : σL = τ :=
        ((Nat.card_eq_two_iff' (1 : L ≃ₐ[ℚ] L)).mp hcard_L).unique hσL_ne1 hτ_ne1
      have hC_neg : C_Ω.map σ.toRingHom = C_Ω * (H⁄Ω).negVariableChange := by
        have hneg_map : (H.baseChange L).negVariableChange.map ιL.toRingHom =
            (H⁄Ω).negVariableChange := by
          rw [← WeierstrassCurve.negVariableChange_map, WeierstrassCurve.baseChange,
            WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
          congr 2
        rw [hCσ_map, hσL_eq, WeierstrassCurve.VariableChange.map_inv, hC_L_map, mul_inv_rev,
          WeierstrassCurve.negVariableChange_inv, WeierstrassCurve.VariableChange.map_mul,
          hneg_map]
      have hneg_smul : (H⁄Ω).negVariableChange • (H⁄Ω).toAffine = (H⁄Ω).toAffine :=
        congrArg WeierstrassCurve.toAffine (H⁄Ω).negVariableChange_smul_self
      have hC' : C_Ω.map σ.toRingHom • (H⁄Ω).toAffine = (H'⁄Ω).toAffine := by
        rw [hC_neg, mul_smul, hneg_smul]
        exact congrArg WeierstrassCurve.toAffine hC_Ω
      have hiso_neg : iso.galoisConj H H' σ =
          iso.comp (Isogeny.negIsogeny (H⁄Ω).toAffine) := by
        rw [galoisConj_variableChangeIsogeny H H' C_Ω _ σ hC']
        have hcomp : Isogeny.variableChangeIsogeny (C_Ω.map σ.toRingHom) hC' =
            iso.comp (Isogeny.variableChangeIsogeny (H⁄Ω).negVariableChange hneg_smul) := by
          rw [Isogeny.variableChangeIsogeny_comp]
          simp_rw [hC_neg]
        rw [hcomp, Isogeny.variableChangeIsogeny_negVariableChange]
      rw [hiso_neg, (hε_def σ).2 hε_neg]
      apply Isogeny.Hom.ofIsogeny_injective
      rw [← Isogeny.Hom.ofIsogeny_comp_ofIsogeny, ← Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
        ← Isogeny.Hom.ofIsogeny_comp_ofIsogeny, Isogeny.Hom.comp_assoc,
        ← Isogeny.Hom.comp_assoc (Isogeny.Hom.ofIsogeny (Isogeny.negIsogeny _)),
        Isogeny.Hom.ofIsogeny_comp_ofIsogeny, Isogeny.negIsogeny_comp_negIsogeny,
        ← Isogeny.Hom.id_def, Isogeny.Hom.id_comp, Isogeny.Hom.ofIsogeny_comp_ofIsogeny]
  have : IsGalois ℚ Ω := inferInstance
  obtain ⟨ψ, -, -⟩ :=
    (Isogeny.existsUnique_map_eq_iff_galoisFixed E H' (iso.comp φ)).mpr hiso_conj
  exact ⟨ψ⟩

private lemma ne_negIsogeny_comp {K : Type*} [Field K] [CharZero K]
    {E H : WeierstrassCurve K} [E.IsElliptic] [H.IsElliptic]
    (φ : Isogeny (E⁄(AlgebraicClosure K)).toAffine (H⁄(AlgebraicClosure K)).toAffine) :
    φ ≠ (Isogeny.negIsogeny (H⁄(AlgebraicClosure K)).toAffine).comp φ := by
  intro h
  have h1 : (2 : ℤ) • Isogeny.Hom.ofIsogeny φ = 0 := by
    have h' : Isogeny.Hom.ofIsogeny φ = -Isogeny.Hom.ofIsogeny φ := by
      rw [Isogeny.Hom.neg_ofIsogeny]
      exact congrArg Isogeny.Hom.ofIsogeny h
    rw [two_zsmul]
    calc Isogeny.Hom.ofIsogeny φ + Isogeny.Hom.ofIsogeny φ
        = Isogeny.Hom.ofIsogeny φ + -Isogeny.Hom.ofIsogeny φ := by nth_rw 2 [h']
      _ = 0 := add_neg_cancel _
  have hdeg := congrArg Isogeny.Hom.degree h1
  rw [Isogeny.Hom.degree_zsmul, Isogeny.Hom.degree_zero, Isogeny.Hom.degree_ofIsogeny] at hdeg
  simp [Isogeny.degree_ne_zero φ] at hdeg

private lemma galoisConj_eq_or_eq_negIsogeny_comp_of_not_hasGeometricCM
    (E H : WeierstrassCurve ℚ) [E.IsElliptic] [H.IsElliptic] (hcm : ¬ E.HasGeometricCM)
    (φ : Isogeny (E⁄(AlgebraicClosure ℚ)).toAffine (H⁄(AlgebraicClosure ℚ)).toAffine)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    φ.galoisConj E H σ = φ ∨
      φ.galoisConj E H σ = (Isogeny.negIsogeny (H⁄(AlgebraicClosure ℚ)).toAffine).comp φ := by
  let Ω := AlgebraicClosure ℚ
  let φσ := φ.galoisConj E H σ
  let g : Isogeny.Hom (E⁄Ω).toAffine (E⁄Ω).toAffine :=
    (Isogeny.Hom.ofIsogeny φσ.dual).comp (Isogeny.Hom.ofIsogeny φ)
  obtain ⟨k, hk⟩ := endomorphism_mem_range_intCast_of_not_hasGeometricCM hcm g
  have hdegσ : φσ.degree = φ.degree := degree_galoisConj E H φ σ
  have hdeg_g : g.degree = φ.degree ^ 2 := by
    rw [show g = Isogeny.Hom.ofIsogeny (φσ.dual.comp φ) from
        Isogeny.Hom.ofIsogeny_comp_ofIsogeny φσ.dual φ,
      Isogeny.Hom.degree_ofIsogeny, Isogeny.degree_comp, Isogeny.degree_dual, hdegσ, sq]
  have hdeg_k : ((k : Isogeny.Hom (E⁄Ω).toAffine (E⁄Ω).toAffine)).degree = k.natAbs ^ 2 := by
    rw [← zsmul_one k, Isogeny.Hom.degree_zsmul, Isogeny.Hom.one_def, Isogeny.Hom.degree_id,
      mul_one]
  have hnat : k.natAbs = φ.degree :=
    (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp (by rw [← hdeg_k, hk, hdeg_g])
  have hcomp_left : (Isogeny.Hom.ofIsogeny φσ).comp g =
      (φ.degree : ℤ) • Isogeny.Hom.ofIsogeny φ := by
    dsimp only [g]
    rw [← Isogeny.Hom.comp_assoc, ← Isogeny.Hom.dual_ofIsogeny, Isogeny.Hom.comp_dual_self,
      Isogeny.Hom.degree_ofIsogeny, hdegσ, Isogeny.Hom.nsmul_comp, Isogeny.Hom.id_comp,
      natCast_zsmul]
  have hcomp_k : (Isogeny.Hom.ofIsogeny φσ).comp g = k • Isogeny.Hom.ofIsogeny φσ := by
    rw [← hk, ← zsmul_one k, Isogeny.Hom.comp_zsmul, Isogeny.Hom.one_def, Isogeny.Hom.comp_id]
  have hrel : k • Isogeny.Hom.ofIsogeny φσ = (φ.degree : ℤ) • Isogeny.Hom.ofIsogeny φ :=
    hcomp_k.symm.trans hcomp_left
  have hne : ((φ.degree : ℤ).natAbs) ^ 2 ≠ 0 := by simp [Isogeny.degree_ne_zero φ]
  rcases Int.natAbs_eq k with hk_pos | hk_neg
  · left
    have h0 : (φ.degree : ℤ) •
        (Isogeny.Hom.ofIsogeny φσ - Isogeny.Hom.ofIsogeny φ) = 0 := by
      rw [smul_sub, sub_eq_zero]
      rwa [hk_pos, hnat] at hrel
    have hdeg0 := congrArg Isogeny.Hom.degree h0
    rw [Isogeny.Hom.degree_zsmul, Isogeny.Hom.degree_zero] at hdeg0
    exact Isogeny.Hom.ofIsogeny_injective (sub_eq_zero.mp
      ((Isogeny.Hom.degree_eq_zero_iff _).mp ((mul_eq_zero.mp hdeg0).resolve_left hne)))
  · right
    have h0 : (φ.degree : ℤ) •
        (Isogeny.Hom.ofIsogeny φσ + Isogeny.Hom.ofIsogeny φ) = 0 := by
      rw [hk_neg, hnat, neg_smul] at hrel
      rw [smul_add, add_eq_zero_iff_neg_eq]
      exact hrel
    have hdeg0 := congrArg Isogeny.Hom.degree h0
    rw [Isogeny.Hom.degree_zsmul, Isogeny.Hom.degree_zero] at hdeg0
    have hsum0 := (Isogeny.Hom.degree_eq_zero_iff _).mp ((mul_eq_zero.mp hdeg0).resolve_left hne)
    exact Isogeny.Hom.ofIsogeny_injective (by
      rw [← Isogeny.Hom.neg_ofIsogeny]
      exact add_eq_zero_iff_eq_neg.mp hsum0)

private def signChar (E H : WeierstrassCurve ℚ) [E.IsElliptic] [H.IsElliptic]
    (hcm : ¬ E.HasGeometricCM)
    (φ : Isogeny (E⁄(AlgebraicClosure ℚ)).toAffine (H⁄(AlgebraicClosure ℚ)).toAffine) :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* ℤˣ :=
  { toFun := fun σ ↦ if φ.galoisConj E H σ = φ then 1 else -1
    map_one' := by simp [Isogeny.galoisConj_one]
    map_mul' := fun σ τ ↦ by
      have hne := ne_negIsogeny_comp φ
      have hconj := galoisConj_eq_or_eq_negIsogeny_comp_of_not_hasGeometricCM E H hcm φ
      change (if φ.galoisConj E H (σ * τ) = φ then (1 : ℤˣ) else -1) =
        (if φ.galoisConj E H σ = φ then (1 : ℤˣ) else -1) *
          (if φ.galoisConj E H τ = φ then (1 : ℤˣ) else -1)
      rw [← Isogeny.galoisConj_galoisConj E H φ σ τ]
      rcases hconj σ with hσ | hσ <;> rcases hconj τ with hτ | hτ
      · simp [hσ, hτ]
      · simp [hσ, hτ, Isogeny.galoisConj_comp, galoisConj_negIsogeny, hne.symm]
      · simp [hσ, hτ, hne.symm]
      · have heq : (φ.galoisConj E H τ).galoisConj E H σ = φ := by
          rw [hτ, Isogeny.galoisConj_comp, galoisConj_negIsogeny, hσ]
          apply Isogeny.Hom.ofIsogeny_injective
          rw [← Isogeny.Hom.ofIsogeny_comp_ofIsogeny, ← Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
            ← Isogeny.Hom.comp_assoc, Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
            Isogeny.negIsogeny_comp_negIsogeny, ← Isogeny.Hom.id_def, Isogeny.Hom.id_comp]
        rw [heq]
        simp [hσ, hτ, hne.symm] }

private lemma signChar_spec (E H : WeierstrassCurve ℚ) [E.IsElliptic] [H.IsElliptic]
    (hcm : ¬ E.HasGeometricCM)
    (φ : Isogeny (E⁄(AlgebraicClosure ℚ)).toAffine (H⁄(AlgebraicClosure ℚ)).toAffine)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (signChar E H hcm φ σ = 1 → φ.galoisConj E H σ = φ) ∧
    (signChar E H hcm φ σ = -1 →
      φ.galoisConj E H σ = (Isogeny.negIsogeny (H⁄(AlgebraicClosure ℚ)).toAffine).comp φ) := by
  constructor
  · intro h1
    dsimp only [signChar, MonoidHom.coe_mk, OneHom.coe_mk] at h1
    split_ifs at h1 with h
    · exact h
    · exact absurd h1 (by decide)
  · intro hneg
    refine (galoisConj_eq_or_eq_negIsogeny_comp_of_not_hasGeometricCM E H hcm φ σ).resolve_left ?_
    intro h
    dsimp only [signChar, MonoidHom.coe_mk, OneHom.coe_mk] at hneg
    simp [h] at hneg

private lemma factor_signChar_through_finiteNormal
    (E H : WeierstrassCurve ℚ)
    (φ : Isogeny (E⁄(AlgebraicClosure ℚ)).toAffine (H⁄(AlgebraicClosure ℚ)).toAffine)
    (ε : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* ℤˣ)
    (hε_fix : ∀ σ, φ.galoisConj E H σ = φ → ε σ = 1) :
    ∃ (M : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : FiniteDimensional ℚ M)
      (_ : IsGalois ℚ M) (εM : (M ≃ₐ[ℚ] M) →* ℤˣ),
      ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ε σ = εM (σ.restrictNormal M) := by
  let Ω := AlgebraicClosure ℚ
  obtain ⟨s, hs⟩ := exists_finset_galoisConj_eq_self E H φ
  let S : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ (s : Set Ω)
  have : FiniteDimensional ℚ S := IntermediateField.finiteDimensional_adjoin fun x _ ↦
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let M : IntermediateField ℚ Ω := IntermediateField.normalClosure ℚ S Ω
  have hMfin : FiniteDimensional ℚ M := inferInstance
  have hMgal : IsGalois ℚ M := inferInstance
  let π : (Ω ≃ₐ[ℚ] Ω) →* (M ≃ₐ[ℚ] M) := AlgEquiv.restrictNormalHom M
  have hle : π.ker ≤ ε.ker := fun σ hσ ↦ by
    rw [MonoidHom.mem_ker]
    refine hε_fix σ (hs σ fun x hx ↦ ?_)
    have hfix := (AlgEquiv.restrictNormal_eq_one_iff M σ).mp hσ
    exact hfix x (IntermediateField.le_normalClosure S (IntermediateField.subset_adjoin ℚ _ hx))
  let eQ := QuotientGroup.quotientKerEquivOfSurjective π (AlgEquiv.restrictNormalHom_surjective Ω)
  let εM : (M ≃ₐ[ℚ] M) →* ℤˣ := (QuotientGroup.lift π.ker ε hle).comp eQ.symm.toMonoidHom
  refine ⟨M, hMfin, hMgal, εM, fun σ ↦ ?_⟩
  have heQ : eQ.symm (σ.restrictNormal M) = QuotientGroup.mk σ := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  dsimp only [εM, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [heQ, QuotientGroup.lift_mk]

private lemma finrank_fixedField_ker_eq_two
    (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ M] [IsGalois ℚ M]
    (εM : (M ≃ₐ[ℚ] M) →* ℤˣ) (hne : εM ≠ 1) :
    Module.finrank ℚ (IntermediateField.fixedField εM.ker) = 2 ∧
      ∃ g₀ : M ≃ₐ[ℚ] M, g₀ ∉ εM.ker := by
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : M ≃ₐ[ℚ] M, εM g₀ ≠ 1 := by
    by_contra h
    push Not at h
    exact hne (MonoidHom.ext h)
  have hg₀_neg : εM g₀ = -1 := (Int.units_eq_one_or (εM g₀)).resolve_left hg₀
  have hsurj : Function.Surjective εM := fun u ↦
    (Int.units_eq_one_or u).elim (fun h ↦ ⟨1, h ▸ map_one εM⟩) (fun h ↦ ⟨g₀, h ▸ hg₀_neg⟩)
  have hcard_units : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have hK_idx : εM.ker.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective εM hsurj,
      Nat.card_congr Subgroup.topEquiv.toEquiv, hcard_units]
  have hfin_L : Module.finrank ℚ (IntermediateField.fixedField εM.ker) = 2 := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField, hK_idx]
  exact ⟨hfin_L, g₀, fun hmem ↦ hg₀ hmem⟩

private lemma exists_trace_zero_notMem_range_algebraMap (L : Type*) [Field L] [Algebra ℚ L]
    [Algebra.IsQuadraticExtension ℚ L] :
    ∃ θ : L, θ ∉ Set.range (algebraMap ℚ L) ∧ Algebra.trace ℚ L θ = 0 := by
  obtain ⟨α, hα⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap ℚ L
  let θ : L := α - algebraMap ℚ L (Algebra.trace ℚ L α / 2)
  refine ⟨θ, fun ⟨c, hc⟩ ↦ hα ⟨c + Algebra.trace ℚ L α / 2, ?_⟩, ?_⟩
  · rw [map_add, hc]
    dsimp only [θ]
    ring
  · dsimp only [θ]
    rw [map_sub, Algebra.trace_algebraMap, nsmul_eq_mul,
      Algebra.IsQuadraticExtension.finrank_eq_two ℚ L]
    push_cast
    ring

/-- **Lemma 4.6 core (`lem_Q_isog`).** If `E` and `H` are elliptic curves over `ℚ` without geometric
complex multiplication and are `ℚbar`-isogenous, then `E` is `ℚ`-isogenous to some quadratic
twist of `H`. -/
theorem lem_Q_isog_core (E H : WeierstrassCurve ℚ) [E.IsElliptic] [H.IsElliptic]
    (hcm : ¬ E.HasGeometricCM)
    (hisog : Nonempty (Isogeny (E⁄(AlgebraicClosure ℚ)).toAffine
      (H⁄(AlgebraicClosure ℚ)).toAffine)) :
    ∃ (H' : WeierstrassCurve ℚ) (_ : H'.IsElliptic),
      IsQuadraticTwistOf H H' ∧ Nonempty (Isogeny E.toAffine H'.toAffine) := by
  let Ω := AlgebraicClosure ℚ
  have : IsGalois ℚ Ω := inferInstance
  obtain ⟨φ⟩ := hisog
  let ε := signChar E H hcm φ
  have hε_def := signChar_spec E H hcm φ
  have hε_fix : ∀ σ, φ.galoisConj E H σ = φ → ε σ = 1 := fun σ h ↦ by
    dsimp only [ε, signChar, MonoidHom.coe_mk, OneHom.coe_mk]
    simp [h]
  obtain ⟨M, _, _, εM, hε_eq⟩ := factor_signChar_through_finiteNormal E H φ ε hε_fix
  by_cases htriv : εM = 1
  · have hfix : ∀ σ : Ω ≃ₐ[ℚ] Ω, φ.galoisConj E H σ = φ := fun σ ↦
      (hε_def σ).1 (by rw [hε_eq σ, htriv, MonoidHom.one_apply])
    obtain ⟨φ₀, -, -⟩ := (Isogeny.existsUnique_map_eq_iff_galoisFixed E H φ).mpr hfix
    obtain ⟨C, hC⟩ := H.exists_smul_eq_quadraticTwistOf_add_mul (-1 / 2 : ℚ) (1 / 2 : ℚ)
      (by norm_num)
    have hC' : C⁻¹ • H.quadraticTwistOf 0
        (-(⟨1 / 4, 4, by norm_num, by norm_num⟩ : ℚˣ) : ℚ) = H := by
      have h0 : (-1 / 2 : ℚ) + (1 / 2 : ℚ) = 0 := by norm_num
      have h14 : (-1 / 2 : ℚ) * (1 / 2 : ℚ) = -(⟨1 / 4, 4, by norm_num, by norm_num⟩ : ℚˣ) := by
        norm_num
      rw [← h0, ← h14, ← hC, inv_smul_smul]
    exact ⟨H, inferInstance, ⟨⟨1 / 4, 4, by norm_num, by norm_num⟩, C⁻¹, hC'⟩, ⟨φ₀⟩⟩
  · obtain ⟨hfin_L, g₀, hg₀⟩ := finrank_fixedField_ker_eq_two M εM htriv
    let L : IntermediateField ℚ M := IntermediateField.fixedField εM.ker
    have : Algebra.IsQuadraticExtension ℚ L := ⟨hfin_L⟩
    have : IsGalois ℚ L := inferInstance
    obtain ⟨θ, hθ_nmem, hθ_trace⟩ := exists_trace_zero_notMem_range_algebraMap L
    have hθ_ne0 : θ ≠ 0 := fun h0 ↦ hθ_nmem ⟨0, by rw [map_zero, h0]⟩
    have hnorm_ne0 : Algebra.norm ℚ θ ≠ 0 := by
      rwa [ne_eq, Algebra.norm_eq_zero_iff]
    let d : ℚˣ := Units.mk0 (-Algebra.norm ℚ θ) (neg_ne_zero.mpr hnorm_ne0)
    let H' : WeierstrassCurve ℚ := H.quadraticTwistOf 0 (-d)
    have hH'_eq : H' = H.quadraticTwistOf (Algebra.trace ℚ L θ) (Algebra.norm ℚ θ) := by
      dsimp only [H', d]
      rw [hθ_trace, Units.val_mk0, neg_neg]
    let τ : L ≃ₐ[ℚ] L := g₀.restrictNormal L
    have hτ_ne1 : τ ≠ 1 := fun h1 ↦ hg₀ <| by
      rw [← IntermediateField.fixingSubgroup_fixedField εM.ker]
      intro x
      exact (AlgEquiv.restrictNormal_commutes g₀ L x).symm.trans
        (congrArg (fun (f : L ≃ₐ[ℚ] L) ↦ (f x : M)) h1)
    let C_L := H.quadraticTwistOfTraceNormVariableChange hθ_nmem hτ_ne1
    have hC_L : C_L • (H'.baseChange L) = H.baseChange L := by
      rw [hH'_eq]
      exact H.quadraticTwistOfTraceNormVariableChange_smul_baseChange hθ_nmem hτ_ne1
    exact ⟨H', isElliptic_quadraticTwistOf_neg H d, ⟨d, 1, one_smul _ _⟩,
      descend_quadraticTwist_case E H H' φ ε hε_def εM hε_eq rfl rfl
        hfin_L τ hτ_ne1 C_L hC_L (H.map_quadraticTwistOfTraceNormVariableChange hθ_nmem hτ_ne1)⟩

end SelmerCompanions

end
