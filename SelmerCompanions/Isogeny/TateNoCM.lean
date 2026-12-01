module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import SelmerCompanions.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois

import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Determinant
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Galois Descent of Endomorphisms and Non-CM from Tate Uniformization

This module proves `not_hasGeometricCM_of_not_hasPotentialGoodReduction`: an elliptic curve over
an elliptic curve over a number field that fails to have potential good reduction at some finite
place has no geometric complex multiplication. It also exports finite-Galois descent and
endomorphism-transport helpers used by `SelmerCompanions.Isogeny.QuadraticTwistDescent`.
-/

public section

noncomputable section

open TauCeti
open ValuativeRel
-- `Classical` supplies decidable equality on `AlgebraicClosure` / `SeparableClosure`.
open scoped NumberField WeierstrassCurve Classical

namespace SelmerCompanions

/-! ## Finite Galois Descent and Endomorphism Transport Helpers -/

/-- Any geometric isogeny `(W₁⁄K) ⟶ (W₂⁄K)` is fixed by automorphisms fixing a finite subset of
`K`. -/
theorem exists_finset_galoisConj_eq_self {F K : Type*} [Field F] [Field K] [Algebra F K]
    (W₁ W₂ : WeierstrassCurve F) (φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine) :
    ∃ s : Finset K, ∀ σ : K ≃ₐ[F] K, (∀ x ∈ s, σ x = x) → φ.galoisConj W₁ W₂ σ = φ := by
  obtain ⟨s₁, hs₁⟩ := WeierstrassCurve.exists_finset_functionFieldGaloisAction_eq_self W₁
    (φ.pullback (AdjoinRoot.of (W₂⁄K).toAffine.polynomial Polynomial.X))
  obtain ⟨s₂, hs₂⟩ := WeierstrassCurve.exists_finset_functionFieldGaloisAction_eq_self W₁
    (φ.pullback (AdjoinRoot.root (W₂⁄K).toAffine.polynomial))
  refine ⟨s₁ ∪ s₂, fun σ hσ ↦ ?_⟩
  refine Isogeny.ext (WeierstrassCurve.Affine.CoordinateRing.algHom_ext ?_ ?_)
  · simp only [Isogeny.galoisConj_pullback, CoordinatePullback.galoisConj_apply,
      WeierstrassCurve.coordinateRingGaloisAction_of, Polynomial.map_X]
    exact hs₁ σ fun x hx ↦ hσ x (Finset.mem_union_left _ hx)
  · simp only [Isogeny.galoisConj_pullback, CoordinatePullback.galoisConj_apply,
      WeierstrassCurve.coordinateRingGaloisAction_root]
    exact hs₂ σ fun x hx ↦ hσ x (Finset.mem_union_right _ hx)

/-- Pushing a non-integer endomorphism forward along a ring homomorphism preserves non-integrality.
-/
theorem map_notMem_range_intCast {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    {E : WeierstrassCurve.Affine K} [E.IsElliptic]
    (f : Isogeny.Hom E E) (hf : f ∉ Set.range ((↑) : ℤ → Isogeny.Hom E E)) :
    f.map ι ∉ Set.range ((↑) : ℤ → Isogeny.Hom (E.map ι) (E.map ι)) := by
  rintro ⟨n, hn⟩
  apply hf
  refine ⟨n, Isogeny.Hom.map_injective ι ?_⟩
  dsimp only
  rw [← Isogeny.Hom.mapRingHom_apply, map_intCast]
  exact hn

/-- Transports a non-integer endomorphism across an equality of affine Weierstrass curves. -/
theorem exists_endomorphism_notMem_range_intCast_of_eq {L : Type*} [Field L]
    {E₁ E₂ : WeierstrassCurve.Affine L} [E₁.IsElliptic] [E₂.IsElliptic] (h : E₁ = E₂)
    (f : Isogeny.Hom E₁ E₁) (hf : f ∉ Set.range ((↑) : ℤ → Isogeny.Hom E₁ E₁)) :
    ∃ g : Isogeny.Hom E₂ E₂, g ∉ Set.range ((↑) : ℤ → Isogeny.Hom E₂ E₂) := by
  subst h
  exact ⟨f, hf⟩

private lemma variableChangeIsogeny_one_fieldPullback_genericX {K : Type*} [Field K]
    {W₁ W₂ : WeierstrassCurve K}
    (h : (1 : WeierstrassCurve.VariableChange K) • W₁.toAffine = W₂.toAffine) :
    (Isogeny.variableChangeIsogeny (1 : WeierstrassCurve.VariableChange K) h).fieldPullback
        W₂.toAffine.genericX =
      W₁.toAffine.genericX := by
  have hx :
      (WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv
          (1 : WeierstrassCurve.VariableChange K) h).symm
          (AdjoinRoot.of W₂.toAffine.polynomial Polynomial.X) =
        AdjoinRoot.of W₁.toAffine.polynomial Polynomial.X := by
    rw [WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm_of_X, inv_one,
      WeierstrassCurve.VariableChange.one_def]
    simp
  rw [WeierstrassCurve.Affine.genericX_def, WeierstrassCurve.Affine.genericX_def]
  simp only [WeierstrassCurve.Affine.CoordinateRing.mk, AdjoinRoot.mk_C,
    Isogeny.fieldPullback_algebraMap, Isogeny.variableChangeIsogeny_pullback,
    Isogeny.variableChangePullback_apply, hx]

private lemma variableChangeIsogeny_one_fieldPullback_genericY {K : Type*} [Field K]
    {W₁ W₂ : WeierstrassCurve K}
    (h : (1 : WeierstrassCurve.VariableChange K) • W₁.toAffine = W₂.toAffine) :
    (Isogeny.variableChangeIsogeny (1 : WeierstrassCurve.VariableChange K) h).fieldPullback
        W₂.toAffine.genericY =
      W₁.toAffine.genericY := by
  have hy :
      (WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv
          (1 : WeierstrassCurve.VariableChange K) h).symm
          (AdjoinRoot.root W₂.toAffine.polynomial) =
        AdjoinRoot.root W₁.toAffine.polynomial := by
    rw [WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm_root, inv_one,
      WeierstrassCurve.VariableChange.one_def]
    simp
  rw [WeierstrassCurve.Affine.genericY_def, WeierstrassCurve.Affine.genericY_def]
  simp only [WeierstrassCurve.Affine.CoordinateRing.mk, AdjoinRoot.mk_X,
    Isogeny.fieldPullback_algebraMap, Isogeny.variableChangeIsogeny_pullback,
    Isogeny.variableChangePullback_apply, hy]

private lemma variableChangeIsogeny_one_fieldPullback_equivariant {K : Type*} [Field K]
    {W₁ W₂ : WeierstrassCurve K}
    (h : (1 : WeierstrassCurve.VariableChange K) • W₁.toAffine = W₂.toAffine)
    (g₁ : W₁.toAffine.FunctionField →+* W₁.toAffine.FunctionField)
    (g₂ : W₂.toAffine.FunctionField →+* W₂.toAffine.FunctionField)
    (σ : K →+* K)
    (hg₁_alg : ∀ a : K, g₁ (algebraMap K W₁.toAffine.FunctionField a) =
      algebraMap K W₁.toAffine.FunctionField (σ a))
    (hg₁_X : g₁ W₁.toAffine.genericX = W₁.toAffine.genericX)
    (hg₁_Y : g₁ W₁.toAffine.genericY = W₁.toAffine.genericY)
    (hg₂_alg : ∀ a : K, g₂ (algebraMap K W₂.toAffine.FunctionField a) =
      algebraMap K W₂.toAffine.FunctionField (σ a))
    (hg₂_X : g₂ W₂.toAffine.genericX = W₂.toAffine.genericX)
    (hg₂_Y : g₂ W₂.toAffine.genericY = W₂.toAffine.genericY)
    (z : W₂.toAffine.FunctionField) :
    g₁ ((Isogeny.variableChangeIsogeny (1 : WeierstrassCurve.VariableChange K) h).fieldPullback
        z) =
      (Isogeny.variableChangeIsogeny (1 : WeierstrassCurve.VariableChange K) h).fieldPullback
        (g₂ z) := by
  let e := Isogeny.variableChangeIsogeny (1 : WeierstrassCurve.VariableChange K) h
  have heq : g₁.comp e.fieldPullback.toRingHom = e.fieldPullback.toRingHom.comp g₂ := by
    apply WeierstrassCurve.Affine.FunctionField.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        hg₂_alg, AlgHom.commutes, hg₁_alg]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hg₂_X, variableChangeIsogeny_one_fieldPullback_genericX, hg₁_X]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hg₂_Y, variableChangeIsogeny_one_fieldPullback_genericY, hg₁_Y]
  exact RingHom.congr_fun heq z

private lemma variableChangeIsogeny_one_comp_id {K : Type*} [Field K]
    {E₁ E₂ : WeierstrassCurve.Affine K}
    (h₁ : (1 : WeierstrassCurve.VariableChange K) • E₂ = E₁)
    (h₂ : (1 : WeierstrassCurve.VariableChange K) • E₁ = E₂) :
    (Isogeny.variableChangeIsogeny 1 h₁).comp (Isogeny.variableChangeIsogeny 1 h₂) =
      Isogeny.id E₁ := by
  rw [Isogeny.variableChangeIsogeny_comp]
  convert Isogeny.variableChangeIsogeny_one (one_smul (WeierstrassCurve.VariableChange K) E₁)
    using 2
  exact one_mul 1

private lemma isogenyHom_conj_notMem_range_intCast {L : Type*} [Field L]
    {E₁ E₂ : WeierstrassCurve.Affine L} [E₁.IsElliptic] [E₂.IsElliptic]
    (e : Isogeny E₁ E₂) (e_inv : Isogeny E₂ E₁)
    (he₁₂ : e_inv.comp e = Isogeny.id E₁)
    (f : Isogeny.Hom E₁ E₁) (hf : f ∉ Set.range ((↑) : ℤ → Isogeny.Hom E₁ E₁)) :
    (Isogeny.Hom.ofIsogeny e).comp (f.comp (Isogeny.Hom.ofIsogeny e_inv)) ∉
      Set.range ((↑) : ℤ → Isogeny.Hom E₂ E₂) := by
  rintro ⟨n, hn⟩
  apply hf
  refine ⟨n, ?_⟩
  have he : (Isogeny.Hom.ofIsogeny e_inv).comp (Isogeny.Hom.ofIsogeny e) = Isogeny.Hom.id E₁ := by
    rw [Isogeny.Hom.ofIsogeny_comp_ofIsogeny, he₁₂, ← Isogeny.Hom.id_def]
  have hconj : f = (Isogeny.Hom.ofIsogeny e_inv).comp
      (((Isogeny.Hom.ofIsogeny e).comp (f.comp (Isogeny.Hom.ofIsogeny e_inv))).comp
        (Isogeny.Hom.ofIsogeny e)) := by
    simp only [← Isogeny.Hom.comp_assoc, he, Isogeny.Hom.id_comp]
    rw [Isogeny.Hom.comp_assoc, he, Isogeny.Hom.comp_id]
  have hrhs : (Isogeny.Hom.ofIsogeny e_inv).comp
      ((↑n : Isogeny.Hom E₂ E₂).comp (Isogeny.Hom.ofIsogeny e)) =
      (↑n : Isogeny.Hom E₁ E₁) := by
    have hn₂ : (↑n : Isogeny.Hom E₂ E₂) = n • Isogeny.Hom.id E₂ := by
      rw [← zsmul_one, Isogeny.Hom.one_def]
    have hn₁ : (↑n : Isogeny.Hom E₁ E₁) = n • Isogeny.Hom.id E₁ := by
      rw [← zsmul_one, Isogeny.Hom.one_def]
    rw [hn₂, hn₁, Isogeny.Hom.zsmul_comp, Isogeny.Hom.comp_zsmul, Isogeny.Hom.id_comp, he]
  rw [hconj, ← hn, hrhs]

private lemma exists_descent_endomorphism_finiteNormal {F K : Type*} [Field F] [Field K]
    [Algebra F K] [IsGalois F K] (E : WeierstrassCurve F) [E.IsElliptic]
    (f : Isogeny.Hom (E⁄K).toAffine (E⁄K).toAffine)
    (hf : f ∉ Set.range ((↑) : ℤ → Isogeny.Hom (E⁄K).toAffine (E⁄K).toAffine)) :
    ∃ (M : IntermediateField F K) (_ : FiniteDimensional F M) (_ : IsGalois F M)
      (fM : Isogeny.Hom (E⁄M).toAffine (E⁄M).toAffine),
      fM ∉ Set.range ((↑) : ℤ → Isogeny.Hom (E⁄M).toAffine (E⁄M).toAffine) := by
  rcases Isogeny.Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · exact False.elim (hf ⟨0, by simp⟩)
  obtain ⟨s, hs⟩ := exists_finset_galoisConj_eq_self E E φ
  let S : IntermediateField F K := IntermediateField.adjoin F (s : Set K)
  have hSfin : FiniteDimensional F S :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let M : IntermediateField F K := IntermediateField.normalClosure F S K
  have hMfin : FiniteDimensional F M := inferInstance
  have hMnorm : Normal F M := inferInstance
  have : Algebra.IsSeparable F K := IsGalois.to_isSeparable
  have hMsep : Algebra.IsSeparable F M := inferInstance
  have hMgal : IsGalois F M := {}
  have hEM : (E⁄M)⁄K = E⁄K := by
    simpa [WeierstrassCurve.baseChange] using E.map_baseChange (IsScalarTower.toAlgHom F M K)
  let e₁ : Isogeny ((E⁄M)⁄K).toAffine (E⁄K).toAffine :=
    Isogeny.variableChangeIsogeny 1 (by rw [one_smul]; exact congrArg WeierstrassCurve.toAffine hEM)
  let e₂ : Isogeny (E⁄K).toAffine ((E⁄M)⁄K).toAffine :=
    Isogeny.variableChangeIsogeny 1
      (by rw [one_smul]; exact congrArg WeierstrassCurve.toAffine hEM.symm)
  let φ' : Isogeny ((E⁄M)⁄K).toAffine ((E⁄M)⁄K).toAffine := e₂.comp (φ.comp e₁)
  have hequiv : ∀ (σ : K ≃ₐ[M] K) z,
      (E⁄M).functionFieldGaloisAction σ (φ'.fieldPullback z) =
        φ'.fieldPullback ((E⁄M).functionFieldGaloisAction σ z) := by
    intro σ z
    have hfix : φ.galoisConj E E (σ.restrictScalars F) = φ := hs (σ.restrictScalars F) fun x hx ↦
      σ.commutes ⟨x, IntermediateField.le_normalClosure S
        (IntermediateField.subset_adjoin F (s : Set K) hx)⟩
    have hφeq := (Isogeny.galoisConj_eq_iff_fieldPullback_equivariant E E φ
      (σ.restrictScalars F)).mp hfix
    have heq₁ : ∀ w,
        ((E⁄M).functionFieldGaloisAction σ) (e₁.fieldPullback w) =
          e₁.fieldPullback (E.functionFieldGaloisAction (σ.restrictScalars F) w) :=
      variableChangeIsogeny_one_fieldPullback_equivariant _
        ((E⁄M).functionFieldGaloisAction σ).toRingHom
        (E.functionFieldGaloisAction (σ.restrictScalars F)).toRingHom σ.toRingHom
        (fun a ↦ WeierstrassCurve.functionFieldGaloisAction_algebraMap _ _ _)
        (WeierstrassCurve.functionFieldGaloisAction_genericX _ _)
        (WeierstrassCurve.functionFieldGaloisAction_genericY _ _)
        (fun a ↦ WeierstrassCurve.functionFieldGaloisAction_algebraMap _ _ _)
        (WeierstrassCurve.functionFieldGaloisAction_genericX _ _)
        (WeierstrassCurve.functionFieldGaloisAction_genericY _ _)
    have heq₂ : ∀ w,
        (E.functionFieldGaloisAction (σ.restrictScalars F)) (e₂.fieldPullback w) =
          e₂.fieldPullback ((E⁄M).functionFieldGaloisAction σ w) :=
      variableChangeIsogeny_one_fieldPullback_equivariant _
        (E.functionFieldGaloisAction (σ.restrictScalars F)).toRingHom
        ((E⁄M).functionFieldGaloisAction σ).toRingHom σ.toRingHom
        (fun a ↦ WeierstrassCurve.functionFieldGaloisAction_algebraMap _ _ _)
        (WeierstrassCurve.functionFieldGaloisAction_genericX _ _)
        (WeierstrassCurve.functionFieldGaloisAction_genericY _ _)
        (fun a ↦ WeierstrassCurve.functionFieldGaloisAction_algebraMap _ _ _)
        (WeierstrassCurve.functionFieldGaloisAction_genericX _ _)
        (WeierstrassCurve.functionFieldGaloisAction_genericY _ _)
    simp only [φ', Isogeny.comp_fieldPullback, AlgHom.comp_apply]
    rw [heq₁, hφeq, heq₂]
  have : IsGalois M K := IsGalois.tower_top_of_isGalois F M K
  obtain ⟨ψ, hψ, -⟩ :=
    (Isogeny.existsUnique_map_eq_iff_galoisEquivariant (E⁄M) (E⁄M) φ').mpr hequiv
  refine ⟨M, hMfin, hMgal, Isogeny.Hom.ofIsogeny ψ, ?_⟩
  rintro ⟨n, hn⟩
  have he₂₁ : e₁.comp e₂ = Isogeny.id (E⁄K).toAffine := variableChangeIsogeny_one_comp_id _ _
  have hφ' : Isogeny.Hom.ofIsogeny φ' ∉ Set.range ((↑) : ℤ →
      Isogeny.Hom ((E⁄M)⁄K).toAffine ((E⁄M)⁄K).toAffine) := by
    have heq : Isogeny.Hom.ofIsogeny φ' = (Isogeny.Hom.ofIsogeny e₂).comp
        ((Isogeny.Hom.ofIsogeny φ).comp (Isogeny.Hom.ofIsogeny e₁)) := by
      simp [φ', Isogeny.Hom.ofIsogeny_comp_ofIsogeny]
    rw [heq]
    exact isogenyHom_conj_notMem_range_intCast e₂ e₁ he₂₁ (Isogeny.Hom.ofIsogeny φ) hf
  apply hφ'
  refine ⟨n, ?_⟩
  have h1 : ((Isogeny.Hom.ofIsogeny ψ).map (algebraMap M K)) =
      (↑n : Isogeny.Hom ((E⁄M).toAffine.map (algebraMap M K))
        ((E⁄M).toAffine.map (algebraMap M K))) := by
    rw [← hn, ← Isogeny.Hom.mapRingHom_apply, map_intCast]
  rw [Isogeny.Hom.ofIsogeny_map] at h1
  have hmap : Isogeny.Hom.ofIsogeny (ψ.map (algebraMap M K)) =
      (↑n : Isogeny.Hom ((E⁄M)⁄K).toAffine ((E⁄M)⁄K).toAffine) := h1
  rw [hψ] at hmap
  exact hmap.symm

/-! ## Non-CM from Failure of Potential Good Reduction -/

private lemma pointMap_tateDivisionPoint_sub {K L : Type*} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [NormedField L] [NormedAlgebra K L] [CompleteSpace L]
    [IsUltrametricDist L] [DecidableEq L] (q : Kˣ) (hq : ‖(q : K)‖ < 1) (n : ℕ)
    (σ : L →ₐ[K] L) (hσ : Continuous σ) (u : Lˣ)
    (hu : u ^ n = Units.map (algebraMap K L : K →* L) q) (ζ : rootsOfUnity n L)
    (hζ : Units.map (σ : L →* L) u = (ζ : Lˣ) * u) :
    WeierstrassCurve.Affine.Point.map σ
        (tateDivisionPoint q hq n u hu : ((tateCurveAt q hq)⁄L).toAffine.Point) -
      (tateDivisionPoint q hq n u hu : ((tateCurveAt q hq)⁄L).toAffine.Point) =
      (tateRootsOfUnityHom L q hq n (.ofMul ζ) : ((tateCurveAt q hq)⁄L).toAffine.Point) := by
  simp only [coe_tateDivisionPoint, coe_tateRootsOfUnityHom]
  rw [map_tateUnitHom q hq σ hσ, hζ, ofMul_mul, map_add, add_sub_cancel_right, toMul_ofMul]

private lemma exists_inertia_ne_self_of_pow_eq_algebraMap
    {M : Type*} [NormedField M] [CharZero M] [ValuativeRel M]
    [IsNonarchimedeanLocalField M] [CompleteSpace M] [IsUltrametricDist M]
    (q : Mˣ) {r : ℕ} (hr_pos : 0 < r)
    (hr_not_dvd : ¬ (r : ℤ) ∣ (normalizedValuation M q).toAdd)
    (w_val : AlgebraicClosure M)
    (hw_pow : w_val ^ r = algebraMap M (AlgebraicClosure M) q) :
    ∃ σ : Field.absoluteGaloisGroup M,
      σ ∈ inertiaSubgroup M ∧ (show AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M from σ) w_val ≠
        w_val := by
  let Mbar := AlgebraicClosure M
  have hw_ne : w_val ≠ 0 := by
    intro h0
    rw [h0, zero_pow hr_pos.ne'] at hw_pow
    exact q.ne_zero ((algebraMap M Mbar).injective (by simpa using hw_pow.symm))
  by_contra hfix_all
  push Not at hfix_all
  let Ew : IntermediateField M Mbar := IntermediateField.adjoin M {w_val}
  have hEw_fin : FiniteDimensional M Ew :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic w_val).isIntegral
  have hEw_sep : Algebra.IsSeparable M Ew := inferInstance
  let := finiteIntermediateFieldValuativeRel M Mbar Ew
  let := finiteIntermediateFieldTopology M Mbar Ew
  have := finiteIntermediateField_isNonarchimedeanLocalField M Mbar Ew
  have := finiteIntermediateField_valuativeExtension M Mbar Ew
  have hle : inertiaSubgroup M ≤ (Ew.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup M)) := by
    let H : Subgroup (Mbar ≃ₐ[M] Mbar) := inertiaSubgroup M
    change H ≤ Ew.fixingSubgroup
    rw [← IntermediateField.le_fixedField_iff_le_fixingSubgroup]
    exact IntermediateField.adjoin_simple_le_iff.mpr fun σ ↦
      hfix_all (show Field.absoluteGaloisGroup M from σ.1) σ.2
  have hur : IsUnramified M Ew := (inertiaSubgroup_le_fixingSubgroup_iff Ew).mp hle
  let wEw : Ew := ⟨w_val, IntermediateField.mem_adjoin_simple_self M w_val⟩
  have hwEw_ne : wEw ≠ 0 := fun h ↦ hw_ne (congrArg Subtype.val h)
  let y : Ewˣ := Units.mk0 wEw hwEw_ne
  have hy : Units.map (algebraMap M Ew : M →* Ew) q = y ^ r := Units.ext (Subtype.ext hw_pow.symm)
  have hval := congrArg Multiplicative.toAdd (hur.normalizedValuation_algebraMap q)
  rw [hy, map_pow, toAdd_pow, nsmul_eq_mul] at hval
  exact hr_not_dvd ⟨(normalizedValuation Ew y).toAdd, hval.symm⟩

/-- Kummer/inertia helper on `tateCurveAt q`: constructs a finite Galois extension `L/M`
trivialising the `N`-torsion, together with an inertia automorphism `σL` fixing `μ_N` and
multiplying a root of `q` by `ζ_N ^ m₀` with `¬ r ∣ m₀`. -/
private lemma tateCurveAt_kummer_inertia
    {M : Type*} [NormedField M] [CharZero M] [ValuativeRel M]
    [IsNonarchimedeanLocalField M] [CompleteSpace M] [IsUltrametricDist M]
    (q : Mˣ)
    {r N : ℕ} (hr_pos : 0 < r) (hr_not_dvd : ¬ (r : ℤ) ∣ (normalizedValuation M q).toAdd)
    (hN0 : N ≠ 0) (hr_dvd_N : r ∣ N) (hN_cop : N.Coprime (ringChar 𝓀[M])) :
    ∃ (L : IntermediateField M (AlgebraicClosure M)) (_ : FiniteDimensional M L) (_ : Normal M L)
      (ζL : rootsOfUnity N L) (uL : Lˣ) (σL : L ≃ₐ[M] L) (m₀ : ℤ),
      uL ^ N = Units.map (algebraMap M L : M →* L) q ∧
      IsPrimitiveRoot ((ζL : Lˣ) : L) N ∧
      σL ((ζL : Lˣ) : L) = ((ζL : Lˣ) : L) ∧
      Units.map (σL : L →* L) uL = (ζL ^ m₀ : Lˣ) * uL ∧
      ¬ (r : ℤ) ∣ m₀ := by
  have : NeZero N := ⟨hN0⟩
  let Mbar := AlgebraicClosure M
  have hN_Mbar : (N : Mbar) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have : NeZero (N : Mbar) := ⟨hN_Mbar⟩
  obtain ⟨ζbar_val, hζbar_prim⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Mbar N
  let ζbar : rootsOfUnity N Mbar :=
    ⟨IsUnit.unit (hζbar_prim.isUnit hN0), (mem_rootsOfUnity N _).mpr (by
      ext; simp [hζbar_prim.pow_eq_one])⟩
  obtain ⟨u_val, hu_val⟩ :=
    (IsAlgClosed.splits
      (Polynomial.X ^ N - Polynomial.C (algebraMap M Mbar q) : Polynomial Mbar)).exists_eval_eq_zero
      (by rw [Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero hN0)]; exact_mod_cast hN0)
  have hu_pow : u_val ^ N = algebraMap M Mbar q := by simpa [sub_eq_zero] using hu_val
  have hu_ne : u_val ≠ 0 := by
    intro h0
    rw [h0, zero_pow hN0] at hu_pow
    exact q.ne_zero ((algebraMap M Mbar).injective (by simpa using hu_pow.symm))
  let w_val : Mbar := u_val ^ (N / r)
  have hw_pow : w_val ^ r = algebraMap M Mbar q := by
    rw [← pow_mul, Nat.div_mul_cancel hr_dvd_N, hu_pow]
  obtain ⟨σbar_gal, hσbar, hσw⟩ :=
    exists_inertia_ne_self_of_pow_eq_algebraMap q hr_pos hr_not_dvd w_val hw_pow
  let σbar : Mbar ≃ₐ[M] Mbar := σbar_gal
  have hσ_ζbar : σbar ζbar_val = ζbar_val :=
    apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one hσbar hN_cop hζbar_prim.pow_eq_one
  have hratio_pow : (σbar u_val / u_val) ^ N = 1 := by
    rw [div_pow, ← map_pow, hu_pow, AlgEquiv.commutes,
      div_self ((map_ne_zero (algebraMap M Mbar)).mpr q.ne_zero)]
  obtain ⟨m_nat, _, hm_nat⟩ := hζbar_prim.eq_pow_of_pow_eq_one hratio_pow
  let m₀ : ℤ := (m_nat : ℤ)
  have hσ_ubar : σbar u_val = ((ζbar ^ m₀ : Mbarˣ) : Mbar) * u_val := by
    have h2 : ((ζbar ^ m₀ : Mbarˣ) : Mbar) = (ζbar_val : Mbar) ^ m_nat := by
      simp [ζbar, m₀, zpow_natCast]
    rw [h2, hm_nat, div_mul_cancel₀ _ hu_ne]
  have hrm₀ : ¬ (r : ℤ) ∣ m₀ := by
    intro ⟨k_int, hk⟩
    apply hσw
    have hw1 : σbar w_val = (σbar u_val / u_val) ^ (N / r) * w_val := by
      dsimp only [w_val]
      rw [map_pow, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hu_ne)]
    have hw2 : (σbar u_val / u_val) ^ (N / r) = 1 := by
      obtain ⟨k, hk_nat⟩ : r ∣ m_nat := Int.natCast_dvd_natCast.mp ⟨k_int, hk⟩
      have hmul : m_nat * (N / r) = k * N := by
        calc
          m_nat * (N / r) = (r * k) * (N / r) := by rw [hk_nat]
          _ = k * (r * (N / r)) := by ring
          _ = k * N := by rw [Nat.mul_div_cancel' hr_dvd_N]
      rw [← hm_nat, ← pow_mul, hmul, pow_mul', hζbar_prim.pow_eq_one, one_pow]
    rw [hw1, hw2, one_mul]
  let S_gen : IntermediateField M Mbar := IntermediateField.adjoin M {ζbar_val, u_val}
  let L : IntermediateField M Mbar := IntermediateField.normalClosure M S_gen Mbar
  have hLfin : FiniteDimensional M L := inferInstance
  have hLnorm : Normal M L := inferInstance
  let ζL_val : L := ⟨ζbar_val, IntermediateField.le_normalClosure S_gen
    (IntermediateField.subset_adjoin M _ (by simp))⟩
  let uL_val : L := ⟨u_val, IntermediateField.le_normalClosure S_gen
    (IntermediateField.subset_adjoin M _ (by simp))⟩
  have hζL_pow : ζL_val ^ N = 1 := Subtype.ext hζbar_prim.pow_eq_one
  have hζL_prim : IsPrimitiveRoot ζL_val N :=
    (IsPrimitiveRoot.map_iff_of_injective (f := L.val.toRingHom) Subtype.val_injective).mp
      hζbar_prim
  let ζL : rootsOfUnity N L :=
    ⟨IsUnit.unit (hζL_prim.isUnit hN0), (mem_rootsOfUnity N _).mpr (Units.ext (by
      simpa using hζL_pow))⟩
  let uL : Lˣ := Units.mk0 uL_val (fun h ↦ hu_ne (congrArg Subtype.val h))
  have huL_pow : uL ^ N = Units.map (algebraMap M L : M →* L) q := Units.ext (Subtype.ext hu_pow)
  let σL : L ≃ₐ[M] L := σbar.restrictNormal L
  have hσL_ζ : σL ((ζL : Lˣ) : L) = ((ζL : Lˣ) : L) :=
    Subtype.ext ((AlgEquiv.restrictNormal_commutes σbar L ζL_val).trans hσ_ζbar)
  have hσL_u : Units.map (σL : L →* L) uL = (ζL ^ m₀ : Lˣ) * uL := by
    refine Units.ext (Subtype.ext
      ((AlgEquiv.restrictNormal_commutes σbar L uL_val).trans (hσ_ubar.trans ?_)))
    have h1 : L.val ((ζL : Lˣ) : L) = ζbar_val := by simp [ζL, ζL_val]
    have hz : ((ζbar ^ m₀ : Mbarˣ) : Mbar) = ((((ζL : Lˣ) ^ m₀ : Lˣ) : L) : Mbar) := by
      rw [Units.val_zpow_eq_zpow_val]
      change ((ζbar : Mbarˣ) : Mbar) ^ m₀ = L.val (((ζL : Lˣ) ^ m₀ : Lˣ) : L)
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀ L.val, h1]
      simp [ζbar]
    change ((ζbar ^ m₀ : Mbarˣ) : Mbar) * u_val =
      L.val ((((ζL : Lˣ) ^ m₀ : Lˣ) : L) * uL_val)
    rw [map_mul L.val, hz]
    rfl
  exact ⟨L, hLfin, hLnorm, ζL, uL, σL, m₀, huL_pow, hζL_prim, hσL_ζ, hσL_u, hrm₀⟩

private lemma torsionLinearMap_dvd_four_mul_sq_mul_degree
    {M : Type*} [Field M] [CharZero M] (W : WeierstrassCurve M) [W.IsElliptic]
    (x : Isogeny.Hom W.toAffine W.toAffine)
    {N D : ℕ} (hN0 : N ≠ 0) (hx_deg : x.degree = D) (hx1_deg : (x + 1).degree = D + 1)
    (Q_bar P_bar : AddSubgroup.torsionBy (W⁄(AlgebraicClosure M)).toAffine.Point (N : ℤ))
    (hlin_bar : ∀ u v : ZMod N, u • Q_bar + v • P_bar = 0 → u = 0 ∧ v = 0)
    (m₀ a b c e : ℤ)
    (hx_bar_Q : (x.map (algebraMap M (AlgebraicClosure M))).torsionLinearMap N Q_bar =
      (a : ZMod N) • Q_bar + (b : ZMod N) • P_bar)
    (hx_bar_P : (x.map (algebraMap M (AlgebraicClosure M))).torsionLinearMap N P_bar =
      (c : ZMod N) • Q_bar + (e : ZMod N) • P_bar)
    (hmb : (N : ℤ) ∣ m₀ * b) (hmae : (N : ℤ) ∣ m₀ * (e - a)) :
    N ∣ 4 * m₀.natAbs ^ 2 * D := by
  have : NeZero N := ⟨hN0⟩
  let Mbar := AlgebraicClosure M
  have hN_Mbar : (N : Mbar) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have : NeZero (N : Mbar) := ⟨hN_Mbar⟩
  let x_bar : Isogeny.Hom (W⁄Mbar).toAffine (W⁄Mbar).toAffine := x.map (algebraMap M Mbar)
  let Φ : (Fin 2 → ZMod N) →ₗ[ZMod N] AddSubgroup.torsionBy (W⁄Mbar).toAffine.Point (N : ℤ) :=
    { toFun v := v 0 • Q_bar + v 1 • P_bar
      map_add' u v := by simp only [Pi.add_apply, add_smul]; abel
      map_smul' s v := by
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [smul_add, mul_smul, mul_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨h0, h1⟩ := hlin_bar (v 0) (v 1) hv
    ext i
    fin_cases i <;> assumption
  have hcard_bar : Nat.card (AddSubgroup.torsionBy (W⁄Mbar).toAffine.Point (N : ℤ)) = N ^ 2 := by
    have := (W⁄Mbar).natCard_torsionBy (n := (N : ℤ)) (by simpa using hN_Mbar)
    simpa only [Int.natAbs_natCast] using this
  have hcard_dom : Nat.card (Fin 2 → ZMod N) = N ^ 2 := by simp
  have : Finite (Fin 2 → ZMod N) := inferInstance
  have : Finite (AddSubgroup.torsionBy (W⁄Mbar).toAffine.Point (N : ℤ)) :=
    (W⁄Mbar).finite_torsionBy (by exact_mod_cast hN0)
  let eΦ : (Fin 2 → ZMod N) ≃ₗ[ZMod N] AddSubgroup.torsionBy (W⁄Mbar).toAffine.Point (N : ℤ) :=
    LinearEquiv.ofBijective Φ (hΦ_inj.bijective_of_nat_card_le (hcard_dom ▸ hcard_bar.le))
  let b_tor : Module.Basis (Fin 2) (ZMod N)
      (AddSubgroup.torsionBy (W⁄Mbar).toAffine.Point (N : ℤ)) :=
    Module.Basis.ofEquivFun eΦ.symm
  have hb0 : b_tor 0 = Q_bar := by
    dsimp only [b_tor]
    rw [Module.Basis.coe_ofEquivFun]
    change Pi.single (M := fun _ : Fin 2 ↦ ZMod N) 0 1 0 • Q_bar +
      Pi.single (M := fun _ : Fin 2 ↦ ZMod N) 0 1 1 • P_bar = Q_bar
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), one_smul, zero_smul, add_zero]
  have hb1 : b_tor 1 = P_bar := by
    dsimp only [b_tor]
    rw [Module.Basis.coe_ofEquivFun]
    change Pi.single (M := fun _ : Fin 2 ↦ ZMod N) 1 1 0 • Q_bar +
      Pi.single (M := fun _ : Fin 2 ↦ ZMod N) 1 1 1 • P_bar = P_bar
    rw [Pi.single_eq_of_ne (by decide), Pi.single_eq_same, zero_smul, one_smul, zero_add]
  let A := LinearMap.toMatrix b_tor b_tor (x_bar.torsionLinearMap N)
  have hA_col : ∀ {v : Fin 2} (c₀ c₁ : ZMod N),
      (x_bar.torsionLinearMap N) (b_tor v) = c₀ • b_tor 0 + c₁ • b_tor 1 →
      A 0 v = c₀ ∧ A 1 v = c₁ := fun {v} c₀ c₁ hcol ↦ by
    constructor <;>
    · dsimp only [A]
      rw [LinearMap.toMatrix_apply, hcol, map_add, map_smul, map_smul,
        b_tor.repr_self, b_tor.repr_self]
      simp
  obtain ⟨hA00, hA10⟩ := hA_col (v := 0) (a : ZMod N) (b : ZMod N)
    (by rw [hb0, hb1]; exact hx_bar_Q)
  obtain ⟨hA01, hA11⟩ := hA_col (v := 1) (c : ZMod N) (e : ZMod N)
    (by rw [hb0, hb1]; exact hx_bar_P)
  have hdetA : A.det = (D : ZMod N) := by
    rw [LinearMap.det_toMatrix b_tor]
    have hd := Isogeny.Hom.det_torsionLinearMap hN_Mbar x_bar
    have hx_bar_deg : x_bar.degree = D :=
      (Isogeny.Hom.degree_map x (algebraMap M Mbar)).trans hx_deg
    rwa [hx_bar_deg] at hd
  have hdetIA : (1 + A).det = ((D + 1 : ℕ) : ZMod N) := by
    have hid : (1 : Isogeny.Hom (W⁄Mbar).toAffine (W⁄Mbar).toAffine).torsionLinearMap N =
        LinearMap.id := by
      rw [Isogeny.Hom.one_def]
      exact Isogeny.Hom.torsionLinearMap_id N
    have hmap_add : 1 + A = LinearMap.toMatrix b_tor b_tor ((x_bar + 1).torsionLinearMap N) := by
      rw [Isogeny.Hom.torsionLinearMap_add, hid, map_add, LinearMap.toMatrix_id, add_comm]
    rw [hmap_add, LinearMap.det_toMatrix b_tor]
    have hd := Isogeny.Hom.det_torsionLinearMap hN_Mbar (x_bar + 1)
    have h1_deg : (x_bar + 1).degree = D + 1 := by
      let x1_map : Isogeny.Hom (W.toAffine.map (algebraMap M Mbar))
          (W.toAffine.map (algebraMap M Mbar)) :=
        x.map (algebraMap M Mbar) + Isogeny.Hom.id (W.toAffine.map (algebraMap M Mbar))
      have heq : x1_map = (x + 1).map (algebraMap M Mbar) := by
        dsimp only [x1_map]
        rw [← Isogeny.Hom.id_map W.toAffine (algebraMap M Mbar), ← Isogeny.Hom.one_def,
          ← Isogeny.Hom.map_add, Isogeny.Hom.one_def]
      have hdeg_x1 : (x_bar + 1).degree = x1_map.degree := rfl
      rw [hdeg_x1, heq]
      exact (Isogeny.Hom.degree_map (x + 1) (algebraMap M Mbar)).trans hx1_deg
    rwa [h1_deg] at hd
  have hdet_eq : A.det = (a : ZMod N) * (e : ZMod N) - (c : ZMod N) * (b : ZMod N) := by
    rw [Matrix.det_fin_two, hA00, hA11, hA01, hA10]
  have hdetI_eq : (1 + A).det =
      ((a : ZMod N) + 1) * ((e : ZMod N) + 1) - (c : ZMod N) * (b : ZMod N) := by
    rw [Matrix.det_fin_two, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
      Matrix.one_apply_eq, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      hA00, hA11, hA01, hA10, zero_add, zero_add]
    ring
  have hae : (a : ZMod N) + (e : ZMod N) = 0 := by
    have hsub : (1 + A).det - A.det - 1 = ((D + 1 : ℕ) : ZMod N) - (D : ZMod N) - 1 := by
      rw [hdetIA, hdetA]
    rw [hdetI_eq, hdet_eq] at hsub
    push_cast at hsub
    linear_combination hsub
  have hmb_zmod : (m₀ : ZMod N) * (b : ZMod N) = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (m₀ * b) N).mpr hmb
  have hmae_zmod : (m₀ : ZMod N) * ((e : ZMod N) - (a : ZMod N)) = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (m₀ * (e - a)) N).mpr hmae
  have h2ma : (2 : ZMod N) * (m₀ : ZMod N) * (a : ZMod N) = 0 := by
    have he : (e : ZMod N) = -(a : ZMod N) := eq_neg_of_add_eq_zero_right hae
    rw [he] at hmae_zmod
    linear_combination -hmae_zmod
  have hdivN_zmod : (4 * m₀ ^ 2 * (D : ℤ) : ZMod N) = 0 := by
    have he : (e : ZMod N) = -(a : ZMod N) := eq_neg_of_add_eq_zero_right hae
    have hD_eq : (D : ZMod N) = -(a : ZMod N) ^ 2 - (c : ZMod N) * (b : ZMod N) := by
      rw [← hdetA, hdet_eq, he]
      ring
    calc
      (4 * m₀ ^ 2 * (D : ℤ) : ZMod N)
          = 4 * (m₀ : ZMod N) ^ 2 * (-(a : ZMod N) ^ 2 - (c : ZMod N) * (b : ZMod N)) := by
            push_cast [← hD_eq]; rw [hD_eq]
      _ = -((2 * (m₀ : ZMod N) * (a : ZMod N)) ^ 2) -
            (4 * (m₀ : ZMod N) * (c : ZMod N)) * ((m₀ : ZMod N) * (b : ZMod N)) := by ring
      _ = 0 := by rw [h2ma, hmb_zmod]; ring
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * m₀ ^ 2 * D) N).mp (by simpa using hdivN_zmod)
  have hnat : (N : ℤ) ∣ (4 * m₀.natAbs ^ 2 * D : ℕ) := by simpa [sq_abs] using hz
  exact Int.natCast_dvd_natCast.mp hnat

private lemma tate_inertia_matrix_dvd
    {M L : Type*} [Field M] [Field L] [Algebra M L] [DecidableEq L]
    (E : WeierstrassCurve M) [E.IsElliptic] {N : ℕ}
    (x : Isogeny.Hom E.toAffine E.toAffine)
    (σL : L ≃ₐ[M] L) (m₀ a b c e : ℤ)
    (Q_L P_L : AddSubgroup.torsionBy (E⁄L).toAffine.Point (N : ℤ))
    (hlin_L : ∀ u v : ℤ, u • Q_L.1 + v • P_L.1 = 0 → (N : ℤ) ∣ u ∧ (N : ℤ) ∣ v)
    (hσ_Q : WeierstrassCurve.Affine.Point.map σL.toAlgHom Q_L.1 = Q_L.1)
    (hσ_P : WeierstrassCurve.Affine.Point.map σL.toAlgHom P_L.1 - P_L.1 = m₀ • Q_L.1)
    (hxQ_val : (x.map (algebraMap M L)).pointMap Q_L.1 = a • Q_L.1 + b • P_L.1)
    (hxP_val : (x.map (algebraMap M L)).pointMap P_L.1 = c • Q_L.1 + e • P_L.1) :
    (N : ℤ) ∣ m₀ * b ∧ (N : ℤ) ∣ m₀ * (e - a) := by
  let x_L : Isogeny.Hom (E⁄L).toAffine (E⁄L).toAffine := x.map (algebraMap M L)
  have hxQ_val' : x_L.pointMap Q_L.1 = a • Q_L.1 + b • P_L.1 := hxQ_val
  have hxP_val' : x_L.pointMap P_L.1 = c • Q_L.1 + e • P_L.1 := hxP_val
  let σP : (E⁄L).toAffine.Point := WeierstrassCurve.Affine.Point.map σL.toAlgHom P_L.1
  have hσ_P' : σP - P_L.1 = m₀ • Q_L.1 := hσ_P
  have hxσ : ∀ R : (E⁄L).toAffine.Point,
      x_L.pointMap (WeierstrassCurve.Affine.Point.map σL.toAlgHom R) =
        WeierstrassCurve.Affine.Point.map σL.toAlgHom (x_L.pointMap R) := fun R ↦
    Isogeny.Hom.pointMap_map_algebraMap_map (W₁ := E.toAffine) (W₂ := E.toAffine) x σL.toAlgHom
      (P := R)
  have hmb : (N : ℤ) ∣ m₀ * b := by
    have h1 : WeierstrassCurve.Affine.Point.map σL.toAlgHom (x_L.pointMap Q_L.1) -
        x_L.pointMap Q_L.1 = 0 := by rw [← hxσ, hσ_Q, sub_self]
    rw [hxQ_val', map_add, map_zsmul, map_zsmul, hσ_Q] at h1
    change a • Q_L.1 + b • σP - (a • Q_L.1 + b • P_L.1) = 0 at h1
    have h2 : a • Q_L.1 + b • σP - (a • Q_L.1 + b • P_L.1) = (m₀ * b) • Q_L.1 := by
      calc
        a • Q_L.1 + b • σP - (a • Q_L.1 + b • P_L.1) = b • (σP - P_L.1) := by
          rw [smul_sub]; abel
        _ = b • (m₀ • Q_L.1) := by rw [hσ_P']
        _ = (m₀ * b) • Q_L.1 := by rw [smul_smul, mul_comm]
    rw [h2] at h1
    exact (hlin_L (m₀ * b) 0 (by simpa using h1)).1
  have hmae : (N : ℤ) ∣ m₀ * (e - a) := by
    have h1_rhs : x_L.pointMap (σP - P_L.1) = m₀ • (a • Q_L.1 + b • P_L.1) := by
      have hzsmul : x_L.pointMap (m₀ • Q_L.1) = m₀ • x_L.pointMap Q_L.1 :=
        (x_L.pointMapHom_apply (m₀ • Q_L.1)).symm.trans
          ((x_L.pointMapHom.map_zsmul m₀ Q_L.1).trans
            (congrArg (m₀ • ·) (x_L.pointMapHom_apply Q_L.1)))
      rw [hσ_P', hzsmul, hxQ_val']
    have h1_lhs : WeierstrassCurve.Affine.Point.map σL.toAlgHom (x_L.pointMap P_L.1) -
        x_L.pointMap P_L.1 = x_L.pointMap (σP - P_L.1) := by
      have hmap_xP : WeierstrassCurve.Affine.Point.map σL.toAlgHom (x_L.pointMap P_L.1) =
          x_L.pointMap σP := (hxσ P_L.1).symm
      rw [hmap_xP, ← x_L.pointMapHom_apply σP, ← x_L.pointMapHom_apply P_L.1,
        ← x_L.pointMapHom.map_sub σP P_L.1, x_L.pointMapHom_apply]
    have h1 := h1_lhs.trans h1_rhs
    conv_lhs at h1 => rw [hxP_val', map_add, map_zsmul, map_zsmul, hσ_Q]
    change c • Q_L.1 + e • σP - (c • Q_L.1 + e • P_L.1) = _ at h1
    have h2 : c • Q_L.1 + e • σP - (c • Q_L.1 + e • P_L.1) = (m₀ * e) • Q_L.1 := by
      calc
        c • Q_L.1 + e • σP - (c • Q_L.1 + e • P_L.1) = e • (σP - P_L.1) := by
          rw [smul_sub]; abel
        _ = e • (m₀ • Q_L.1) := by rw [hσ_P']
        _ = (m₀ * e) • Q_L.1 := by rw [smul_smul, mul_comm]
    rw [h2, smul_add, smul_smul, smul_smul] at h1
    have hba0 : (m₀ * b) • P_L.1 = 0 := by
      rcases hmb with ⟨k, hk⟩
      rw [hk, mul_comm, mul_zsmul, (Submodule.mem_torsionBy_iff _ _).mp P_L.2, smul_zero]
    rw [hba0, add_zero] at h1
    have hdiff : (m₀ * (e - a)) • Q_L.1 + (0 : ℤ) • P_L.1 = 0 := by
      rw [zero_smul, add_zero, mul_sub, sub_smul, h1, sub_self]
    exact (hlin_L (m₀ * (e - a)) 0 hdiff).1
  exact ⟨hmb, hmae⟩

private lemma torsionLinearMap_push_action
    {M L : Type*} [Field M] [Field L] [Algebra M L] [DecidableEq L]
    (E : WeierstrassCurve M) [E.IsElliptic] {N : ℕ}
    (x : Isogeny.Hom E.toAffine E.toAffine)
    (ι : L →ₐ[M] AlgebraicClosure M)
    (Q_L P_L R_L : AddSubgroup.torsionBy (E⁄L).toAffine.Point (N : ℤ))
    (u v : ℤ) (hxR_val : (x.map (algebraMap M L)).pointMap R_L.1 = u • Q_L.1 + v • P_L.1) :
    let x_bar : Isogeny.Hom (E⁄(AlgebraicClosure M)).toAffine
        (E⁄(AlgebraicClosure M)).toAffine := x.map (algebraMap M (AlgebraicClosure M))
    let push : AddSubgroup.torsionBy (E⁄L).toAffine.Point (N : ℤ) →
        AddSubgroup.torsionBy (E⁄(AlgebraicClosure M)).toAffine.Point (N : ℤ) :=
      fun T ↦ ⟨WeierstrassCurve.Affine.Point.map ι T.1, (Submodule.mem_torsionBy_iff _ _).mpr (by
        have h := map_zsmul (WeierstrassCurve.Affine.Point.map ι) (N : ℤ) T.1
        rw [(Submodule.mem_torsionBy_iff _ _).mp T.2, map_zero] at h
        exact h.symm)⟩
    x_bar.torsionLinearMap N (push R_L) = (u : ZMod N) • push Q_L + (v : ZMod N) • push P_L := by
  intro x_bar push
  apply Subtype.ext
  have hmap : x_bar.pointMap (WeierstrassCurve.Affine.Point.map ι R_L.1) =
      WeierstrassCurve.Affine.Point.map ι ((x.map (algebraMap M L)).pointMap R_L.1) :=
    Isogeny.Hom.pointMap_map_algebraMap_map (W₁ := E.toAffine) (W₂ := E.toAffine) x ι (P := R_L.1)
  have hlin : (WeierstrassCurve.Affine.Point.map ι) (u • Q_L.1 + v • P_L.1) =
      u • (push Q_L).1 + v • (push P_L).1 := by
    simp only [map_add, map_zsmul]
    rfl
  have hcoe : (↑((u : ZMod N) • push Q_L + (v : ZMod N) • push P_L) :
      (E⁄(AlgebraicClosure M)).toAffine.Point) = u • (push Q_L).1 + v • (push P_L).1 := by
    rw [AddSubgroup.coe_add, Int.cast_smul_eq_zsmul (ZMod N),
      Int.cast_smul_eq_zsmul (ZMod N), AddSubgroupClass.coe_zsmul, AddSubgroupClass.coe_zsmul]
  rw [Isogeny.Hom.torsionLinearMap_apply, show (push R_L :
    (E⁄(AlgebraicClosure M)).toAffine.Point) = WeierstrassCurve.Affine.Point.map ι R_L.1 from rfl,
    hmap, hxR_val, hlin, hcoe]

/-- Every `N`-torsion point of `tateCurveAt q hq` over `L` lies in the `ℤ`-span of `Q_L` and `P_L`. -/
private theorem tateCurveAt_torsion_span
    {M L : Type*} [NormedField M] [CompleteSpace M] [IsUltrametricDist M]
    [NormedField L] [NormedAlgebra M L] [CompleteSpace L] [IsUltrametricDist L] [DecidableEq L]
    (q : Mˣ) (hq : ‖(q : M)‖ < 1) {N : ℕ} [NeZero N]
    (ζL : rootsOfUnity N L) (hζL_prim : IsPrimitiveRoot ((ζL : Lˣ) : L) N)
    (uL : Lˣ) (huL_pow : uL ^ N = Units.map (algebraMap M L : M →* L) q)
    (R : AddSubgroup.torsionBy (((tateCurveAt q hq)⁄L).toAffine.Point) (N : ℤ)) :
    ∃ a b : ℤ,
      R.1 = a • (tateRootsOfUnityHom L q hq N (.ofMul ζL) :
          ((tateCurveAt q hq)⁄L).toAffine.Point) +
        b • (tateDivisionPoint q hq N uL huL_pow :
          ((tateCurveAt q hq)⁄L).toAffine.Point) := by
  let E := tateCurveAt q hq
  let Q_L : Submodule.torsionBy ℤ ((E⁄L).toAffine.Point) (N : ℤ) :=
    tateRootsOfUnityHom L q hq N (.ofMul ζL)
  let P_L : AddSubgroup.torsionBy ((E⁄L).toAffine.Point) (N : ℤ) :=
    tateDivisionPoint q hq N uL huL_pow
  let P_L' : Submodule.torsionBy ℤ ((E⁄L).toAffine.Point) (N : ℤ) := ⟨P_L.1, P_L.2⟩
  have hroots_span : ∀ η : rootsOfUnity N L, ∃ m : ℤ, η = ζL ^ m := fun η ↦ by
    have hηN : ((η : Lˣ) : L) ^ N = 1 := by
      have hmem := (mem_rootsOfUnity N _).1 η.2
      simpa using congrArg (fun u : Lˣ ↦ (u : L)) hmem
    obtain ⟨m, _, hm⟩ := hζL_prim.eq_pow_of_pow_eq_one hηN
    refine ⟨m, Subtype.ext (Units.ext ?_)⟩
    simpa using hm.symm
  let R' : Submodule.torsionBy ℤ ((E⁄L).toAffine.Point) (N : ℤ) := ⟨R.1, R.2⟩
  obtain ⟨b, hb⟩ := Quotient.exists_rep (tateTorsionExponent L q hq N R')
  have hsub : tateTorsionExponent L q hq N (R' - b • P_L') = 0 := by
    rw [map_sub, map_zsmul, show tateTorsionExponent L q hq N P_L' =
      (1 : QuotSMulTop (N : ℤ) ℤ) from tateTorsionExponent_tateDivisionPoint q hq N uL huL_pow,
      ← hb]
    change (Submodule.Quotient.mk b : QuotSMulTop (N : ℤ) ℤ) -
      b • (Submodule.Quotient.mk 1 : QuotSMulTop (N : ℤ) ℤ) = 0
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, sub_self]
  obtain ⟨η_add, hη_add⟩ := (exact_tateRootsOfUnityHom_tateTorsionExponent L q hq N _).mp hsub
  obtain ⟨η, rfl⟩ := Additive.ofMul.surjective η_add
  obtain ⟨a, ha⟩ := hroots_span η
  refine ⟨a, b, ?_⟩
  have heq := congrArg Subtype.val hη_add
  simp only [AddSubgroupClass.coe_sub, Submodule.coe_smul_of_tower] at heq
  have hη_Q : (tateRootsOfUnityHom L q hq N (.ofMul η) : (E⁄L).toAffine.Point) =
      a • (Q_L : (E⁄L).toAffine.Point) := by
    rw [ha]
    have hof : (Additive.ofMul (ζL ^ a) : Additive (rootsOfUnity N L)) =
        a • Additive.ofMul ζL := rfl
    rw [hof, map_zsmul]
    rfl
  rw [hη_Q] at heq
  exact eq_add_of_sub_eq heq.symm

/-- The canonical root-of-unity point and division point of `tateCurveAt q hq` are `ℤ/Nℤ`-linearly independent over `L`. -/
private theorem tateCurveAt_torsion_linearIndependent
    {M L : Type*} [NormedField M] [CompleteSpace M] [IsUltrametricDist M]
    [NormedField L] [NormedAlgebra M L] [CompleteSpace L] [IsUltrametricDist L] [DecidableEq L]
    (q : Mˣ) (hq : ‖(q : M)‖ < 1) {N : ℕ} (hN0 : N ≠ 0)
    (ζL : rootsOfUnity N L) (hζL_prim : IsPrimitiveRoot ((ζL : Lˣ) : L) N)
    (uL : Lˣ) (huL_pow : uL ^ N = Units.map (algebraMap M L : M →* L) q)
    (a b : ℤ)
    (hab : a • (tateRootsOfUnityHom L q hq N (.ofMul ζL) :
        ((tateCurveAt q hq)⁄L).toAffine.Point) +
      b • (tateDivisionPoint q hq N uL huL_pow :
        ((tateCurveAt q hq)⁄L).toAffine.Point) = 0) :
    (N : ℤ) ∣ a ∧ (N : ℤ) ∣ b := by
  let E := tateCurveAt q hq
  let Q_L : Submodule.torsionBy ℤ ((E⁄L).toAffine.Point) (N : ℤ) :=
    tateRootsOfUnityHom L q hq N (.ofMul ζL)
  let P_L : AddSubgroup.torsionBy ((E⁄L).toAffine.Point) (N : ℤ) :=
    tateDivisionPoint q hq N uL huL_pow
  let P_L' : Submodule.torsionBy ℤ ((E⁄L).toAffine.Point) (N : ℤ) := ⟨P_L.1, P_L.2⟩
  let Q_sub : AddSubgroup.torsionBy ((E⁄L).toAffine.Point) (N : ℤ) := ⟨Q_L.1, Q_L.2⟩
  have hab'' : a • Q_sub.1 + b • P_L.1 = 0 := hab
  have hab' : a • Q_L + b • P_L' = 0 := Subtype.ext (by simpa [P_L', Q_sub] using hab'')
  have hexp := congrArg (tateTorsionExponent L q hq N) hab'
  have hQexp : tateTorsionExponent L q hq N Q_L = 0 :=
    (exact_tateRootsOfUnityHom_tateTorsionExponent L q hq N Q_L).mpr ⟨.ofMul ζL, rfl⟩
  have hPexp : tateTorsionExponent L q hq N P_L' = 1 :=
    tateTorsionExponent_tateDivisionPoint q hq N uL huL_pow
  rw [map_add, map_zsmul, map_zsmul, hQexp, hPexp, smul_zero, zero_add, map_zero,
    zsmul_one] at hexp
  have hbN : (N : ℤ) ∣ b := by
    change (Submodule.Quotient.mk b : QuotSMulTop (N : ℤ) ℤ) = 0 at hexp
    rw [Submodule.Quotient.mk_eq_zero, ← SetLike.mem_coe, Submodule.coe_pointwise_smul,
      Set.mem_smul_set] at hexp
    rcases hexp with ⟨k, -, hk⟩
    exact ⟨k, by simpa [smul_eq_mul] using hk.symm⟩
  have hba0 : b • (P_L : (E⁄L).toAffine.Point) = 0 := by
    rcases hbN with ⟨k, rfl⟩
    rw [mul_comm, mul_zsmul, (Submodule.mem_torsionBy_iff _ _).mp P_L.2, smul_zero]
  rw [hba0, add_zero] at hab''
  have haQ : a • Q_L = 0 := Subtype.ext hab''
  have ha_root : a • (Additive.ofMul ζL) = 0 :=
    (tateRootsOfUnityHom_injective L q hq N hN0) (by rw [map_zsmul, haQ, map_zero])
  have ha_pow : ((ζL : Lˣ) : L) ^ a = 1 := by
    have : (ζL ^ a : rootsOfUnity N L) = 1 := by simpa [← ofMul_zpow] using ha_root
    simpa using congrArg (fun r : rootsOfUnity N L ↦ ((r : Lˣ) : L)) this
  exact ⟨(hζL_prim.zpow_eq_one_iff_dvd a).mp ha_pow, hbN⟩

/-- Pushing a `ℤ/Nℤ`-linearly independent pair of `N`-torsion points along a field embedding preserves `ZMod N`-linear independence. -/
private theorem torsionBy_zmod_linearIndependent_of_map
    {M L K : Type*} [Field M] [Field L] [Field K] [Algebra M L] [Algebra M K]
    [DecidableEq L] [DecidableEq K]
    (E : WeierstrassCurve M) {N : ℕ} [NeZero N]
    (ι : L →ₐ[M] K)
    (Q_L P_L : AddSubgroup.torsionBy (E⁄L).toAffine.Point (N : ℤ))
    (Q_bar P_bar : AddSubgroup.torsionBy (E⁄K).toAffine.Point (N : ℤ))
    (hQ : Q_bar.1 = WeierstrassCurve.Affine.Point.map ι Q_L.1)
    (hP : P_bar.1 = WeierstrassCurve.Affine.Point.map ι P_L.1)
    (hlin_L : ∀ a b : ℤ, a • Q_L.1 + b • P_L.1 = 0 → (N : ℤ) ∣ a ∧ (N : ℤ) ∣ b) :
    ∀ u v : ZMod N, u • Q_bar + v • P_bar = 0 → u = 0 ∧ v = 0 := by
  intro u v huv
  have huv_pt : (u.val : ℤ) • (Q_bar : (E⁄K).toAffine.Point) +
      (v.val : ℤ) • (P_bar : (E⁄K).toAffine.Point) = 0 := by
    have h1 : (u.val : ℤ) • Q_bar + (v.val : ℤ) • P_bar = 0 := by
      rw [← Int.cast_smul_eq_zsmul (ZMod N), ← Int.cast_smul_eq_zsmul (ZMod N),
        Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact huv
    have h2 := congrArg Subtype.val h1
    rw [AddSubgroup.coe_add, AddSubgroupClass.coe_zsmul, AddSubgroupClass.coe_zsmul] at h2
    exact h2
  have huv_L : (u.val : ℤ) • Q_L.1 + (v.val : ℤ) • P_L.1 = 0 := by
    apply WeierstrassCurve.Affine.Point.map_injective ι
    rw [map_add, map_zsmul, map_zsmul, map_zero, ← hQ, ← hP]
    exact huv_pt
  obtain ⟨huN, hvN⟩ := hlin_L u.val v.val huv_L
  exact ⟨by
    rw [← ZMod.natCast_zmod_val u, ZMod.natCast_eq_zero_iff]
    exact Int.natCast_dvd_natCast.mp huN, by
    rw [← ZMod.natCast_zmod_val v, ZMod.natCast_eq_zero_iff]
    exact Int.natCast_dvd_natCast.mp hvN⟩

/-- Trace-determinant divisibility on `E[N]` for a traceless endomorphism `x` under inertia. -/
private lemma tateCurveAt_dvd_four_mul_sq_mul_degree
    {M : Type*} [NormedField M] [CharZero M] [ValuativeRel M]
    [IsNonarchimedeanLocalField M] [CompleteSpace M] [IsUltrametricDist M]
    (q : Mˣ) (hq : ‖(q : M)‖ < 1) {N D : ℕ} (hN0 : N ≠ 0)
    (L : IntermediateField M (AlgebraicClosure M)) [FiniteDimensional M L] [Normal M L]
    (ζL : rootsOfUnity N L) (hζL_prim : IsPrimitiveRoot ((ζL : Lˣ) : L) N)
    (uL : Lˣ) (huL_pow : uL ^ N = Units.map (algebraMap M L : M →* L) q)
    (σL : L ≃ₐ[M] L) (m₀ : ℤ)
    (hσL_ζ : σL ((ζL : Lˣ) : L) = ((ζL : Lˣ) : L))
    (hσL_u : Units.map (σL : L →* L) uL = (ζL ^ m₀ : Lˣ) * uL)
    (x : Isogeny.Hom (tateCurveAt q hq).toAffine (tateCurveAt q hq).toAffine)
    (hx_deg : x.degree = D) (hx1_deg : (x + 1).degree = D + 1) :
    N ∣ 4 * m₀.natAbs ^ 2 * D := by
  have : NeZero N := ⟨hN0⟩
  let E := tateCurveAt q hq
  let Mbar := AlgebraicClosure M
  have hN_Mbar : (N : Mbar) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have : NeZero (N : Mbar) := ⟨hN_Mbar⟩
  let : NontriviallyNormedField M :=
    NontriviallyNormedField.ofNormNeOne ⟨(q : M), q.ne_zero, hq.ne⟩
  let : NormedField L := spectralNorm.normedField M L
  let : NormedAlgebra M L := spectralNorm.normedAlgebra M L
  have : IsUltrametricDist L :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun a b ↦
      isNonarchimedean_spectralNorm (K := M) (L := L) a b
  have : CompleteSpace L := FiniteDimensional.completeSpace M L
  have hσL_cont : Continuous (σL : L →ₐ[M] L) :=
    σL.toLinearMap.continuous_of_finiteDimensional
  let Q_L : Submodule.torsionBy ℤ ((E⁄L).toAffine.Point) (N : ℤ) :=
    tateRootsOfUnityHom L q hq N (.ofMul ζL)
  let P_L : AddSubgroup.torsionBy ((E⁄L).toAffine.Point) (N : ℤ) :=
    tateDivisionPoint q hq N uL huL_pow
  let Q_sub : AddSubgroup.torsionBy ((E⁄L).toAffine.Point) (N : ℤ) := ⟨Q_L.1, Q_L.2⟩
  have hspan_L : ∀ R : AddSubgroup.torsionBy ((E⁄L).toAffine.Point) (N : ℤ),
      ∃ a b : ℤ, R.1 = a • Q_L.1 + b • P_L.1 :=
    tateCurveAt_torsion_span q hq ζL hζL_prim uL huL_pow
  have hlin_L : ∀ a b : ℤ, a • Q_sub.1 + b • P_L.1 = 0 → (N : ℤ) ∣ a ∧ (N : ℤ) ∣ b :=
    tateCurveAt_torsion_linearIndependent q hq hN0 ζL hζL_prim uL huL_pow
  let x_L : Isogeny.Hom (E⁄L).toAffine (E⁄L).toAffine := x.map (algebraMap M L)
  obtain ⟨a, b, haQ⟩ := hspan_L (x_L.torsionLinearMap N Q_sub)
  obtain ⟨c, e, hcP⟩ := hspan_L (x_L.torsionLinearMap N P_L)
  have hxQ_val : x_L.pointMap Q_sub.1 = a • Q_sub.1 + b • P_L.1 := by
    rw [← Isogeny.Hom.torsionLinearMap_apply x_L N Q_sub]
    exact haQ
  have hxP_val : x_L.pointMap P_L.1 = c • Q_sub.1 + e • P_L.1 := by
    rw [← Isogeny.Hom.torsionLinearMap_apply x_L N P_L]
    exact hcP
  have hσ_Q : WeierstrassCurve.Affine.Point.map σL.toAlgHom Q_sub.1 = Q_sub.1 := by
    have h := torsionByMap_tateRootsOfUnityHom q hq N σL.toAlgHom hσL_cont ζL
    have hres : restrictRootsOfUnity σL.toAlgHom N ζL = ζL := by ext1; exact Units.ext hσL_ζ
    rw [hres] at h
    exact (coe_torsionByMap_apply (N : ℤ) _ Q_L).symm.trans (congrArg Subtype.val h)
  have hσ_P : WeierstrassCurve.Affine.Point.map σL.toAlgHom P_L.1 - P_L.1 = m₀ • Q_sub.1 := by
    let ζ_pow : rootsOfUnity N L := ⟨(ζL ^ m₀ : Lˣ), (mem_rootsOfUnity N _).mpr (by
      have hzN : (ζL : Lˣ) ^ (N : ℤ) = 1 := by exact_mod_cast (mem_rootsOfUnity N _).mp ζL.2
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, hzN, one_zpow])⟩
    have h := pointMap_tateDivisionPoint_sub q hq N σL.toAlgHom hσL_cont uL huL_pow
      ζ_pow (Units.ext (by simpa [ζ_pow] using Units.ext_iff.mp hσL_u))
    rw [h]
    have h1 : ζ_pow = ζL ^ m₀ := Subtype.ext rfl
    have h2 : (Additive.ofMul (ζL ^ m₀) : Additive (rootsOfUnity N L)) =
        m₀ • Additive.ofMul ζL := rfl
    rw [h1, h2, map_zsmul]
    rfl
  obtain ⟨hmb, hmae⟩ := tate_inertia_matrix_dvd E x σL m₀ a b c e Q_sub P_L hlin_L hσ_Q hσ_P
    hxQ_val hxP_val
  let ι : L →ₐ[M] Mbar := L.val
  let push : AddSubgroup.torsionBy (E⁄L).toAffine.Point (N : ℤ) →
      AddSubgroup.torsionBy (E⁄Mbar).toAffine.Point (N : ℤ) :=
    fun T ↦ ⟨WeierstrassCurve.Affine.Point.map ι T.1, (Submodule.mem_torsionBy_iff _ _).mpr (by
      have h := map_zsmul (WeierstrassCurve.Affine.Point.map ι) (N : ℤ) T.1
      rw [(Submodule.mem_torsionBy_iff _ _).mp T.2, map_zero] at h
      exact h.symm)⟩
  let Q_bar := push Q_sub
  let P_bar := push P_L
  have hlin_bar : ∀ u v : ZMod N, u • Q_bar + v • P_bar = 0 → u = 0 ∧ v = 0 :=
    torsionBy_zmod_linearIndependent_of_map E ι Q_sub P_L Q_bar P_bar rfl rfl hlin_L
  exact torsionLinearMap_dvd_four_mul_sq_mul_degree E x hN0 hx_deg hx1_deg Q_bar P_bar hlin_bar
    m₀ a b c e (torsionLinearMap_push_action E x ι Q_sub P_L Q_sub a b hxQ_val)
    (torsionLinearMap_push_action E x ι Q_sub P_L P_L c e hxP_val) hmb hmae

private lemma exists_traceless_endomorphism_of_notMem_range_intCast
    {M : Type*} [Field M] (E : WeierstrassCurve M) [E.IsElliptic]
    (f : Isogeny.Hom E.toAffine E.toAffine)
    (hf : f ∉ Set.range ((↑) : ℤ → Isogeny.Hom E.toAffine E.toAffine)) :
    ∃ x : Isogeny.Hom E.toAffine E.toAffine,
      0 < x.degree ∧ (x + 1).degree = x.degree + 1 := by
  let t : ℤ := QuadraticMap.polar
    (fun h : Isogeny.Hom E.toAffine E.toAffine ↦ (h.degree : ℤ)) f 1
  let x : Isogeny.Hom E.toAffine E.toAffine := 2 • f - t • 1
  have hx0 : x ≠ 0 := by
    intro h0
    apply hf
    have h2f : (2 : ℤ) • f ∈ Set.range (Int.castRingHom (Isogeny.Hom E.toAffine E.toAffine)) := by
      refine ⟨t, ?_⟩
      have hx0' : (2 : ℤ) • f - t • (1 : Isogeny.Hom E.toAffine E.toAffine) = 0 := by
        simpa [x] using h0
      have := sub_eq_zero.mp hx0'
      simpa [zsmul_one] using this.symm
    exact Isogeny.Hom.mem_range_of_zsmul_mem_range (R := ℤ)
      Int.cast_injective (by norm_num : (2 : ℤ) ≠ 0) h2f
  have hDpos : 0 < x.degree := by
    rcases Isogeny.Hom.eq_zero_or_exists_ofIsogeny x with hx_eq0 | ⟨φx, hφx⟩
    · exact absurd hx_eq0 hx0
    · rw [hφx, Isogeny.Hom.degree_ofIsogeny]
      exact φx.degree_pos
  have hxdual : x.dual = -x := Isogeny.Hom.dual_two_nsmul_sub_polar_smul_one f
  have hxsq : x * x = -((x.degree : ℤ) • 1) :=
    Isogeny.Hom.mul_self_eq_neg_degree_of_dual_eq_neg hxdual
  have hx1_deg : (x + 1).degree = x.degree + 1 := by
    have h1 : (x + 1).dual * (x + 1) = ((x.degree + 1 : ℕ) : ℤ) • 1 := by
      calc
        (x + 1).dual * (x + 1)
            = (x.dual + (1 : Isogeny.Hom E.toAffine E.toAffine).dual) * (x + 1) := by
              rw [Isogeny.Hom.dual_add]
        _ = (-x + 1) * (x + 1) := by
          rw [hxdual, Isogeny.Hom.one_def, Isogeny.Hom.dual_id]
        _ = 1 - x * x := by noncomm_ring
        _ = 1 + (x.degree : ℤ) • 1 := by rw [hxsq, sub_neg_eq_add]
        _ = ((x.degree + 1 : ℕ) : ℤ) • 1 := by
          rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]
    have h2 : (x + 1).dual * (x + 1) = ((x + 1).degree : ℤ) • 1 := by
      rw [Isogeny.Hom.mul_def, Isogeny.Hom.dual_comp_self, ← Isogeny.Hom.one_def, natCast_zsmul]
    have h3 : ((x + 1).degree : ℤ) • Isogeny.Hom.id E.toAffine =
        ((x.degree + 1 : ℕ) : ℤ) • Isogeny.Hom.id E.toAffine := by
      simpa [Isogeny.Hom.one_def] using h2.symm.trans h1
    exact Int.ofNat.inj (Isogeny.Hom.zsmul_id_injective h3)
  exact ⟨x, hDpos, hx1_deg⟩

/-- Every endomorphism of a Tate curve over a characteristic-zero nonarchimedean local field is an
integer multiple of the identity. -/
private lemma mem_range_intCast_of_tateCurveAt
    {M : Type*} [NormedField M] [CharZero M] [ValuativeRel M]
    [IsNonarchimedeanLocalField M] [CompleteSpace M] [IsUltrametricDist M]
    (q : Mˣ) (hq : ‖(q : M)‖ < 1) (hk₀ : (normalizedValuation M q).toAdd ≠ 0)
    (f : Isogeny.Hom (tateCurveAt q hq).toAffine (tateCurveAt q hq).toAffine) :
    f ∈ Set.range
      ((↑) : ℤ → Isogeny.Hom (tateCurveAt q hq).toAffine (tateCurveAt q hq).toAffine) := by
  by_contra hf
  obtain ⟨x, hDpos, hx1_deg⟩ := exists_traceless_endomorphism_of_notMem_range_intCast _ f hf
  let D : ℕ := x.degree
  let k₀ : ℤ := (normalizedValuation M q).toAdd
  have hres_prime : (ringChar 𝓀[M]).Prime := by
    rcases CharP.char_is_prime_or_zero 𝓀[M] (ringChar 𝓀[M]) with hp | hz
    · exact hp
    · exact absurd hz (CharP.char_ne_zero_of_finite 𝓀[M] (ringChar 𝓀[M]))
  let ℓ : ℕ := if ringChar 𝓀[M] = 2 then 3 else 2
  have hℓ_prime : ℓ.Prime := by dsimp only [ℓ]; split_ifs <;> decide
  have hℓ_cop : ℓ.Coprime (ringChar 𝓀[M]) := by
    refine hℓ_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have heq : ℓ = ringChar 𝓀[M] := (Nat.prime_dvd_prime_iff_eq hℓ_prime hres_prime).mp hdvd
    dsimp only [ℓ] at heq
    split_ifs at heq with hc <;> omega
  let j_exp : ℕ := k₀.natAbs.factorization ℓ + 1
  let r : ℕ := ℓ ^ j_exp
  have hr_pos : 0 < r := pow_pos hℓ_prime.pos j_exp
  have hr_not_dvd : ¬ (r : ℤ) ∣ k₀ := fun hdvd ↦ by
    have hk_nat_ne : k₀.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk₀
    have hnat : r ∣ k₀.natAbs := Int.ofNat_dvd_left.mp hdvd
    rw [Nat.Prime.pow_dvd_iff_le_factorization hℓ_prime hk_nat_ne] at hnat
    omega
  let n_exp : ℕ := 2 * j_exp + 4 * D + 3
  let N : ℕ := ℓ ^ n_exp
  have hN0 : N ≠ 0 := pow_ne_zero _ hℓ_prime.ne_zero
  obtain ⟨L, _, _, ζL, uL, σL, m₀, huL_pow, hζL_prim, hσL_ζ, hσL_u, hrm₀⟩ :=
    tateCurveAt_kummer_inertia q hr_pos hr_not_dvd hN0 (Nat.pow_dvd_pow ℓ (by omega))
      (hℓ_cop.pow_left n_exp)
  have hdivN : N ∣ 4 * m₀.natAbs ^ 2 * D :=
    tateCurveAt_dvd_four_mul_sq_mul_degree q hq hN0 L ζL hζL_prim uL huL_pow σL m₀
      hσL_ζ hσL_u x rfl hx1_deg
  have hm0_ne : m₀ ≠ 0 := fun h ↦ hrm₀ ⟨0, by simp [h]⟩
  have hm_nat_ne : m₀.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm0_ne
  have hm_fac : m₀.natAbs.factorization ℓ < j_exp := by
    by_contra hge
    push Not at hge
    exact hrm₀ (Int.ofNat_dvd_left.mpr
      ((Nat.Prime.pow_dvd_iff_le_factorization hℓ_prime hm_nat_ne).mpr hge))
  have hprod_ne : 4 * m₀.natAbs ^ 2 * D ≠ 0 := by positivity
  have hval_le : n_exp ≤ (4 * m₀.natAbs ^ 2 * D).factorization ℓ :=
    (Nat.Prime.pow_dvd_iff_le_factorization hℓ_prime hprod_ne).mp hdivN
  have h4_fac : (4 : ℕ).factorization ℓ ≤ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow,
      Nat.Prime.factorization Nat.prime_two]
    dsimp only [ℓ]
    split_ifs <;> simp
  have hD_fac : D.factorization ℓ ≤ D := by
    have hle : ℓ ^ D.factorization ℓ ≤ D := Nat.le_of_dvd hDpos (Nat.ordProj_dvd D ℓ)
    have hlt : D.factorization ℓ < ℓ ^ (D.factorization ℓ) :=
      Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hℓ_prime.two_le _)
    omega
  have hfac_eq : (4 * m₀.natAbs ^ 2 * D).factorization ℓ =
      (4 : ℕ).factorization ℓ + 2 * m₀.natAbs.factorization ℓ + D.factorization ℓ := by
    rw [Nat.factorization_mul (by positivity) (show D ≠ 0 from hDpos.ne'),
      Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hm_nat_ne),
      Nat.factorization_pow]
    simp
  rw [hfac_eq] at hval_le
  omega

/-- Failure of potential good reduction at a finite place of a number field rules out geometric
complex multiplication. -/
theorem not_hasGeometricCM_of_not_hasPotentialGoodReduction
    {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hnpg : ¬ (E⁄(v.adicCompletion K)).HasPotentialGoodReduction (v.adicCompletionIntegers K)) :
    ¬ E.HasGeometricCM := by
  rw [WeierstrassCurve.hasGeometricCM_iff]
  rintro ⟨f₀, hf₀⟩
  let F := v.adicCompletion K
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let := normalizedNormedField F
  have := normalizedNormedField_completeSpace F
  have := normalizedNormedField_isUltrametricDist F
  have hj_not_int : ¬ IsLocalization.IsInteger (v.adicCompletionIntegers K) (E⁄F).j := by
    rwa [← WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j]
  have hj_not_mem : (E⁄F).j ∉ 𝒪[F] := fun hmem ↦ hj_not_int ⟨⟨(E⁄F).j, by
    rw [← ValuationSubring.mem_toSubring, ← v.integer_eq_adicCompletionIntegers (K := K)]
    exact hmem⟩, rfl⟩
  have hj_gt1 : 1 < ‖(E⁄F).j‖ := by
    by_contra hle
    push Not at hle
    apply hj_not_mem
    refine (mem_integer_iff_normalizedAbsoluteValue_le_one (E⁄F).j).mpr ?_
    exact_mod_cast (normalizedNormedField_norm_def (E⁄F).j).symm.trans_le hle
  let qF : Fˣ := tateParameterOfJ (E⁄F).j hj_gt1
  have hqF : ‖(qF : F)‖ < 1 := norm_tateParameterOfJ_lt_one (E⁄F).j hj_gt1
  have hjET : (tateCurveAt qF hqF).j = (E⁄F).j := j_tateCurveAt_tateParameterOfJ (E⁄F).j hj_gt1
  let ET := tateCurveAt qF hqF
  let Falg := AlgebraicClosure F
  let ιK : SeparableClosure K →ₐ[K] Falg := IsSepClosed.lift
  have hEKF : (E⁄(SeparableClosure K)).map ιK.toRingHom = (E⁄F)⁄Falg := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    congr 1
    ext x
    simp [IsScalarTower.algebraMap_apply K F Falg]
  obtain ⟨f₁, hf₁⟩ := exists_endomorphism_notMem_range_intCast_of_eq
    (congrArg WeierstrassCurve.toAffine hEKF) (f₀.map ιK.toRingHom)
    (map_notMem_range_intCast ιK.toRingHom f₀ hf₀)
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq ((E⁄F)⁄Falg) (ET⁄Falg) (by
    dsimp only [ET]
    change ((E⁄F).map (algebraMap F Falg)).j = ((tateCurveAt qF hqF).map (algebraMap F Falg)).j
    rw [WeierstrassCurve.map_j, WeierstrassCurve.map_j, hjET])
  let iso : Isogeny ((E⁄F)⁄Falg).toAffine (ET⁄Falg).toAffine :=
    Isogeny.variableChangeIsogeny C (congrArg WeierstrassCurve.toAffine hC)
  let isoInv : Isogeny (ET⁄Falg).toAffine ((E⁄F)⁄Falg).toAffine :=
    Isogeny.variableChangeIsogeny C⁻¹ (by rw [← hC, inv_smul_smul])
  let f₂ : Isogeny.Hom (ET⁄Falg).toAffine (ET⁄Falg).toAffine :=
    (Isogeny.Hom.ofIsogeny iso).comp (f₁.comp (Isogeny.Hom.ofIsogeny isoInv))
  have hf₂ : f₂ ∉ Set.range ((↑) : ℤ → Isogeny.Hom (ET⁄Falg).toAffine (ET⁄Falg).toAffine) :=
    isogenyHom_conj_notMem_range_intCast iso isoInv (Isogeny.variableChangeIsogeny_inv_comp C _ _)
      f₁ hf₁
  obtain ⟨M, _, _, fM, hfM⟩ := exists_descent_endomorphism_finiteNormal ET f₂ hf₂
  let : NormedField M := algebraicExtensionNormedField F M
  let : ValuativeRel M := algebraicExtensionValuativeRel F M
  let : TopologicalSpace M := algebraicExtensionNormedFieldTopology F M
  have : CompleteSpace M := algebraicExtensionNormedField_completeSpace F M
  have : IsUltrametricDist M := algebraicExtensionNormedField_isUltrametricDist F M
  have : IsNonarchimedeanLocalField M := finiteExtension_isNonarchimedeanLocalField F M
  let qM : Mˣ := Units.map (algebraMap F M : F →* M) qF
  have hqM : ‖(qM : M)‖ < 1 := by
    have hnorm : ‖(qM : M)‖ = ‖(qF : F)‖ := by
      rw [Units.coe_map, MonoidHom.coe_ofClass, algebraicExtensionNormedField_norm_algebraMap,
        normalizedNormedField_norm_def]
    rwa [hnorm]
  have hETM : ET⁄M = tateCurveAt qM hqM := by
    have : RingHomIsometric (algebraMap F M) := ⟨by
      intro a
      rw [algebraicExtensionNormedField_norm_algebraMap, normalizedNormedField_norm_def]⟩
    exact map_tateCurveAt (algebraMap F M) qF hqF
  have hk₀ : (normalizedValuation M qM).toAdd ≠ 0 := by
    intro h0
    have hmem_inv : ((qM⁻¹ : Mˣ) : M) ∈ 𝒪[M] := by
      rw [mem_integer_iff_toAdd_normalizedValuation_nonneg]
      have : (normalizedValuation M qM⁻¹).toAdd = -(normalizedValuation M qM).toAdd := by
        simp [map_inv]
      rw [this, h0, neg_zero]
    have hle_inv : ‖((qM⁻¹ : Mˣ) : M)‖ ≤ 1 := by
      have hvle : ((qM⁻¹ : Mˣ) : M) ≤ᵥ 1 :=
        (ValuativeRel.valuation M).vle_one_iff.mpr ((Valuation.mem_integer_iff _ _).mp hmem_inv)
      rwa [algebraicExtensionValuativeRel_vle_iff, norm_one] at hvle
    have hinv_norm : ‖((qM⁻¹ : Mˣ) : M)‖ = ‖(qM : M)‖⁻¹ := by simp
    rw [hinv_norm] at hle_inv
    have hlt : 1 < ‖(qM : M)‖⁻¹ := one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr qM.ne_zero, hqM⟩
    linarith
  obtain ⟨fT, hfT⟩ := exists_endomorphism_notMem_range_intCast_of_eq
    (congrArg WeierstrassCurve.toAffine hETM) fM hfM
  exact hfT (mem_range_intCast_of_tateCurveAt qM hqM hk₀ fT)

end SelmerCompanions

end
