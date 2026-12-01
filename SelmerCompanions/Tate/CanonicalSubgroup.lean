module

public import Mathlib.RingTheory.RootsOfUnity.Basic
public import SelmerCompanions.Tate.Uniformization
public import SelmerCompanions.Tate.VariableChangeTorsion

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.NodeStratum
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Strata
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Surjectivity
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Basic
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# The Canonical Subgroup of Tate Curves and Bad-Reduction Curves

Develops the canonical subgroup `InCanonicalSubgroup W m P` of a Tate curve and of an elliptic
curve without potential good reduction over a local field of characteristic zero, proving:
- invariance under variable changes (`inCanonicalSubgroup_of_smul`, `inCanonicalSubgroup_cast`),
- invariance under finite base changes (`inCanonicalSubgroup_iff_baseChange`),
- Remark 2.2 characterizing canonical vs. non-canonical `3`-torsion points via normalized norms
  (`not_inCanonicalSubgroup_of_norm_lt_one`,
   `tateCurveAt_three_torsion_node_of_not_inCanonicalSubgroup`), and
- exact cardinality `3` of the canonical subgroup in `E[3]`
  (`card_inCanonicalSubgroup_eq_three_of_not_hasPotentialGoodReduction`).
-/

public section

noncomputable section

universe u

open TauCeti
open scoped TauCeti WeierstrassCurve Classical Polynomial ValuativeRel

namespace SelmerCompanions

section CanonicalHelpers

/-- Characteristic zero descends across any algebra map between fields. -/
theorem charZero_of_injective_algebraMap (K L : Type*) [Field K] [CharZero K]
    [Field L] [Algebra K L] : CharZero L :=
  ⟨fun a b h =>
    Nat.cast_injective ((algebraMap K L).injective (by simpa only [map_natCast] using h))⟩

/-- A `K`-algebra hom between valuative extensions preserves `≤ᵥ`. -/
theorem algHom_vle_iff {K L M : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra K M] [ValuativeExtension K M]
    (φ : L →ₐ[K] M) (x y : L) :
    φ x ≤ᵥ φ y ↔ x ≤ᵥ y := by
  let E : IntermediateField K M := φ.fieldRange
  let e : L ≃ₐ[K] E := AlgEquiv.ofInjectiveField φ
  let _ : ValuativeRel E := .ofValuation ((ValuativeRel.valuation L).comap (e.symm : E →+* L))
  have _ : (Valuation.comap (e.symm : E →+* L) (ValuativeRel.valuation L)).Compatible :=
    .ofValuation _
  have hE_vle : ∀ a b : E, a ≤ᵥ b ↔ e.symm a ≤ᵥ e.symm b := by
    intro a b
    rw [(Valuation.comap (e.symm : E →+* L) (ValuativeRel.valuation L)).vle_iff_le]
    change (ValuativeRel.valuation L) (e.symm a) ≤ (ValuativeRel.valuation L) (e.symm b) ↔ _
    rw [← (ValuativeRel.valuation L).vle_iff_le]
  have _ : ValuativeExtension K E := by
    refine ⟨fun {a b} => ?_⟩
    rw [hE_vle, AlgEquiv.commutes, AlgEquiv.commutes]
    exact ValuativeExtension.vle_iff_vle
  have := (inferInstance : ValuativeExtension E M)
  change (algebraMap E M (e x)) ≤ᵥ (algebraMap E M (e y)) ↔ x ≤ᵥ y
  rw [ValuativeExtension.vle_iff_vle (A := E) (B := M), hE_vle, e.symm_apply_apply,
    e.symm_apply_apply]

/-- A `K`-algebra hom between valuative extensions preserves normalized norm `< 1`. -/
theorem algHom_norm_lt_one_iff {K L M : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra K M] [ValuativeExtension K M]
    (φ : L →ₐ[K] M) (x : L) :
    @norm M (normalizedNormedField M).toNorm (φ x) < 1 ↔
      @norm L (normalizedNormedField L).toNorm x < 1 := by
  rw [norm_lt_one_iff_val_lt_one, norm_lt_one_iff_val_lt_one,
    ← (ValuativeRel.valuation M).map_one, ← (ValuativeRel.valuation L).map_one,
    ← (ValuativeRel.valuation M).vlt_iff_lt, ← (ValuativeRel.valuation L).vlt_iff_lt,
    ← ValuativeRel.not_vle, ← ValuativeRel.not_vle, ← map_one φ, algHom_vle_iff]

/-- A `K`-algebra hom between valuative extensions preserves normalized norm `≤ 1`. -/
theorem algHom_norm_le_one_iff {K L M : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra K M] [ValuativeExtension K M]
    (φ : L →ₐ[K] M) (x : L) :
    @norm M (normalizedNormedField M).toNorm (φ x) ≤ 1 ↔
      @norm L (normalizedNormedField L).toNorm x ≤ 1 := by
  rw [norm_le_one_iff_mem_integer, norm_le_one_iff_mem_integer,
    Valuation.mem_integer_iff, Valuation.mem_integer_iff,
    ← (ValuativeRel.valuation M).map_one, ← (ValuativeRel.valuation L).map_one,
    ← (ValuativeRel.valuation M).vle_iff_le, ← (ValuativeRel.valuation L).vle_iff_le,
    ← map_one φ, algHom_vle_iff]

/-- Any `K`-algebra hom between valuative extensions of local fields is continuous for their
normalized-normed topologies. -/
theorem algHom_continuous {K L M : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra K M] [ValuativeExtension K M]
    (φ : L →ₐ[K] M) :
    @Continuous L M (normalizedNormedField L).toUniformSpace.toTopologicalSpace
      (normalizedNormedField M).toUniformSpace.toTopologicalSpace φ := by
  let _ : Algebra L M := RingHom.toAlgebra φ.toRingHom
  have _ : ValuativeExtension L M := ⟨fun {x y} => (algHom_vle_iff φ x y)⟩
  have hcont : Continuous (algebraMap L M) := by
    refine continuous_algebraMap_of_coinitial L M fun y hy => ?_
    let nL := normalizedNormedField L
    let nM := normalizedNormedField M
    obtain ⟨π₀, hπ₀_ne, hπ₀_lt⟩ :=
      Valuation.IsNontrivial.exists_lt_one (v := ValuativeRel.valuation L)
    have hφπ₀_lt : @norm M nM.toNorm (φ π₀) < 1 :=
      (algHom_norm_lt_one_iff φ π₀).mpr ((norm_lt_one_iff_val_lt_one π₀).mpr hπ₀_lt)
    have hy_pos : 0 < @norm M nM.toNorm y := by
      rw [normalizedNormedField_norm_def]
      exact_mod_cast (normalizedAbsoluteValue M).pos hy
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hy_pos hφπ₀_lt
    refine ⟨π₀ ^ k, pow_ne_zero k hπ₀_ne, ?_⟩
    rw [← ValuativeRel.not_vlt, (ValuativeRel.valuation M).vlt_iff_lt,
      ← normalizedAbsoluteValue_lt_normalizedAbsoluteValue_iff]
    change ¬ normalizedAbsoluteValue M y < normalizedAbsoluteValue M (φ (π₀ ^ k))
    have hlt : normalizedAbsoluteValue M (φ (π₀ ^ k)) < normalizedAbsoluteValue M y := by
      rw [map_pow, map_pow]
      rw [normalizedNormedField_norm_def, normalizedNormedField_norm_def] at hk
      exact_mod_cast hk
    exact not_lt_of_gt hlt
  change @Continuous L M (normalizedNormedFieldTopology L)
    (normalizedNormedFieldTopology M) (algebraMap L M)
  rw [normalizedNormedField_topology_eq L, normalizedNormedField_topology_eq M]
  exact hcont

/-- Push forward an `m`-th root of unity along a ring homomorphism `φ : L →+* M`. -/
@[expose] def restrictRootsOfUnity {L M : Type*} [CommRing L] [CommRing M]
    (φ : L →+* M) (m : ℕ) (ζ : rootsOfUnity m L) : rootsOfUnity m M :=
  ⟨Units.map (φ : L →* M) (ζ : Lˣ), by
    by_cases hm : m = 0
    · subst hm; simp
    · have : NeZero m := ⟨hm⟩
      rw [mem_rootsOfUnity, ← map_pow]
      have hmζ := ζ.prop
      rw [mem_rootsOfUnity] at hmζ
      rw [hmζ, map_one]⟩

/-- Additive version of `restrictRootsOfUnity`. -/
@[expose] def restrictAdditiveRootsOfUnity {L M : Type*} [CommRing L] [CommRing M]
    (φ : L →+* M) (m : ℕ) (ζ : Additive (rootsOfUnity m L)) : Additive (rootsOfUnity m M) :=
  Additive.ofMul (restrictRootsOfUnity φ m (Additive.toMul ζ))

/-- Corestrict a `K`-algebra hom into an intermediate field containing its image. -/
private def intermediateFieldLift {K L A : Type*} [Field K] [Field L] [Field A]
    [Algebra K L] [Algebra K A] (φ : L →ₐ[K] A) (M : IntermediateField K A)
    (hmem : ∀ x, φ x ∈ M) : L →ₐ[K] M :=
  φ.codRestrict M.toSubalgebra hmem

private theorem norm_rootsOfUnity_eq_one {L : Type*} [NormedField L]
    {m : ℕ} (hm : m ≠ 0) (ζ : rootsOfUnity m L) :
    ‖((ζ : Lˣ) : L)‖ = 1 := by
  have : NeZero m := ⟨hm⟩
  have hpow : ‖((ζ : Lˣ) : L)‖ ^ m = 1 := by
    rw [← norm_pow]
    have h1 : ((ζ : Lˣ) ^ m : Lˣ) = 1 := by rw [← mem_rootsOfUnity]; exact ζ.prop
    have h1' : (((ζ : Lˣ) : L) ^ m) = 1 := by
      simpa [← Units.val_pow_eq_pow_val] using congrArg Units.val h1
    rw [h1', norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).mp hpow

private theorem zpow_le_one_of_nonpos_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {k : ℤ} (hk : k ≤ 0) : 1 ≤ r ^ k := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hk)
  have hk' : k = -(n : ℤ) := by omega
  rw [hk', zpow_neg, zpow_natCast, one_le_inv₀ (pow_pos hr0 n)]
  exact pow_le_one₀ hr0.le hr1.le

private theorem zpow_lt_one_of_pos_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {k : ℤ} (hk : 0 < k) : r ^ k < 1 := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - 1 by omega)
  have hk' : k = (n : ℤ) + 1 := by omega
  rw [hk', zpow_add₀ hr0.ne', zpow_natCast, zpow_one]
  have hle : r ^ n * r ≤ 1 * r := mul_le_mul_of_nonneg_right (pow_le_one₀ hr0.le hr1.le) hr0.le
  exact hle.trans_lt (by simpa using hr1)

private theorem variableChangeTorsionCoeffEquiv_inv_apply {K : Type*} [Field K]
    (W₁ W₂ : WeierstrassCurve K) (D : WeierstrassCurve.VariableChange K) (hD : D • W₁ = W₂)
    (hDinv : D⁻¹ • W₂ = W₁) (m : ℕ) (P : W₁.TorsionCoeff m) :
    variableChangeTorsionCoeffEquiv W₂ W₁ D⁻¹ hDinv m
        (variableChangeTorsionCoeffEquiv W₁ W₂ D hD m P) = P := by
  ext : 1
  apply W₁.pointCoeffEquiv.symm.injective
  dsimp only [variableChangeTorsionCoeffEquiv]
  rw [AddEquiv.torsionByCongr_apply_coe, AddEquiv.torsionByCongr_apply_coe]
  simp only [variableChangePointCoeffEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  rcases hP₀ : W₁.pointCoeffEquiv.symm (P : W₁.PointCoeff) with _ | ⟨x, y, hns⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def]
    change AddEquiv.cast _ ((W₂.pointEquivVariableChange _ D⁻¹).symm
        (AddEquiv.cast _ ((W₁.pointEquivVariableChange _ D).symm 0))) = 0
    rw [map_zero, addEquiv_cast_zero, map_zero, addEquiv_cast_zero]
  · rw [WeierstrassCurve.pointEquivVariableChange_symm_some, addEquiv_cast_some,
      WeierstrassCurve.pointEquivVariableChange_symm_some, addEquiv_cast_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    simp only [inv_inv, WeierstrassCurve.VariableChange.baseChange,
      WeierstrassCurve.VariableChange.map_u, WeierstrassCurve.VariableChange.map_r,
      WeierstrassCurve.VariableChange.map_s, WeierstrassCurve.VariableChange.map_t,
      WeierstrassCurve.VariableChange.inv_def, Units.coe_map, MonoidHom.coe_ofClass,
      Units.val_inv_eq_inv_val, map_inv₀, map_neg, map_mul, map_sub, map_pow]
    have hu : algebraMap K (SeparableClosure K) (D.u : K) ≠ 0 := by simp
    constructor <;> field_simp [hu] <;> ring

private theorem pointEquivVariableChange_one_symm_some {K L : Type*} [Field K]
    (W : WeierstrassCurve K) [Field L] [DecidableEq L] [Algebra K L]
    (x y : L) (hns : (W⁄L).toAffine.Nonsingular x y) :
    ∃ hns' : (((1 : WeierstrassCurve.VariableChange K) • W)⁄L).toAffine.Nonsingular x y,
      (W.pointEquivVariableChange L 1).symm (.some x y hns) = .some x y hns' := by
  refine ⟨by rw [one_smul]; exact hns, ?_⟩
  rw [WeierstrassCurve.pointEquivVariableChange_symm_some,
    WeierstrassCurve.Affine.Point.some.injEq]
  simp [WeierstrassCurve.VariableChange.baseChange, WeierstrassCurve.VariableChange.inv_def,
    WeierstrassCurve.VariableChange.one_def]

end CanonicalHelpers

/-! ## Tate Uniformization Map Compatibility -/

section TateUniformizationMaps

private theorem tateUnitHom_eq_tateUniformization {L : Type*}
    [NormedField L] [CompleteSpace L] [IsUltrametricDist L] [DecidableEq L]
    (q : Lˣ) (hq : ‖(q : L)‖ < 1) (u : Lˣ) :
    AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point)
      (weierstrassCurve_baseChange_self (tateCurveAt q hq))
      (tateUnitHom L q hq (.ofMul u)) =
    tateUniformization q hq u := by
  rw [tateUnitHom_ofMul, tateUniformizationBaseChange_def]
  have hq' : Units.map (algebraMap L L : L →* L) q = q := by ext; simp
  rw [AddEquiv.cast_apply]
  cases hq'
  rfl

private theorem map_tateUnitHom_of_continuous {L M : Type*}
    [NormedField L] [CompleteSpace L] [IsUltrametricDist L] [DecidableEq L]
    [NormedField M] [CompleteSpace M] [IsUltrametricDist M] [DecidableEq M]
    [Algebra L M] (hf : Continuous (algebraMap L M)) (q : Lˣ) (hq : ‖(q : L)‖ < 1)
    (hqM : ‖((Units.map (algebraMap L M : L →* M) q : Mˣ) : M)‖ < 1) (u : Lˣ) :
    AddEquiv.cast (M := fun V : WeierstrassCurve M => V.toAffine.Point)
      (by
        change (tateCurveAt q hq).map (algebraMap L M) =
          tateCurveAt (Units.map (algebraMap L M : L →* M) q) hqM
        exact tateCurveAt_map_of_continuous (algebraMap L M) hf q hq hqM)
      (WeierstrassCurve.Affine.Point.map (Algebra.ofId L M)
        (tateUnitHom L q hq (.ofMul u))) =
    tateUniformization (Units.map (algebraMap L M : L →* M) q) hqM
      (Units.map (algebraMap L M : L →* M) u) := by
  have hmem_iff : (u : Lˣ) ∈ Subgroup.zpowers q ↔
      (Units.map (algebraMap L M : L →* M) u : Mˣ) ∈
        Subgroup.zpowers (Units.map (algebraMap L M : L →* M) q) := by
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, by ext; simp⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, Units.ext ((algebraMap L M).injective ?_)⟩
      simpa using congrArg (fun x : Mˣ => (x : M)) hk
  by_cases hu : (u : Lˣ) ∈ Subgroup.zpowers q
  · have hu' : (QuotientGroup.mk u : Lˣ ⧸ Subgroup.zpowers q) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hu
    have huM' : (QuotientGroup.mk (Units.map (algebraMap L M : L →* M) u) :
        Mˣ ⧸ Subgroup.zpowers (Units.map (algebraMap L M : L →* M) q)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hmem_iff.mp hu)
    have htate0 : tateUnitHom L q hq (.ofMul u) = 0 := by
      apply (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point)
        (weierstrassCurve_baseChange_self (tateCurveAt q hq))).injective
      rw [tateUnitHom_eq_tateUniformization, hu', tateUniformization_one, map_zero]
    rw [htate0, huM', tateUniformization_one, WeierstrassCurve.Affine.Point.map_zero,
      addEquiv_cast_zero]
  · have hne : (QuotientGroup.mk u : Lˣ ⧸ Subgroup.zpowers q) ≠ 1 := by
      rwa [ne_eq, QuotientGroup.eq_one_iff]
    have hneM : (QuotientGroup.mk (Units.map (algebraMap L M : L →* M) u) :
        Mˣ ⧸ Subgroup.zpowers (Units.map (algebraMap L M : L →* M) q)) ≠ 1 := by
      rw [ne_eq, QuotientGroup.eq_one_iff]; exact mt hmem_iff.mpr hu
    rcases hP : tateUniformization q hq u with _ | ⟨x, y, hns⟩
    · exact absurd ((tateUniformization_eq_zero_iff q hq _).mp hP) hne
    · have hcoords := (tateUniformization_eq_some_iff q hq u hns).mp hP
      rw [tateQuotientCoordinates_mk] at hcoords
      obtain ⟨-, hx_eq, hy_eq⟩ := hcoords
      have htate_some : tateUnitHom L q hq (.ofMul u) =
          .some x y (by
            change ((tateCurveAt q hq)⁄L).toAffine.Nonsingular x y
            rw [weierstrassCurve_baseChange_self]; exact hns) := by
        apply (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point)
          (weierstrassCurve_baseChange_self (tateCurveAt q hq))).injective
        rw [tateUnitHom_eq_tateUniformization, hP, addEquiv_cast_some]
      rw [htate_some, WeierstrassCurve.Affine.Point.map_some, addEquiv_cast_some]
      symm
      rw [tateUniformization_eq_some_iff]
      refine ⟨hneM, ?_⟩
      rw [tateQuotientCoordinates_mk, ← hx_eq, ← hy_eq]
      exact ⟨(map_tateUniformizationX (algebraMap L M) hf q u hq).symm,
        (map_tateUniformizationY (algebraMap L M) hf q u hq).symm⟩

private theorem tateUniformization_map_ringHom {L M : Type*}
    [NormedField L] [CompleteSpace L] [IsUltrametricDist L]
    [NormedField M] [CompleteSpace M] [IsUltrametricDist M]
    (φ : L →+* M) (hφ : Continuous φ) (q : Lˣ) (hq : ‖(q : L)‖ < 1)
    (hqM : ‖((Units.map (φ : L →* M) q : Mˣ) : M)‖ < 1) (u : Lˣ) :
    (tateUniformization q hq u = 0 ∧
      tateUniformization (Units.map (φ : L →* M) q) hqM (Units.map (φ : L →* M) u) = 0) ∨
    ∃ (xL yL : L) (hL : (tateCurveAt q hq).toAffine.Nonsingular xL yL)
      (hM : (tateCurveAt (Units.map (φ : L →* M) q) hqM).toAffine.Nonsingular (φ xL) (φ yL)),
      tateUniformization q hq u = .some xL yL hL ∧
      tateUniformization (Units.map (φ : L →* M) q) hqM (Units.map (φ : L →* M) u) =
        .some (φ xL) (φ yL) hM := by
  let _ : Algebra L M := RingHom.toAlgebra φ
  let _ : DecidableEq L := Classical.decEq L
  let _ : DecidableEq M := Classical.decEq M
  have hM_map_eq : (tateCurveAt q hq)⁄M =
      tateCurveAt (Units.map (φ : L →* M) q) hqM :=
    tateCurveAt_map_of_continuous φ hφ q hq hqM
  have hunit_map := map_tateUnitHom_of_continuous (L := L) (M := M) hφ q hq hqM u
  have hcastL := tateUnitHom_eq_tateUniformization q hq u
  rcases hU : tateUniformization q hq u with _ | ⟨xL, yL, hnsL⟩
  · left
    have hL0 : tateUnitHom L q hq (.ofMul u) = 0 := by
      apply (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point)
        (weierstrassCurve_baseChange_self _)).injective
      rw [hcastL, hU, map_zero, ← WeierstrassCurve.Affine.Point.zero_def]
    refine ⟨rfl, ?_⟩
    change tateUniformization (Units.map (algebraMap L M : L →* M) q) hqM
      (Units.map (algebraMap L M : L →* M) u) = 0
    rw [← hunit_map, hL0, WeierstrassCurve.Affine.Point.map_zero, addEquiv_cast_zero]
  · right
    have hL_some : tateUnitHom L q hq (.ofMul u) =
        .some xL yL (by
          change ((tateCurveAt q hq)⁄L).toAffine.Nonsingular xL yL
          rw [weierstrassCurve_baseChange_self]; exact hnsL) := by
      apply (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point)
        (weierstrassCurve_baseChange_self _)).injective
      rw [hcastL, hU, addEquiv_cast_some]
    have hM_unif := hunit_map.symm
    rw [hL_some, WeierstrassCurve.Affine.Point.map_some, addEquiv_cast_some] at hM_unif
    have hM_ns : (tateCurveAt (Units.map (φ : L →* M) q) hqM).toAffine.Nonsingular
        (φ xL) (φ yL) := by
      rw [← hM_map_eq]
      exact ((tateCurveAt q hq).toAffine.map_nonsingular φ.injective xL yL).mpr hnsL
    refine ⟨xL, yL, hnsL, hM_ns, rfl, ?_⟩
    change tateUniformization (Units.map (algebraMap L M : L →* M) q) hqM
      (Units.map (algebraMap L M : L →* M) u) = .some (φ xL) (φ yL) hM_ns
    rw [hM_unif, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨rfl, rfl⟩

private theorem tateRoots_map_coords_of_continuous {L M : Type*}
    [NormedField L] [CompleteSpace L] [IsUltrametricDist L] [DecidableEq L]
    [NormedField M] [CompleteSpace M] [IsUltrametricDist M] [DecidableEq M]
    (φ : L →+* M) (hφ : Continuous φ) (q : Lˣ) (hq : ‖(q : L)‖ < 1)
    (hqM : ‖((Units.map (φ : L →* M) q : Mˣ) : M)‖ < 1)
    (m : ℕ) (ζ : Additive (rootsOfUnity m L)) :
    let qM : Mˣ := Units.map (φ : L →* M) q
    let ζM := restrictAdditiveRootsOfUnity φ m ζ
    ((tateRootsOfUnityHom L q hq m ζ : ((tateCurveAt q hq)⁄L).toAffine.Point) = 0 ∧
      (tateRootsOfUnityHom M qM hqM m ζM : ((tateCurveAt qM hqM)⁄M).toAffine.Point) = 0) ∨
    ∃ (x₁ y₁ : L) (h₁ : ((tateCurveAt q hq)⁄L).toAffine.Nonsingular x₁ y₁)
        (hM₁ : ((tateCurveAt qM hqM)⁄M).toAffine.Nonsingular (φ x₁) (φ y₁)),
      (tateRootsOfUnityHom L q hq m ζ : ((tateCurveAt q hq)⁄L).toAffine.Point) =
        .some x₁ y₁ h₁ ∧
      (tateRootsOfUnityHom M qM hqM m ζM : ((tateCurveAt qM hqM)⁄M).toAffine.Point) =
        .some (φ x₁) (φ y₁) hM₁ := by
  intro qM ζM
  rw [coe_tateRootsOfUnityHom, coe_tateRootsOfUnityHom]
  have hcastL := tateUnitHom_eq_tateUniformization q hq ((Additive.toMul ζ : rootsOfUnity m L) : Lˣ)
  have hcastM := tateUnitHom_eq_tateUniformization qM hqM
    ((Additive.toMul ζM : rootsOfUnity m M) : Mˣ)
  have hζM_val : ((Additive.toMul ζM : rootsOfUnity m M) : Mˣ) =
      Units.map (φ : L →* M) ((Additive.toMul ζ : rootsOfUnity m L) : Lˣ) := rfl
  rcases tateUniformization_map_ringHom φ hφ q hq hqM
      ((Additive.toMul ζ : rootsOfUnity m L) : Lˣ) with
    ⟨hL0, hM0⟩ | ⟨x₁, y₁, h₁, hM₁, hL_some, hM_some⟩
  · left
    refine ⟨?_, ?_⟩
    · apply (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point)
        (weierstrassCurve_baseChange_self _)).injective
      rw [hcastL, hL0, map_zero]
    · apply (AddEquiv.cast (M := fun V : WeierstrassCurve M => V.toAffine.Point)
        (weierstrassCurve_baseChange_self _)).injective
      rw [hcastM, hζM_val, hM0, map_zero]
  · right
    have h₁' : ((tateCurveAt q hq)⁄L).toAffine.Nonsingular x₁ y₁ := by
      rw [weierstrassCurve_baseChange_self]; exact h₁
    have hM₁' : ((tateCurveAt qM hqM)⁄M).toAffine.Nonsingular (φ x₁) (φ y₁) := by
      rw [weierstrassCurve_baseChange_self]; exact hM₁
    refine ⟨x₁, y₁, h₁', hM₁', ?_, ?_⟩
    · apply (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point)
        (weierstrassCurve_baseChange_self _)).injective
      rw [hcastL, hL_some, addEquiv_cast_some]
    · apply (AddEquiv.cast (M := fun V : WeierstrassCurve M => V.toAffine.Point)
        (weierstrassCurve_baseChange_self _)).injective
      rw [hcastM, hζM_val, hM_some, addEquiv_cast_some]

end TateUniformizationMaps

/-! ## Canonical Subgroup: Invariance and Base Change -/

section CanonicalInvariance

private theorem map_cast_variableChange_symm {K L : Type*} [Field K] [Field L] [Algebra K L]
    {V₁ V₂ : WeierstrassCurve K} (C₀ : WeierstrassCurve.VariableChange K) (hC₀ : C₀ • V₁ = V₂)
    (ι : L →ₐ[K] SeparableClosure K) (hL : (C₀ • V₁)⁄L = V₂⁄L)
    (hK : (C₀ • V₁)⁄(SeparableClosure K) = V₂⁄(SeparableClosure K))
    (Q : (V₁⁄L).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map ι
        (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hL
          ((V₁.pointEquivVariableChange L C₀).symm Q)) =
      AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure K) => V.toAffine.Point) hK
        ((V₁.pointEquivVariableChange (SeparableClosure K) C₀).symm
          (WeierstrassCurve.Affine.Point.map ι Q)) := by
  subst hC₀
  rw [← WeierstrassCurve.map_pointEquivVariableChange_symm V₁ (SeparableClosure K) C₀ ι]
  rfl

/-- `InCanonicalSubgroup` is invariant under a change of variables `D • W₁ = W₂`. -/
theorem inCanonicalSubgroup_of_smul {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (D : WeierstrassCurve.VariableChange K) (hD : D • W₁ = W₂) (m : ℕ) (P : W₁.TorsionCoeff m) :
    InCanonicalSubgroup W₁ m P ↔
      InCanonicalSubgroup W₂ m (variableChangeTorsionCoeffEquiv W₁ W₂ D hD m P) := by
  suffices hfwd : ∀ {V₁ V₂ : WeierstrassCurve K} [V₁.IsElliptic] [V₂.IsElliptic]
      (C₀ : WeierstrassCurve.VariableChange K) (hC₀ : C₀ • V₁ = V₂) (Q : V₁.TorsionCoeff m),
      InCanonicalSubgroup V₁ m Q →
      InCanonicalSubgroup V₂ m (variableChangeTorsionCoeffEquiv V₁ V₂ C₀ hC₀ m Q) by
    refine ⟨hfwd D hD P, fun h => ?_⟩
    have hDinv : D⁻¹ • W₂ = W₁ := by rw [← hD, inv_smul_smul]
    rw [← variableChangeTorsionCoeffEquiv_inv_apply W₁ W₂ D hD hDinv m P]
    exact hfwd D⁻¹ hDinv _ h
  intro V₁ V₂ _ _ C₀ hC₀ Q ⟨L, _, _, _, _, _, _, _, ι, q, hq, C, ζ, hC, hQ⟩
  let _ := normalizedNormedField L
  have _ := normalizedNormedField_completeSpace L
  have _ := normalizedNormedField_isUltrametricDist L
  have hC₀_eq : (C₀.baseChange L * C) • tateCurveAt q hq = V₂⁄L := by
    rw [mul_smul, hC]
    change C₀.map (algebraMap K L) • V₁.map (algebraMap K L) = V₂.map (algebraMap K L)
    rw [WeierstrassCurve.map_variableChange, hC₀]
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ι, q, hq, C₀.baseChange L * C, ζ, hC₀_eq, ?_⟩
  apply V₂.pointCoeffEquiv.symm.injective
  rw [AddEquiv.symm_apply_apply, pointCoeffEquiv_symm_variableChangeTorsionCoeffEquiv,
    ← hQ, AddEquiv.symm_apply_apply]
  set z₀ : ((tateCurveAt q hq)⁄L).toAffine.Point := (tateRootsOfUnityHom L q hq m ζ).1
  set P_t := ((tateCurveAt q hq).pointEquivVariableChange L C).symm z₀
  set P₂ := ((tateCurveAt q hq).pointEquivVariableChange L (C₀.baseChange L * C)).symm z₀
  have hL_eq1 : ((C₀.baseChange L * C) • tateCurveAt q hq)⁄L = (C₀ • V₁)⁄L := by
    rw [hC₀_eq, weierstrassCurve_baseChange_self, hC₀]
  have hL_eq2 : (C • tateCurveAt q hq)⁄L = V₁⁄L := by
    rw [hC, weierstrassCurve_baseChange_self]
  have hP₂_eq : ((V₁.pointEquivVariableChange L C₀)
      (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hL_eq1 P₂)) =
      AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hL_eq2 P_t := by
    apply (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point)
      hL_eq2).symm.injective
    rw [AddEquiv.symm_apply_apply]
    apply ((tateCurveAt q hq).pointEquivVariableChange L C).injective
    have hP₂_z0 : ((tateCurveAt q hq).pointEquivVariableChange L (C₀.baseChange L * C)) P₂ = z₀ :=
      AddEquiv.apply_symm_apply _ z₀
    rw [AddEquiv.apply_symm_apply _ z₀, ← hP₂_z0]
    rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
    · change ((tateCurveAt q hq).pointEquivVariableChange L C)
          ((AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hL_eq2).symm
            ((V₁.pointEquivVariableChange L C₀)
              (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hL_eq1 0))) =
        ((tateCurveAt q hq).pointEquivVariableChange L (C₀.baseChange L * C)) 0
      simp only [map_zero]
    · have hcast_symm : ∀ {V₁ V₂ : WeierstrassCurve L} (hV : V₁ = V₂) {x y : L}
          {hns : V₂.toAffine.Nonsingular x y},
          (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hV).symm
            (.some x y hns) = .some x y (hV.symm ▸ hns) := by
        rintro V₁ _ rfl x y hns; rfl
      rw [addEquiv_cast_some hL_eq1, WeierstrassCurve.pointEquivVariableChange_some,
        hcast_symm hL_eq2, WeierstrassCurve.pointEquivVariableChange_some,
        WeierstrassCurve.pointEquivVariableChange_some, WeierstrassCurve.Affine.Point.some.injEq]
      simp only [WeierstrassCurve.VariableChange.baseChange, WeierstrassCurve.VariableChange.map_u,
        WeierstrassCurve.VariableChange.map_r, WeierstrassCurve.VariableChange.map_s,
        WeierstrassCurve.VariableChange.map_t, WeierstrassCurve.VariableChange.mul_def,
        Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul, map_mul, map_add, map_pow]
      constructor <;> simp [Algebra.algebraMap_self] <;> ring
  have hL_eq3 : ((C₀.baseChange L * C) • tateCurveAt q hq)⁄L = V₂⁄L := by
    rw [hC₀_eq, weierstrassCurve_baseChange_self]
  have hL_eq4 : (C₀ • V₁)⁄L = V₂⁄L := by rw [hC₀]
  have hP₂_symm : AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hL_eq3 P₂ =
      AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hL_eq4
        ((V₁.pointEquivVariableChange L C₀).symm
          (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hL_eq2 P_t)) := by
    rw [← hP₂_eq, AddEquiv.symm_apply_apply]
    rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
    · change AddEquiv.cast _ 0 = AddEquiv.cast _ (AddEquiv.cast _ 0)
      simp only [addEquiv_cast_zero]
    · simp only [addEquiv_cast_some]
  rw [hP₂_symm]
  exact map_cast_variableChange_symm C₀ hC₀ ι hL_eq4 (by rw [hC₀]) _

/-- `InCanonicalSubgroup` is invariant under definitional/propositional equalities of curves. -/
theorem inCanonicalSubgroup_cast {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (hW : W₁ = W₂) (m : ℕ) (P : W₁.TorsionCoeff m) :
    InCanonicalSubgroup W₁ m P ↔
      InCanonicalSubgroup W₂ m
        (AddEquiv.cast (M := fun V : WeierstrassCurve K => V.TorsionCoeff m) hW P) := by
  subst hW; rfl

private theorem inCanonicalSubgroup_mpr_cast_aux
    {K F L SK SF : Type u} [Field K] [Field F] [Field L] [Field SK] [Field SF]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    [Algebra K SK] [Algebra K SF] [Algebra F SF] [IsScalarTower K F SF]
    (τ : SK →ₐ[K] SF) (ιL : L →ₐ[F] SF) (ι : L →ₐ[K] SK) (hcomm : ∀ x : L, τ (ι x) = ιL x)
    (W : WeierstrassCurve K) {V₁ : WeierstrassCurve L}
    (hV₁ : V₁ = W⁄L) (hV₂ : V₁ = (W⁄F)⁄L) (Q : V₁.toAffine.Point) :
    AddEquiv.cast (M := fun V : WeierstrassCurve SF => V.toAffine.Point)
        (W.map_baseChange (IsScalarTower.toAlgHom K F SF)).symm
        (WeierstrassCurve.Affine.Point.map τ (WeierstrassCurve.Affine.Point.map ι
          (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hV₁ Q))) =
      WeierstrassCurve.Affine.Point.map ιL
        (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hV₂ Q) := by
  subst hV₁
  rcases Q with _ | ⟨x, y, hns⟩
  · change AddEquiv.cast _ (WeierstrassCurve.Affine.Point.map τ (WeierstrassCurve.Affine.Point.map ι
        (AddEquiv.cast _ 0))) = WeierstrassCurve.Affine.Point.map ιL (AddEquiv.cast _ 0)
    simp only [map_zero]
  · rw [addEquiv_cast_some rfl, addEquiv_cast_some hV₂]
    erw [WeierstrassCurve.Affine.Point.map_some (W' := W.toAffine) (f := ι),
      WeierstrassCurve.Affine.Point.map_some (W' := W.toAffine) (f := τ),
      addEquiv_cast_some (W.map_baseChange (IsScalarTower.toAlgHom K F SF)).symm,
      WeierstrassCurve.Affine.Point.map_some (W' := (W⁄F).toAffine) (f := ιL),
      WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hcomm x, hcomm y⟩

private theorem inCanonicalSubgroup_baseChange_mp_step {K F L M : Type u}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    [Algebra K F] [FiniteDimensional K F] [ValuativeExtension K F]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra K M] [Algebra F M] [IsScalarTower K F M] [FiniteDimensional F M]
    [ValuativeExtension K M] [ValuativeExtension F M]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure F)
    (W : WeierstrassCurve K) [W.IsElliptic] (m : ℕ) (P : W.TorsionCoeff m)
    (ι : L →ₐ[K] SeparableClosure K) (φ : L →ₐ[K] M) (ιM : M →ₐ[F] SeparableClosure F)
    (hcomm : ∀ x : L, ιM (φ x) = τ (ι x))
    (q : Lˣ) (hq : @norm L (normalizedNormedField L).toNorm q < 1)
    (C : WeierstrassCurve.VariableChange L) (ζ : Additive (rootsOfUnity m L)) :
    let _ := normalizedNormedField L
    have _ := normalizedNormedField_completeSpace L
    have _ := normalizedNormedField_isUltrametricDist L
    ∀ (hC : C • tateCurveAt q hq = W⁄L),
      W.pointCoeffEquiv (WeierstrassCurve.Affine.Point.map ι
        (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point)
          (by rw [hC, weierstrassCurve_baseChange_self])
          (((tateCurveAt q hq).pointEquivVariableChange L C).symm
            (tateRootsOfUnityHom L q hq m ζ).1))) = (P : W.PointCoeff) →
      InCanonicalSubgroup (W⁄F) m (W.torsionCoeffBaseChange τ m P) := by
  intro _ _ _ hC hPt
  have : CharZero M := charZero_of_injective_algebraMap F M
  let _ := normalizedNormedField M
  have _ := normalizedNormedField_completeSpace M
  have _ := normalizedNormedField_isUltrametricDist M
  have hφ_cont := algHom_continuous φ
  let qM : Mˣ := Units.map ((φ : L →+* M) : L →* M) q
  have hqM : @norm M (normalizedNormedField M).toNorm (qM.1 : M) < 1 :=
    (algHom_norm_lt_one_iff φ q).mpr hq
  let CM : WeierstrassCurve.VariableChange M := C.map (φ : L →+* M)
  let ζM := restrictAdditiveRootsOfUnity (φ : L →+* M) m ζ
  have hEq_map : (tateCurveAt q hq).map (φ : L →+* M) = tateCurveAt qM hqM :=
    tateCurveAt_map_of_continuous (φ : L →+* M) hφ_cont q hq hqM
  have hCM_goal : CM • tateCurveAt qM hqM = (W⁄F)⁄M := by
    rw [← hEq_map, WeierstrassCurve.map_variableChange, hC]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    congr 1; ext r
    simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, φ.commutes,
      ← IsScalarTower.algebraMap_apply K F M]
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ιM, qM, hqM, CM, ζM, hCM_goal, ?_⟩
  let _ : DecidableEq L := Classical.decEq L
  let _ : DecidableEq M := Classical.decEq M
  rcases tateRoots_map_coords_of_continuous (φ : L →+* M) hφ_cont q hq hqM m ζ with
    ⟨hL0, hM0⟩ | ⟨x₁, y₁, h₁, hM₁, hL_some, hM_some⟩
  · have hP0_L : ((tateCurveAt q hq).pointEquivVariableChange L C).symm
        (tateRootsOfUnityHom L q hq m ζ).1 = 0 := by
      rw [hL0, map_zero]
    have hP0_M : ((tateCurveAt qM hqM).pointEquivVariableChange M CM).symm
        (tateRootsOfUnityHom M qM hqM m ζM).1 = 0 := by
      rw [show (tateRootsOfUnityHom M qM hqM m ζM).1 = 0 from hM0, map_zero]
    rw [hP0_L, addEquiv_cast_zero, WeierstrassCurve.Affine.Point.map_zero, map_zero] at hPt
    have hP0 : P = 0 := Subtype.ext hPt.symm
    rw [hP0, map_zero, AddSubgroup.coe_zero, hP0_M, addEquiv_cast_zero]
    change (W⁄F).pointCoeffEquiv
        (WeierstrassCurve.Affine.Point.map ιM WeierstrassCurve.Affine.Point.zero) = 0
    rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero]
  · rcases hPL_pt : ((tateCurveAt q hq).pointEquivVariableChange L C).symm
        (tateRootsOfUnityHom L q hq m ζ).1 with
        _ | ⟨x₀, y₀, h₀⟩
    · have h0 := congrArg ((tateCurveAt q hq).pointEquivVariableChange L C) hPL_pt
      rw [AddEquiv.apply_symm_apply, hL_some, ← WeierstrassCurve.Affine.Point.zero_def,
        map_zero] at h0
      exact absurd h0 (by simp)
    · have h0 := congrArg ((tateCurveAt q hq).pointEquivVariableChange L C) hPL_pt
      rw [AddEquiv.apply_symm_apply, hL_some, WeierstrassCurve.pointEquivVariableChange_some,
        WeierstrassCurve.Affine.Point.some.injEq] at h0
      have hCEq : (C • tateCurveAt q hq).map (φ : L →+* M) = CM • tateCurveAt qM hqM := by
        rw [← WeierstrassCurve.map_variableChange, hEq_map]
      have hns₀' : (C • tateCurveAt q hq).toAffine.Nonsingular x₀ y₀ := by
        rw [← weierstrassCurve_baseChange_self (C • tateCurveAt q hq)]; exact h₀
      have hM₀ : ((CM • tateCurveAt qM hqM)⁄M).toAffine.Nonsingular (φ x₀) (φ y₀) := by
        rw [weierstrassCurve_baseChange_self, ← hCEq]
        exact ((C • tateCurveAt q hq).toAffine.map_nonsingular (φ : L →+* M).injective
          x₀ y₀).mpr hns₀'
      have hPM_some : ((tateCurveAt qM hqM).pointEquivVariableChange M CM).symm
          (tateRootsOfUnityHom M qM hqM m ζM).1 = .some (φ x₀) (φ y₀) hM₀ := by
        obtain ⟨hM_ns', hM_pt⟩ : ∃ hM_ns',
            (tateRootsOfUnityHom M qM hqM m ζM).1 = .some (φ x₁) (φ y₁) hM_ns' := by
          dsimp only [qM, ζM]; exact ⟨hM₁, hM_some⟩
        apply ((tateCurveAt qM hqM).pointEquivVariableChange M CM).injective
        rw [AddEquiv.apply_symm_apply, hM_pt, WeierstrassCurve.pointEquivVariableChange_some,
          WeierstrassCurve.Affine.Point.some.injEq]
        have hx_eq := congrArg (φ : L →+* M) h0.1
        have hy_eq := congrArg (φ : L →+* M) h0.2
        simp only [WeierstrassCurve.VariableChange.baseChange,
          WeierstrassCurve.VariableChange.map_u, WeierstrassCurve.VariableChange.map_r,
          WeierstrassCurve.VariableChange.map_s, WeierstrassCurve.VariableChange.map_t,
          Units.coe_map, MonoidHom.coe_ofClass, map_add, map_mul, map_pow,
          Algebra.algebraMap_self, RingHom.id_apply] at hx_eq hy_eq
        simp only [CM, WeierstrassCurve.VariableChange.baseChange,
          WeierstrassCurve.VariableChange.map_u, WeierstrassCurve.VariableChange.map_r,
          WeierstrassCurve.VariableChange.map_s, WeierstrassCurve.VariableChange.map_t,
          Units.coe_map, MonoidHom.coe_ofClass, Algebra.algebraMap_self, RingHom.id_apply]
        exact ⟨hx_eq, hy_eq⟩
      rw [hPL_pt, addEquiv_cast_some, WeierstrassCurve.Affine.Point.map_some] at hPt
      have hnsW_K : (W⁄(SeparableClosure K)).toAffine.Nonsingular (ι x₀) (ι y₀) := by
        rw [← W.map_baseChange ι]
        exact ((W⁄L).toAffine.map_nonsingular ι.injective x₀ y₀).mpr (by rw [← hC]; exact hns₀')
      have hPt_some := (W.pointCoeffBaseChange_pointCoeffEquiv_some τ hnsW_K).symm.trans
        (by rw [hPt, ← W.coe_torsionCoeffBaseChange τ m P])
      rw [hPM_some, addEquiv_cast_some, WeierstrassCurve.Affine.Point.map_some]
      refine Eq.trans (congrArg (W⁄F).pointCoeffEquiv ?_) hPt_some
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hcomm x₀, hcomm y₀⟩

private theorem inCanonicalSubgroup_baseChange_mp {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Algebra K F] [FiniteDimensional K F]
    [ValuativeExtension K F]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure F)
    (W : WeierstrassCurve K) [W.IsElliptic] (m : ℕ) (P : W.TorsionCoeff m) :
    InCanonicalSubgroup W m P →
      InCanonicalSubgroup (W⁄F) m (W.torsionCoeffBaseChange τ m P) := by
  rintro ⟨L, _, _, _, _, _, _, _, ι, q, hq, C, ζ, hC, hPt⟩
  let b := Module.finBasis K L
  let M : IntermediateField F (SeparableClosure F) :=
    IntermediateField.adjoin F (Set.range fun i => τ (ι (b i)))
  have hM_fin : FiniteDimensional F M :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      ((inferInstance : Algebra.IsAlgebraic F (SeparableClosure F)).isAlgebraic x).isIntegral
  let _ := finiteIntermediateFieldValuativeRel F (SeparableClosure F) M
  let _ := finiteIntermediateFieldTopology F (SeparableClosure F) M
  have := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure F) M
  have : ValuativeExtension F M :=
    finiteIntermediateField_valuativeExtension F (SeparableClosure F) M
  have : ValuativeExtension K M := ValuativeExtension.trans K F M
  have hφ_mem : ∀ x : L, τ (ι x) ∈ M := by
    intro x
    change τ (ι x) ∈ M.toSubalgebra
    rw [← b.sum_repr x, map_sum, map_sum]
    refine Subalgebra.sum_mem M.toSubalgebra fun i _ => by
      rw [Algebra.smul_def, map_mul, map_mul]
      refine M.mul_mem ?_ (IntermediateField.subset_adjoin F _ ⟨i, rfl⟩)
      rw [AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_eq K F (SeparableClosure F)]
      exact IntermediateField.algebraMap_mem M _
  let φ : L →ₐ[K] M :=
    { toFun := fun x => ⟨τ (ι x), hφ_mem x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp)
      commutes' := fun r => Subtype.ext (by
        change τ (ι (algebraMap K L r)) = (algebraMap K M r : SeparableClosure F)
        rw [AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_eq K F M]
        exact IsScalarTower.algebraMap_apply K F (SeparableClosure F) r) }
  exact inCanonicalSubgroup_baseChange_mp_step τ W m P ι φ M.val (fun _ => rfl) q hq C ζ hC hPt

/-- `InCanonicalSubgroup` is invariant under finite field extensions `F / K`. -/
theorem inCanonicalSubgroup_iff_baseChange {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Algebra K F] [FiniteDimensional K F]
    [ValuativeExtension K F]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure F)
    (W : WeierstrassCurve K) [W.IsElliptic] (m : ℕ) (P : W.TorsionCoeff m) :
    InCanonicalSubgroup W m P ↔
      InCanonicalSubgroup (W⁄F) m (W.torsionCoeffBaseChange τ m P) := by
  refine ⟨inCanonicalSubgroup_baseChange_mp F τ W m P, ?_⟩
  let eτ : SeparableClosure K ≃ₐ[K] SeparableClosure F :=
    AlgEquiv.ofBijective τ (algHom_isSepClosed_bijective τ)
  rintro ⟨L, _, _, _, _, _, _, _, ιL, q, hq, C, ζ, hC, hPt⟩
  let _ : Algebra K L := Algebra.compHom L (algebraMap K F)
  have _ : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : FiniteDimensional K L := Module.Finite.trans F L
  have _ : ValuativeExtension K L := ValuativeExtension.trans K F L
  let ι : L →ₐ[K] SeparableClosure K := eτ.symm.toAlgHom.comp (ιL.restrictScalars K)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ι, q, hq, C, ζ, ?_, ?_⟩
  · rw [hC, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq K F L]
    rfl
  · have hWFL_eq : (W⁄F)⁄L = W⁄L := by
      change (W.map (algebraMap K F)).map (algebraMap F L) = W.map (algebraMap K L)
      rw [WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq K F L]
    let tateL := @tateCurveAt L (normalizedNormedField L).toNormedCommRing
      (normalizedNormedField_completeSpace L) (normalizedNormedField_isUltrametricDist L) q hq
    have hC_self : (C • tateL)⁄L = W⁄L :=
      (weierstrassCurve_baseChange_self _).trans (hC.trans hWFL_eq)
    apply W.pointCoeffEquiv.symm.injective
    apply WeierstrassCurve.Affine.Point.map_injective τ
    apply (AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure F) => V.toAffine.Point)
      (W.map_baseChange (IsScalarTower.toAlgHom K F (SeparableClosure F))).symm).injective
    apply (W⁄F).pointCoeffEquiv.injective
    let P₀ := (tateL.pointEquivVariableChange L C).symm
      (@tateRootsOfUnityHom L (normalizedNormedField L) (normalizedNormedField_completeSpace L)
        (normalizedNormedField_isUltrametricDist L) L (normalizedNormedField L)
        (@NormedAlgebra.id L (normalizedNormedField L))
        (normalizedNormedField_completeSpace L) (normalizedNormedField_isUltrametricDist L)
        inferInstance q hq m ζ : (tateL⁄L).toAffine.Point)
    have hRHS_mpr : (W⁄F).pointCoeffEquiv (AddEquiv.cast
          (M := fun V : WeierstrassCurve (SeparableClosure F) => V.toAffine.Point)
          (W.map_baseChange (IsScalarTower.toAlgHom K F (SeparableClosure F))).symm
          (WeierstrassCurve.Affine.Point.map τ (W.pointCoeffEquiv.symm (P : W.PointCoeff)))) =
        (W⁄F).pointCoeffEquiv (WeierstrassCurve.Affine.Point.map ιL
          (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point)
            (by rw [hC, weierstrassCurve_baseChange_self]) P₀)) :=
      (W.pointCoeffBaseChange_pointCoeffEquiv τ _).symm.trans
        (by rw [AddEquiv.apply_symm_apply, ← W.coe_torsionCoeffBaseChange τ m P, ← hPt])
    refine Eq.trans ?_ hRHS_mpr.symm
    rw [AddEquiv.symm_apply_apply]
    congr 1
    have hC_lhs : (C • tateL)⁄L = (W⁄F)⁄L := by rw [weierstrassCurve_baseChange_self, hC]
    exact inCanonicalSubgroup_mpr_cast_aux τ ιL ι
      (fun x => by dsimp [ι]; exact eτ.apply_symm_apply (ιL x)) W hC_self hC_lhs P₀

/-- On a Tate curve `tateCurveAt q hq`, every root of unity `ζ ∈ μ_m(K)` maps to a torsion point
in the canonical subgroup. -/
theorem tateRootsOfUnityHom_inCanonicalSubgroup {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1)
    (m : ℕ) (ζ : Additive (rootsOfUnity m K)) :
    let _ := normalizedNormedField K
    have _ := normalizedNormedField_completeSpace K
    have _ := normalizedNormedField_isUltrametricDist K
    let P_pt : ((tateCurveAt q hq)⁄(SeparableClosure K)).toAffine.Point :=
      WeierstrassCurve.Affine.Point.map (IsScalarTower.toAlgHom K K (SeparableClosure K))
        (tateRootsOfUnityHom K q hq m ζ : ((tateCurveAt q hq)⁄K).toAffine.Point)
    let P_coeff : (tateCurveAt q hq).TorsionCoeff m :=
      ⟨(tateCurveAt q hq).pointCoeffEquiv P_pt, by
        change (m : ℤ) • (tateCurveAt q hq).pointCoeffEquiv P_pt = 0
        rw [← map_zsmul]
        have hz : ((m : ℤ) • (tateRootsOfUnityHom K q hq m ζ :
            ((tateCurveAt q hq)⁄K).toAffine.Point)) = 0 := (tateRootsOfUnityHom K q hq m ζ).prop
        have hz' : (m : ℤ) • P_pt = 0 := by dsimp [P_pt]; rw [← map_zsmul, hz, map_zero]
        rw [hz', map_zero]⟩
    InCanonicalSubgroup (tateCurveAt q hq) m P_coeff := by
  let _ := normalizedNormedField K
  have _ := normalizedNormedField_completeSpace K
  have _ := normalizedNormedField_isUltrametricDist K
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, IsScalarTower.toAlgHom K K (SeparableClosure K),
    q, hq, 1, ζ, by rw [one_smul, weierstrassCurve_baseChange_self], ?_⟩
  congr 1
  rcases hζ : (tateRootsOfUnityHom K q hq m ζ : ((tateCurveAt q hq)⁄K).toAffine.Point) with
      _ | ⟨x, y, hns⟩
  · change WeierstrassCurve.Affine.Point.map _ (AddEquiv.cast _
        (((tateCurveAt q hq).pointEquivVariableChange K 1).symm 0)) =
      WeierstrassCurve.Affine.Point.map _ 0
    rw [map_zero, addEquiv_cast_zero]
  · obtain ⟨_, h1_symm⟩ := pointEquivVariableChange_one_symm_some (tateCurveAt q hq) x y hns
    rw [h1_symm, addEquiv_cast_some]

end CanonicalInvariance

/-! ## Remark 2.2: Coordinates and Canonical Subgroup Cardinality -/

section CanonicalCardinality

private theorem exists_tateUniformization_witness_of_inCanonicalSubgroup
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1) :
    let _ := normalizedNormedField K
    have _ := normalizedNormedField_completeSpace K
    have _ := normalizedNormedField_isUltrametricDist K
    ∀ {m : ℕ} (P : (tateCurveAt q hq).TorsionCoeff m),
      InCanonicalSubgroup (tateCurveAt q hq) m P →
      ∃ (L : Type u) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
        (_ : IsNonarchimedeanLocalField L) (_ : Algebra K L) (_ : FiniteDimensional K L)
        (_ : ValuativeExtension K L) (ιL : L →ₐ[K] SeparableClosure K),
        let _ := normalizedNormedField L
        have _ := normalizedNormedField_completeSpace L
        have _ := normalizedNormedField_isUltrametricDist L
        let qL : Lˣ := Units.map (algebraMap K L : K →* L) q
        ∃ (hqL : @norm L (normalizedNormedField L).toNorm qL < 1)
          (hEq : (tateCurveAt q hq)⁄L = tateCurveAt qL hqL)
          (ζ' : rootsOfUnity m L),
          (tateCurveAt q hq).pointCoeffEquiv
            (WeierstrassCurve.Affine.Point.map ιL
              (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hEq.symm
                (tateUniformization qL hqL (ζ' : Lˣ)))) =
            (P : (tateCurveAt q hq).PointCoeff) := by
  intro nK hCompK hUltraK m P hP
  rcases hP with ⟨L, _, _, _, _, _, _, _, ιL, q', hq', C, ζ, hC, hPt⟩
  let _ := normalizedNormedField L
  have _ := normalizedNormedField_completeSpace L
  have _ := normalizedNormedField_isUltrametricDist L
  let qL : Lˣ := Units.map (algebraMap K L : K →* L) q
  have hqL : @norm L (normalizedNormedField L).toNorm (qL.val : L) < 1 :=
    (algHom_norm_lt_one_iff (Algebra.ofId K L) (q : K)).mpr hq
  have hEq_map : (tateCurveAt q hq)⁄L = tateCurveAt qL hqL :=
    tateCurveAt_map_of_continuous (algebraMap K L) (algHom_continuous (Algebra.ofId K L)) q hq hqL
  have hj_eq : (tateCurveAt q' hq').j = (tateCurveAt qL hqL).j := by
    rw [← variableChange_j_eq_of_smul C hC]; simp only [hEq_map]
  have hq'_eq : q' = qL := (j_tateCurveAt_inj hq' hqL).mp hj_eq
  have htate_eq : tateCurveAt q' hq' = tateCurveAt qL hqL := by
    have haux : ∀ (u₁ u₂ : Lˣ) (hu₁ : @norm L (normalizedNormedField L).toNorm u₁ < 1)
        (hu₂ : @norm L (normalizedNormedField L).toNorm u₂ < 1),
        u₁ = u₂ → tateCurveAt u₁ hu₁ = tateCurveAt u₂ hu₂ := by
      rintro _ _ _ _ rfl; rfl
    exact haux q' qL hq' hqL hq'_eq
  have hC_self : C • tateCurveAt q' hq' = tateCurveAt q' hq' := by
    rw [hC, hEq_map, ← htate_eq]
  have hj0 : (tateCurveAt q' hq').j ≠ 0 :=
    (ne_zero_and_ne_1728_of_one_lt_norm (by
      rw [norm_tateCurveAt_j]; exact (one_lt_inv₀ (norm_pos_iff.mpr q'.ne_zero)).mpr hq')).1
  have hj1728 : (tateCurveAt q' hq').j ≠ 1728 :=
    (ne_zero_and_ne_1728_of_one_lt_norm (by
      rw [norm_tateCurveAt_j]; exact (one_lt_inv₀ (norm_pos_iff.mpr q'.ne_zero)).mpr hq')).2
  have hC_aut := WeierstrassCurve.eq_one_or_eq_negVariableChange_of_smul_eq
    (tateCurveAt q' hq') hj0 hj1728 hC_self
  have hC_map_eq : (C • tateCurveAt q' hq')⁄L = (tateCurveAt q hq)⁄L := by
    rw [hC, weierstrassCurve_baseChange_self]
  have hζ_eq : (tateCurveAt q' hq')⁄L = tateCurveAt qL hqL := by
    rw [htate_eq, weierstrassCurve_baseChange_self]
  have hpt_K : ((tateCurveAt q hq).pointCoeffEquiv.symm (P : (tateCurveAt q hq).PointCoeff)) =
      WeierstrassCurve.Affine.Point.map ιL
        (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hC_map_eq
          (((tateCurveAt q' hq').pointEquivVariableChange L C).symm
            (tateRootsOfUnityHom L q' hq' m ζ : ((tateCurveAt q' hq')⁄L).toAffine.Point))) := by
    rw [← hPt, AddEquiv.symm_apply_apply]
  have hzeta_cast : AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hζ_eq
      (tateRootsOfUnityHom L q' hq' m ζ : ((tateCurveAt q' hq')⁄L).toAffine.Point) =
      tateUniformization qL hqL ((Additive.toMul ζ : rootsOfUnity m L) : Lˣ) := by
    rw [coe_tateRootsOfUnityHom]
    have hcongr : ∀ (u₁ u₂ : Lˣ) (hu₁ : @norm L (normalizedNormedField L).toNorm u₁ < 1)
        (hu₂ : @norm L (normalizedNormedField L).toNorm u₂ < 1) (hu : u₁ = u₂),
        AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point)
          (by subst hu; exact weierstrassCurve_baseChange_self _)
          (tateUnitHom L u₁ hu₁ (.ofMul ((Additive.toMul ζ : rootsOfUnity m L) : Lˣ))) =
        tateUniformization u₂ hu₂ ((Additive.toMul ζ : rootsOfUnity m L) : Lˣ) := by
      rintro _ _ _ _ rfl; exact tateUnitHom_eq_tateUniformization _ _ _
    exact hcongr q' qL hq' hqL hq'_eq
  have h_exists_ζ' : ∃ ζ' : rootsOfUnity m L,
      AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hEq_map
        (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hC_map_eq
          (((tateCurveAt q' hq').pointEquivVariableChange L C).symm
            (tateRootsOfUnityHom L q' hq' m ζ : ((tateCurveAt q' hq')⁄L).toAffine.Point))) =
      tateUniformization qL hqL (ζ' : Lˣ) := by
    set ζ₀ := Additive.toMul ζ
    set R₀ : ((tateCurveAt q' hq')⁄L).toAffine.Point := (tateRootsOfUnityHom L q' hq' m ζ).1
    rcases hC_aut with rfl | rfl
    · refine ⟨ζ₀, ?_⟩
      rw [← hzeta_cast]
      rcases R₀ with _ | ⟨a, b, hab⟩
      · change AddEquiv.cast _ (AddEquiv.cast _
            (((tateCurveAt q' hq').pointEquivVariableChange L 1).symm 0)) = AddEquiv.cast _ 0
        simp only [map_zero]
      · obtain ⟨_, h1_symm⟩ := pointEquivVariableChange_one_symm_some (tateCurveAt q' hq') a b hab
        rw [h1_symm, addEquiv_cast_some, addEquiv_cast_some, addEquiv_cast_some]
    · refine ⟨ζ₀⁻¹, ?_⟩
      have hneg_tate : tateUniformization qL hqL ((ζ₀⁻¹ : rootsOfUnity m L) : Lˣ) =
          -tateUniformization qL hqL (ζ₀ : Lˣ) := by
        rw [← tateUnitHom_eq_tateUniformization qL hqL, ← tateUnitHom_eq_tateUniformization qL hqL]
        change AddEquiv.cast _ (tateUnitHom L qL hqL (.ofMul ((ζ₀⁻¹ : rootsOfUnity m L) : Lˣ))) =
          -AddEquiv.cast _ (tateUnitHom L qL hqL (.ofMul (ζ₀ : Lˣ)))
        have hmul : (Additive.ofMul ((ζ₀⁻¹ : rootsOfUnity m L) : Lˣ)) =
            -(Additive.ofMul (ζ₀ : Lˣ)) := rfl
        rw [hmul, map_neg, map_neg]
      rw [hneg_tate, ← hzeta_cast]
      rw [pointEquivVariableChange_negVariableChange_symm (tateCurveAt q' hq') (L := L) R₀]
      have hneg_cast : (tateCurveAt q' hq')⁄L =
          ((tateCurveAt q' hq').negVariableChange • tateCurveAt q' hq')⁄L :=
        congrArg (·⁄L) (WeierstrassCurve.negVariableChange_smul_self _).symm
      rcases R₀ with _ | ⟨a, b, hab⟩
      · rw [← WeierstrassCurve.Affine.Point.zero_def, neg_zero]
        simp only [addEquiv_cast_zero, neg_zero]
      · rw [WeierstrassCurve.Affine.Point.neg_some, addEquiv_cast_some hζ_eq,
          WeierstrassCurve.Affine.Point.neg_some, addEquiv_cast_some hneg_cast,
          addEquiv_cast_some hC_map_eq, addEquiv_cast_some hEq_map,
          WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨rfl, by rw [htate_eq, weierstrassCurve_baseChange_self]⟩
  obtain ⟨ζ', hζ'⟩ := h_exists_ζ'
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ιL, hqL, hEq_map, ζ', ?_⟩
  apply (tateCurveAt q hq).pointCoeffEquiv.symm.injective
  rw [AddEquiv.symm_apply_apply, hpt_K]
  symm
  congr 1
  apply (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hEq_map).injective
  rw [hζ']
  rcases hT : tateUniformization qL hqL (ζ' : Lˣ) with _ | ⟨a, b, hab⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def, addEquiv_cast_zero, addEquiv_cast_zero]
  · rw [addEquiv_cast_some hEq_map.symm, addEquiv_cast_some hEq_map]

/-- Remark 2.2 (one direction): on `tateCurveAt q hq`, a nonzero `m`-torsion point (`m ≠ 0`) whose
affine coordinates lie in a finite extension `F / K` and satisfy `‖x‖ < 1 ∧ ‖y‖ < 1` does **not**
lie in the canonical subgroup. -/
theorem not_inCanonicalSubgroup_of_norm_lt_one {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Algebra K F] [FiniteDimensional K F] [ValuativeExtension K F]
    (ιF : F →ₐ[K] SeparableClosure K) :
    let _ := normalizedNormedField K
    have _ := normalizedNormedField_completeSpace K
    have _ := normalizedNormedField_isUltrametricDist K
    ∀ {m : ℕ} (_ : m ≠ 0) (P : (tateCurveAt q hq).TorsionCoeff m)
      {xF yF : F} {hns : ((tateCurveAt q hq)⁄(SeparableClosure K)).toAffine.Nonsingular
        (ιF xF) (ιF yF)},
      (tateCurveAt q hq).pointCoeffEquiv.symm (P : (tateCurveAt q hq).PointCoeff) =
        .some (ιF xF) (ιF yF) hns →
      @norm F (normalizedNormedField F).toNorm xF < 1 →
      @norm F (normalizedNormedField F).toNorm yF < 1 →
      ¬ InCanonicalSubgroup (tateCurveAt q hq) m P := by
  intro nK hCompK hUltraK m hm P xF yF hns hP hx hy hcanon
  obtain ⟨L, _, _, _, _, _, _, _, ιL, hqL, hEq_map, ζ', hpt_K_fwd⟩ :=
    exists_tateUniformization_witness_of_inCanonicalSubgroup q hq P hcanon
  let _ := normalizedNormedField L
  have _ := normalizedNormedField_completeSpace L
  have _ := normalizedNormedField_isUltrametricDist L
  let qL : Lˣ := Units.map (algebraMap K L : K →* L) q
  have hpt_K : (tateCurveAt q hq).pointCoeffEquiv.symm (P : (tateCurveAt q hq).PointCoeff) =
      WeierstrassCurve.Affine.Point.map ιL
        (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hEq_map.symm
          (tateUniformization qL hqL (ζ' : Lˣ))) := by
    rw [← hpt_K_fwd, AddEquiv.symm_apply_apply]
  rw [hP] at hpt_K
  rcases hQ_L : tateUniformization qL hqL (ζ' : Lˣ) with _ | ⟨xL, yL, hL⟩
  · rw [hQ_L, ← WeierstrassCurve.Affine.Point.zero_def, addEquiv_cast_zero,
      WeierstrassCurve.Affine.Point.map_zero] at hpt_K
    exact absurd hpt_K (by simp)
  · rw [hQ_L, addEquiv_cast_some hEq_map.symm, WeierstrassCurve.Affine.Point.map_some,
      WeierstrassCurve.Affine.Point.some.injEq] at hpt_K
    obtain ⟨hx_map, hy_map⟩ := hpt_K
    let M : IntermediateField K (SeparableClosure K) := ιL.fieldRange ⊔ ιF.fieldRange
    have hL_fin_rng : FiniteDimensional K ιL.fieldRange :=
      ((AlgEquiv.ofInjectiveField ιL).toLinearEquiv).finiteDimensional
    have hF_fin_rng : FiniteDimensional K ιF.fieldRange :=
      ((AlgEquiv.ofInjectiveField ιF).toLinearEquiv).finiteDimensional
    have hM_fin : FiniteDimensional K M := IntermediateField.finiteDimensional_sup _ _
    let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) M
    let _ := finiteIntermediateFieldTopology K (SeparableClosure K) M
    have _ := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) M
    have _ : ValuativeExtension K M := finiteIntermediateField_valuativeExtension K _ M
    let φL : L →ₐ[K] M := intermediateFieldLift ιL M fun a => (le_sup_left : _ ≤ M) ⟨a, rfl⟩
    let φF : F →ₐ[K] M := intermediateFieldLift ιF M fun a => (le_sup_right : _ ≤ M) ⟨a, rfl⟩
    have hx_eqM : φL xL = φF xF := Subtype.ext hx_map.symm
    have hy_eqM : φL yL = φF yF := Subtype.ext hy_map.symm
    have hxL : @norm L (normalizedNormedField L).toNorm xL < 1 := by
      rw [← algHom_norm_lt_one_iff φL, hx_eqM, algHom_norm_lt_one_iff φF]; exact hx
    have hyL : @norm L (normalizedNormedField L).toNorm yL < 1 := by
      rw [← algHom_norm_lt_one_iff φL, hy_eqM, algHom_norm_lt_one_iff φF]; exact hy
    obtain ⟨hne1, hx_c, hy_c⟩ := (tateUniformization_eq_some_iff qL hqL (ζ' : Lˣ) hL).mp hQ_L
    obtain ⟨u, hu_mk, hqu, hu1⟩ :=
      (norm_tateQuotientCoordinates_fst_lt_one_and_snd_lt_one_iff qL hqL hne1).mp
        ⟨hx_c.symm ▸ hxL, hy_c.symm ▸ hyL⟩
    rcases QuotientGroup.eq.mp hu_mk.symm with ⟨k, hk⟩
    have hu_eq : (u : Lˣ) = ((ζ' : rootsOfUnity m L) : Lˣ) * qL ^ k := by
      simpa [mul_assoc] using (congrArg (((ζ' : rootsOfUnity m L) : Lˣ) * ·) hk).symm
    have hζ_norm : ‖(((ζ' : rootsOfUnity m L) : Lˣ) : L)‖ = 1 :=
      norm_rootsOfUnity_eq_one hm ζ'
    have hu_norm : ‖(u : L)‖ = ‖(qL : L)‖ ^ k := by
      have := congrArg (fun z : Lˣ => @norm L (normalizedNormedField L).toNorm z) hu_eq
      simpa [norm_mul, hζ_norm, one_mul, norm_zpow] using this
    rw [hu_norm] at hqu hu1
    have hq_pos : 0 < ‖(qL : L)‖ := norm_pos_iff.mpr qL.ne_zero
    by_cases hk0 : k ≤ 0
    · linarith [zpow_le_one_of_nonpos_of_lt_one hq_pos hqL hk0]
    · push Not at hk0
      have hk1 : ‖(qL : L)‖ ^ k < 1 := zpow_lt_one_of_pos_of_lt_one hq_pos hqL hk0
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - 1 by omega)
      have hle : ‖(qL : L)‖ ^ k ≤ ‖(qL : L)‖ := by
        rw [show k = (n : ℤ) + 1 by omega, zpow_add₀ hq_pos.ne', zpow_natCast, zpow_one]
        exact mul_le_of_le_one_left hq_pos.le (pow_le_one₀ hq_pos.le hqL.le)
      linarith

private theorem exists_card_three_inCanonicalSubgroup_of_isPrimitiveRoot
    {K L : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [ValuativeExtension K L]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1)
    (ζL : L) (hζL : IsPrimitiveRoot ζL 3) :
    let _ := normalizedNormedField K
    have _ := normalizedNormedField_completeSpace K
    have _ := normalizedNormedField_isUltrametricDist K
    3 ≤ Nat.card { P : (tateCurveAt q hq).TorsionCoeff 3 //
      InCanonicalSubgroup (tateCurveAt q hq) 3 P } := by
  intro nK hCompK hUltraK
  have hCharL := charZero_of_injective_algebraMap K L
  have hcard_add : Nat.card (Additive (rootsOfUnity 3 L)) = 3 := by
    simpa [Nat.card_congr Additive.toMul] using hζL.card_rootsOfUnity
  let ιL : L →ₐ[L] SeparableClosure L := IsScalarTower.toAlgHom L L (SeparableClosure L)
  let _ := normalizedNormedField L
  have _ := normalizedNormedField_completeSpace L
  have _ := normalizedNormedField_isUltrametricDist L
  let qL : Lˣ := Units.map (algebraMap K L : K →* L) q
  have hqL : @norm L (normalizedNormedField L).toNorm (qL.val : L) < 1 :=
    (algHom_norm_lt_one_iff (Algebra.ofId K L) (q : K)).mpr hq
  have hEq : (tateCurveAt q hq)⁄L = tateCurveAt qL hqL :=
    tateCurveAt_map_of_continuous (algebraMap K L) (algHom_continuous (Algebra.ofId K L)) q hq hqL
  have : (tateCurveAt q hq).IsElliptic := isElliptic_tateCurveAt q hq
  have : (tateCurveAt qL hqL).IsElliptic := isElliptic_tateCurveAt qL hqL
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  let e_base := Equiv.ofBijective ((tateCurveAt q hq).torsionCoeffBaseChange τ 3)
    ((tateCurveAt q hq).torsionCoeffBaseChange_bijective 3 (algHom_isSepClosed_bijective τ))
  let e_smul := variableChangeTorsionCoeffEquiv (tateCurveAt qL hqL) ((tateCurveAt q hq)⁄L)
    1 (by rw [one_smul]; exact hEq.symm) 3
  let f₀ : Additive (rootsOfUnity 3 L) → (tateCurveAt qL hqL).TorsionCoeff 3 := fun ξ =>
    ⟨(tateCurveAt qL hqL).pointCoeffEquiv (WeierstrassCurve.Affine.Point.map ιL
        (tateRootsOfUnityHom L qL hqL 3 ξ).1),
      by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul]
        have hz : (3 : ℤ) • (tateRootsOfUnityHom L qL hqL 3 ξ).1 = 0 :=
          (tateRootsOfUnityHom L qL hqL 3 ξ).prop
        have hz_nat : (3 : ℕ) • (tateRootsOfUnityHom L qL hqL 3 ξ).1 = 0 := by
          rw [← natCast_zsmul]; exact hz
        have hz' : (3 : ℕ) • (WeierstrassCurve.Affine.Point.map ιL
            (tateRootsOfUnityHom L qL hqL 3 ξ).1) = 0 := by
          rw [← map_nsmul, hz_nat, map_zero]
        rw [hz', map_zero]⟩
  have hf₀_inj : Function.Injective f₀ := by
    intro ξ₁ ξ₂ hξ
    have hpt := congrArg ((tateCurveAt qL hqL).pointCoeffEquiv.symm ∘ Subtype.val) hξ
    simp only [f₀, Function.comp_apply, AddEquiv.symm_apply_apply] at hpt
    exact tateRootsOfUnityHom_injective L qL hqL 3 (by norm_num)
      (Subtype.ext (WeierstrassCurve.Affine.Point.map_injective ιL hpt))
  let f : Additive (rootsOfUnity 3 L) →
      { P : (tateCurveAt q hq).TorsionCoeff 3 // InCanonicalSubgroup (tateCurveAt q hq) 3 P } :=
    fun ξ => ⟨e_base.symm (e_smul (f₀ ξ)), by
      rw [inCanonicalSubgroup_iff_baseChange L τ (tateCurveAt q hq) 3]
      change InCanonicalSubgroup ((tateCurveAt q hq)⁄L) 3 (e_base (e_base.symm (e_smul (f₀ ξ))))
      rw [e_base.apply_symm_apply,
        ← inCanonicalSubgroup_of_smul (K := L) 1 (by rw [one_smul]; exact hEq.symm) 3 (f₀ ξ)]
      simpa only [ιL] using tateRootsOfUnityHom_inCanonicalSubgroup qL hqL 3 ξ⟩
  have hf_inj : Function.Injective f := fun ξ₁ ξ₂ hξ =>
    hf₀_inj (e_smul.injective (e_base.symm.injective (congrArg Subtype.val hξ)))
  have hcard_tot : Nat.card ((tateCurveAt q hq).TorsionCoeff 3) = 9 := by
    simpa using WeierstrassCurve.natCard_torsionCoeff (tateCurveAt q hq) (m := 3)
      (isUnit_iff_ne_zero.mpr (by norm_num))
  have : Finite ((tateCurveAt q hq).TorsionCoeff 3) :=
    (Nat.card_pos_iff.mp (by omega : 0 < Nat.card ((tateCurveAt q hq).TorsionCoeff 3))).2
  calc
    3 = Nat.card (Additive (rootsOfUnity 3 L)) := hcard_add.symm
    _ ≤ Nat.card { P : (tateCurveAt q hq).TorsionCoeff 3 //
          InCanonicalSubgroup (tateCurveAt q hq) 3 P } :=
      Nat.card_le_card_of_injective f hf_inj

/-- On any Tate curve `tateCurveAt q hq`, at least `3` elements of `3`-torsion lie in the
canonical subgroup. -/
theorem exists_card_three_inCanonicalSubgroup_tateCurveAt {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1) :
    let _ := normalizedNormedField K
    have _ := normalizedNormedField_completeSpace K
    have _ := normalizedNormedField_isUltrametricDist K
    3 ≤ Nat.card { P : (tateCurveAt q hq).TorsionCoeff 3 //
      InCanonicalSubgroup (tateCurveAt q hq) 3 P } := by
  intro nK hCompK hUltraK
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure K) 3
  let L : IntermediateField K (SeparableClosure K) := IntermediateField.adjoin K {ζ}
  have hL_fin : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin fun x hx => by
      have : x = ζ := by simpa using hx
      subst this
      exact (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) L
  let _ := finiteIntermediateFieldTopology K (SeparableClosure K) L
  have _ := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) L
  have _ : ValuativeExtension K L := finiteIntermediateField_valuativeExtension K _ L
  let ζL : L := ⟨ζ, IntermediateField.mem_adjoin_simple_self K ζ⟩
  have hζL : IsPrimitiveRoot ζL 3 :=
    ⟨Subtype.ext hζ.pow_eq_one, fun l hl => hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  exact exists_card_three_inCanonicalSubgroup_of_isPrimitiveRoot q hq ζL hζL

private structure CanonicalTateWitness {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] (m : ℕ) (P : W.TorsionCoeff m) (q : Kˣ) where
  L : Type u
  [fieldL : Field L]
  [valRelL : ValuativeRel L]
  [topL : TopologicalSpace L]
  [localFieldL : IsNonarchimedeanLocalField L]
  [algKL : Algebra K L]
  [finKL : FiniteDimensional K L]
  [valExtKL : ValuativeExtension K L]
  ι : L →ₐ[K] SeparableClosure K
  hqL : let _ := normalizedNormedField L
    @norm L (normalizedNormedField L).toNorm
      ((Units.map (algebraMap K L : K →* L) q : Lˣ).val : L) < 1
  hEq : let _ := normalizedNormedField L
    have _ := normalizedNormedField_completeSpace L
    have _ := normalizedNormedField_isUltrametricDist L
    W⁄L = tateCurveAt (Units.map (algebraMap K L : K →* L) q) hqL
  ζ : rootsOfUnity m L
  hpt :
    let _ := normalizedNormedField L
    have _ := normalizedNormedField_completeSpace L
    have _ := normalizedNormedField_isUltrametricDist L
    W.pointCoeffEquiv (WeierstrassCurve.Affine.Point.map ι
      (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hEq.symm
        (tateUniformization (Units.map (algebraMap K L : K →* L) q) hqL (ζ : Lˣ)))) =
      (P : W.PointCoeff)

private theorem nonempty_canonicalTateWitness {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1) :
    let _ := normalizedNormedField K
    have _ := normalizedNormedField_completeSpace K
    have _ := normalizedNormedField_isUltrametricDist K
    ∀ {m : ℕ} (P : (tateCurveAt q hq).TorsionCoeff m),
      InCanonicalSubgroup (tateCurveAt q hq) m P →
      Nonempty (CanonicalTateWitness (tateCurveAt q hq) m P q) := by
  intro nK hCompK hUltraK m P hP
  have : (tateCurveAt q hq).IsElliptic := isElliptic_tateCurveAt q hq
  obtain ⟨L, _, _, _, _, _, _, _, ι, hqL, hEq, ζ, hpt⟩ :=
    exists_tateUniformization_witness_of_inCanonicalSubgroup q hq P hP
  exact ⟨⟨L, ι, hqL, hEq, ζ, hpt⟩⟩

private theorem point_map_cast_tateUniformization
    {K L M : Type u} [Field K] [Field L] [Field M] [DecidableEq L] [DecidableEq M]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [ValuativeExtension K L]
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M] [Algebra K M]
    [ValuativeExtension K M]
    (W : WeierstrassCurve K) (qL : Lˣ) (qM : Mˣ) (φ : L →ₐ[K] M)
    (hq_eq : Units.map ((φ : L →+* M) : L →* M) qL = qM)
    (ιL : L →ₐ[K] SeparableClosure K) (ιM : M →ₐ[K] SeparableClosure K)
    (hι : ιM.comp φ = ιL) (u : Lˣ) :
    let _ := normalizedNormedField L
    have _ := normalizedNormedField_completeSpace L
    have _ := normalizedNormedField_isUltrametricDist L
    let _ := normalizedNormedField M
    have _ := normalizedNormedField_completeSpace M
    have _ := normalizedNormedField_isUltrametricDist M
    ∀ (hqL : @norm L (normalizedNormedField L).toNorm qL < 1)
      (hqM : @norm M (normalizedNormedField M).toNorm qM < 1)
      (hEqL : W⁄L = tateCurveAt qL hqL)
      (hEqM : W⁄M = tateCurveAt qM hqM),
    WeierstrassCurve.Affine.Point.map ιL
      (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) hEqL.symm
        (tateUniformization qL hqL u)) =
    WeierstrassCurve.Affine.Point.map ιM
      (AddEquiv.cast (M := fun V : WeierstrassCurve M => V.toAffine.Point) hEqM.symm
        (tateUniformization qM hqM (Units.map ((φ : L →+* M) : L →* M) u))) := by
  intro nL hCompL hUltraL nM hCompM hUltraM hqL hqM hEqL hEqM
  subst hq_eq
  rcases tateUniformization_map_ringHom (φ : L →+* M) (algHom_continuous φ)
      qL hqL hqM u with ⟨h0L, h0M⟩ | ⟨xL, yL, hL, hM, hL_eq, hM_eq⟩
  · rw [h0L, addEquiv_cast_zero, map_zero, h0M, addEquiv_cast_zero, map_zero]
  · rw [hL_eq, hM_eq, addEquiv_cast_some hEqL.symm, addEquiv_cast_some hEqM.symm,
      WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨(congrArg (· xL) hι).symm, (congrArg (· yL) hι).symm⟩

private theorem canonicalSubgroup_tateCurveAt_card_le_three {K : Type u} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1) :
    let _ := normalizedNormedField K
    have _ := normalizedNormedField_completeSpace K
    have _ := normalizedNormedField_isUltrametricDist K
    Nat.card { P : (tateCurveAt q hq).TorsionCoeff 3 //
      InCanonicalSubgroup (tateCurveAt q hq) 3 P } ≤ 3 := by
  intro nK hCompK hUltraK
  have : (tateCurveAt q hq).IsElliptic := isElliptic_tateCurveAt q hq
  let wit : ∀ P : { P : (tateCurveAt q hq).TorsionCoeff 3 //
      InCanonicalSubgroup (tateCurveAt q hq) 3 P },
      CanonicalTateWitness (tateCurveAt q hq) 3 P.1 q := fun P =>
    Classical.choice (nonempty_canonicalTateWitness q hq P.1 P.2)
  let g : { P : (tateCurveAt q hq).TorsionCoeff 3 //
      InCanonicalSubgroup (tateCurveAt q hq) 3 P } →
      rootsOfUnity 3 (SeparableClosure K) := fun P =>
    let wP := wit P
    let _ := wP.fieldL
    let _ := wP.algKL
    restrictRootsOfUnity wP.ι.toRingHom 3 wP.ζ
  have hg_inj : Function.Injective g := by
    intro P₁ P₂ hg_eq
    ext : 1
    let w₁ := wit P₁
    let w₂ := wit P₂
    let _ := w₁.fieldL; let _ := w₁.valRelL; let _ := w₁.topL
    let _ := w₁.localFieldL; let _ := w₁.algKL; let _ := w₁.finKL; let _ := w₁.valExtKL
    let _ := w₂.fieldL; let _ := w₂.valRelL; let _ := w₂.topL
    let _ := w₂.localFieldL; let _ := w₂.algKL; let _ := w₂.finKL; let _ := w₂.valExtKL
    let M : IntermediateField K (SeparableClosure K) := w₁.ι.fieldRange ⊔ w₂.ι.fieldRange
    have h1_fin_rng : FiniteDimensional K w₁.ι.fieldRange :=
      ((AlgEquiv.ofInjectiveField w₁.ι).toLinearEquiv).finiteDimensional
    have h2_fin_rng : FiniteDimensional K w₂.ι.fieldRange :=
      ((AlgEquiv.ofInjectiveField w₂.ι).toLinearEquiv).finiteDimensional
    have hM_fin : FiniteDimensional K M := IntermediateField.finiteDimensional_sup _ _
    let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) M
    let _ := finiteIntermediateFieldTopology K (SeparableClosure K) M
    have _ := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) M
    have _ : ValuativeExtension K M := finiteIntermediateField_valuativeExtension K _ M
    let _ := normalizedNormedField w₁.L
    have _ := normalizedNormedField_completeSpace w₁.L
    have _ := normalizedNormedField_isUltrametricDist w₁.L
    let _ := normalizedNormedField w₂.L
    have _ := normalizedNormedField_completeSpace w₂.L
    have _ := normalizedNormedField_isUltrametricDist w₂.L
    let _ := normalizedNormedField M
    have _ := normalizedNormedField_completeSpace M
    have _ := normalizedNormedField_isUltrametricDist M
    let φ₁ : w₁.L →ₐ[K] M := intermediateFieldLift w₁.ι M fun a => (le_sup_left : _ ≤ M) ⟨a, rfl⟩
    let φ₂ : w₂.L →ₐ[K] M := intermediateFieldLift w₂.ι M fun a => (le_sup_right : _ ≤ M) ⟨a, rfl⟩
    let ιM : M →ₐ[K] SeparableClosure K := M.val
    have hι₁ : ιM.comp φ₁ = w₁.ι := by ext a; rfl
    have hι₂ : ιM.comp φ₂ = w₂.ι := by ext a; rfl
    have hζ_val : w₁.ι ((w₁.ζ : w₁.Lˣ) : w₁.L) = w₂.ι ((w₂.ζ : w₂.Lˣ) : w₂.L) := by
      simpa [g, restrictRootsOfUnity] using
        congrArg (fun x : rootsOfUnity 3 (SeparableClosure K) =>
          ((x : (SeparableClosure K)ˣ) : SeparableClosure K)) hg_eq
    have hζ_M : Units.map (φ₁ : w₁.L →* M) (w₁.ζ : w₁.Lˣ) =
        Units.map (φ₂ : w₂.L →* M) (w₂.ζ : w₂.Lˣ) := by
      apply Units.ext
      change (φ₁ : w₁.L →* M) (w₁.ζ : w₁.Lˣ) = (φ₂ : w₂.L →* M) (w₂.ζ : w₂.Lˣ)
      apply ιM.injective
      exact hζ_val
    let q₁ : w₁.Lˣ := Units.map (algebraMap K w₁.L : K →* w₁.L) q
    let q₂ : w₂.Lˣ := Units.map (algebraMap K w₂.L : K →* w₂.L) q
    let qM : Mˣ := Units.map (algebraMap K M : K →* M) q
    have hq₁_eq : Units.map (φ₁ : w₁.L →* M) q₁ = qM :=
      Units.ext (by simp [q₁, qM, φ₁.commutes])
    have hq₂_eq : Units.map (φ₂ : w₂.L →* M) q₂ = qM :=
      Units.ext (by simp [q₂, qM, φ₂.commutes])
    have hqM : @norm M (normalizedNormedField M).toNorm (qM : M) < 1 :=
      (algHom_norm_lt_one_iff (Algebra.ofId K M) q).mpr hq
    have hEqM : (tateCurveAt q hq)⁄M = tateCurveAt qM hqM :=
      tateCurveAt_map_of_continuous (algebraMap K M) (algHom_continuous (Algebra.ofId K M))
        q hq hqM
    have hpt₁ : (tateCurveAt q hq).pointCoeffEquiv (WeierstrassCurve.Affine.Point.map ιM
          (AddEquiv.cast (M := fun V : WeierstrassCurve M => V.toAffine.Point) hEqM.symm
            (tateUniformization qM hqM (Units.map (φ₁ : w₁.L →* M) (w₁.ζ : w₁.Lˣ))))) =
        (P₁.1 : (tateCurveAt q hq).PointCoeff) := by
      rw [← w₁.hpt]
      congr 1
      exact (point_map_cast_tateUniformization (tateCurveAt q hq) q₁ qM φ₁ hq₁_eq
        w₁.ι ιM hι₁ (w₁.ζ : w₁.Lˣ) w₁.hqL hqM w₁.hEq hEqM).symm
    have hpt₂ : (tateCurveAt q hq).pointCoeffEquiv (WeierstrassCurve.Affine.Point.map ιM
          (AddEquiv.cast (M := fun V : WeierstrassCurve M => V.toAffine.Point) hEqM.symm
            (tateUniformization qM hqM (Units.map (φ₂ : w₂.L →* M) (w₂.ζ : w₂.Lˣ))))) =
        (P₂.1 : (tateCurveAt q hq).PointCoeff) := by
      rw [← w₂.hpt]
      congr 1
      exact (point_map_cast_tateUniformization (tateCurveAt q hq) q₂ qM φ₂ hq₂_eq
        w₂.ι ιM hι₂ (w₂.ζ : w₂.Lˣ) w₂.hqL hqM w₂.hEq hEqM).symm
    apply Subtype.ext
    rw [← hpt₁, ← hpt₂, hζ_M]
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure K) 3
  have hcard_roots : Nat.card (rootsOfUnity 3 (SeparableClosure K)) = 3 := hζ₀.card_rootsOfUnity
  have : Finite (rootsOfUnity 3 (SeparableClosure K)) :=
    (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (rootsOfUnity 3 (SeparableClosure K)))).2
  calc
    Nat.card { P : (tateCurveAt q hq).TorsionCoeff 3 // InCanonicalSubgroup (tateCurveAt q hq) 3 P }
        ≤ Nat.card (rootsOfUnity 3 (SeparableClosure K)) :=
      Nat.card_le_card_of_injective g hg_inj
    _ = 3 := hcard_roots

/-- On any Tate curve `tateCurveAt q hq`, the canonical subgroup in `3`-torsion has exact
cardinality `3`. -/
theorem card_inCanonicalSubgroup_tateCurveAt_eq_three {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1) :
    let _ := normalizedNormedField K
    have _ := normalizedNormedField_completeSpace K
    have _ := normalizedNormedField_isUltrametricDist K
    Nat.card { P : (tateCurveAt q hq).TorsionCoeff 3 //
      InCanonicalSubgroup (tateCurveAt q hq) 3 P } = 3 :=
  le_antisymm (canonicalSubgroup_tateCurveAt_card_le_three q hq)
    (exists_card_three_inCanonicalSubgroup_tateCurveAt q hq)

private theorem zero_inCanonicalSubgroup {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1) (m : ℕ) :
    let _ := normalizedNormedField K
    have _ := normalizedNormedField_completeSpace K
    have _ := normalizedNormedField_isUltrametricDist K
    InCanonicalSubgroup (tateCurveAt q hq) m 0 := by
  intro nK hCompK hUltraK
  have : (tateCurveAt q hq).IsElliptic := isElliptic_tateCurveAt q hq
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, IsScalarTower.toAlgHom K K (SeparableClosure K),
    q, hq, 1, 0, by rw [one_smul, weierstrassCurve_baseChange_self], ?_⟩
  simp only [map_zero, ZeroMemClass.coe_zero]

private theorem inCanonicalSubgroup_of_tateUniformization_root
    {K M : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra K M] [FiniteDimensional K M] [ValuativeExtension K M]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1)
    (ιM : M →ₐ[K] SeparableClosure K) :
    let _ := normalizedNormedField K
    have _ := normalizedNormedField_completeSpace K
    have _ := normalizedNormedField_isUltrametricDist K
    let _ := normalizedNormedField M
    have _ := normalizedNormedField_completeSpace M
    have _ := normalizedNormedField_isUltrametricDist M
    let qM : Mˣ := Units.map (algebraMap K M : K →* M) q
    ∀ (hqM : @norm M (normalizedNormedField M).toNorm (qM.val : M) < 1)
      (_hEqM : (tateCurveAt q hq)⁄M = tateCurveAt qM hqM)
      (P : (tateCurveAt q hq).TorsionCoeff 3) (ζM : rootsOfUnity 3 M) (xM yM : M)
      (hns_t : (tateCurveAt qM hqM).toAffine.Nonsingular xM yM)
      (hns_M : ((tateCurveAt q hq)⁄M).toAffine.Nonsingular xM yM),
      tateUniformization qM hqM (ζM : Mˣ) = .some xM yM hns_t →
      (tateCurveAt q hq).pointCoeffEquiv.symm (P : (tateCurveAt q hq).PointCoeff) =
        WeierstrassCurve.Affine.Point.map ιM (.some xM yM hns_M) →
      InCanonicalSubgroup (tateCurveAt q hq) 3 P := by
  intro nK hCompK hUltraK nM hCompM hUltraM qM hqM hEqM P ζM xM yM hns_t hns_M htu hpt
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ιM, qM, hqM, 1, Additive.ofMul ζM,
    by rw [one_smul]; exact hEqM.symm, ?_⟩
  apply (tateCurveAt q hq).pointCoeffEquiv.symm.injective
  rw [AddEquiv.symm_apply_apply, hpt]
  have hroot_eq : AddEquiv.cast (M := fun V : WeierstrassCurve M => V.toAffine.Point)
      (weierstrassCurve_baseChange_self (tateCurveAt qM hqM))
      (tateRootsOfUnityHom M qM hqM 3 (Additive.ofMul ζM)).1 = .some xM yM hns_t := by
    rw [coe_tateRootsOfUnityHom, tateUnitHom_eq_tateUniformization]; exact htu
  rcases hR : (tateRootsOfUnityHom M qM hqM 3 (Additive.ofMul ζM)).1 with _ | ⟨a, b, hab⟩
  · rw [hR, ← WeierstrassCurve.Affine.Point.zero_def, map_zero] at hroot_eq
    exact absurd hroot_eq (by simp)
  · rw [hR, addEquiv_cast_some, WeierstrassCurve.Affine.Point.some.injEq] at hroot_eq
    obtain ⟨rfl, rfl⟩ := hroot_eq
    obtain ⟨_, h1_symm⟩ := pointEquivVariableChange_one_symm_some (tateCurveAt qM hqM) a b hab
    rw [h1_symm, addEquiv_cast_some]

/-- Splits `u^3 = 1` in `Mˣ / zpowers qM` into a representative `v : Mˣ` with `v^3 = qM^s` and
`0 ≤ s < 3`, satisfying `qM < v < 1` in norm whenever `s ≠ 0`. -/
private theorem exists_rep_cubed_eq_pow_of_tateUniformization_torsion
    {M : Type*} [NormedField M] (qM : Mˣ) (hqM : ‖(qM : M)‖ < 1)
    {u : Mˣ ⧸ Subgroup.zpowers qM} (hu3 : u ^ 3 = 1) :
    ∃ (u₀ : Mˣ) (v : Mˣ) (s : ℤ),
      (u₀ : Mˣ ⧸ Subgroup.zpowers qM) = u ∧
      (v : Mˣ ⧸ Subgroup.zpowers qM) = (u₀ : Mˣ ⧸ Subgroup.zpowers qM) ∧
      0 ≤ s ∧ s < 3 ∧ v ^ 3 = qM ^ s ∧
      (s ≠ 0 → ‖(qM : M)‖ < ‖(v : M)‖ ∧ ‖(v : M)‖ < 1) := by
  obtain ⟨u₀, rfl⟩ := QuotientGroup.mk_surjective u
  have hu₀_mem : u₀ ^ 3 ∈ Subgroup.zpowers qM := by
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk (u₀ ^ 3) : Mˣ ⧸ Subgroup.zpowers qM) = 1
    rw [QuotientGroup.mk_pow]
    exact hu3
  rcases hu₀_mem with ⟨k, hk⟩
  let r : ℤ := k / 3
  let s : ℤ := k % 3
  have hks : k = 3 * r + s := by dsimp [r, s]; omega
  have hs_ge : 0 ≤ s := Int.emod_nonneg k (by norm_num)
  have hs_lt : s < 3 := Int.emod_lt_of_pos k (by norm_num)
  let v : Mˣ := u₀ * qM ^ (-r)
  have hv_mk : (v : Mˣ ⧸ Subgroup.zpowers qM) = (u₀ : Mˣ ⧸ Subgroup.zpowers qM) := by
    symm; rw [QuotientGroup.eq]; exact ⟨-r, by simp [v]⟩
  have hv3 : v ^ 3 = qM ^ s := by
    have h1 : v ^ 3 = u₀ ^ 3 * qM ^ (-(3 * r)) := by
      dsimp [v]; rw [mul_pow, ← zpow_natCast (qM ^ (-r)) 3, ← zpow_mul]; congr 2; ring
    rw [h1, ← hk, ← zpow_add, hks]; congr 1; omega
  refine ⟨u₀, v, s, rfl, hv_mk, hs_ge, hs_lt, hv3, fun hs0 => ?_⟩
  have hqM_pos : 0 < ‖(qM : M)‖ := norm_pos_iff.mpr qM.ne_zero
  have hv_norm_cubed : ‖(v : M)‖ ^ 3 = ‖(qM : M)‖ ^ s := by
    simpa [norm_pow, norm_zpow] using congrArg (fun z : Mˣ => ‖(z : M)‖) hv3
  have hqM_cubed_lt : ‖(qM : M)‖ ^ 3 < ‖(v : M)‖ ^ 3 := by
    rw [hv_norm_cubed, ← zpow_natCast ‖(qM : M)‖ 3]
    exact zpow_lt_zpow_right_of_lt_one₀ hqM_pos hqM hs_lt
  have hv_cubed_lt_one : ‖(v : M)‖ ^ 3 < 1 := by
    rw [hv_norm_cubed]
    exact zpow_lt_one_of_pos_of_lt_one hqM_pos hqM (by omega)
  refine ⟨(pow_lt_pow_iff_left₀ hqM_pos.le (norm_nonneg _) (by norm_num : 3 ≠ 0)).mp hqM_cubed_lt,
    ?_⟩
  rw [← one_pow 3] at hv_cubed_lt_one
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) zero_le_one (by norm_num : 3 ≠ 0)).mp
    hv_cubed_lt_one

/-- Remark 2.2 (converse on `3`-torsion): on `tateCurveAt q hq`, every `3`-torsion point outside
the canonical subgroup admits affine coordinates `(xM, yM)` in a finite intermediate field `M / K`
(contained in `SeparableClosure K`) satisfying `‖xM‖ < 1 ∧ ‖yM‖ < 1`. -/
theorem tateCurveAt_three_torsion_node_of_not_inCanonicalSubgroup
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1) :
    let _ := normalizedNormedField K
    have _ := normalizedNormedField_completeSpace K
    have _ := normalizedNormedField_isUltrametricDist K
    ∀ (P : (tateCurveAt q hq).TorsionCoeff 3),
      ¬ InCanonicalSubgroup (tateCurveAt q hq) 3 P →
      ∃ (M : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K M),
        let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) M
        let _ := finiteIntermediateFieldTopology K (SeparableClosure K) M
        have _ := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) M
        let _ := normalizedNormedField M
        ∃ (xM yM : M)
          (hns : ((tateCurveAt q hq)⁄(SeparableClosure K)).toAffine.Nonsingular
            (algebraMap M (SeparableClosure K) xM) (algebraMap M (SeparableClosure K) yM)),
          (tateCurveAt q hq).pointCoeffEquiv.symm (P : (tateCurveAt q hq).PointCoeff) =
              .some (algebraMap M (SeparableClosure K) xM)
                (algebraMap M (SeparableClosure K) yM) hns ∧
          @norm M (normalizedNormedField M).toNorm xM < 1 ∧
          @norm M (normalizedNormedField M).toNorm yM < 1 := by
  intro nK hCompK hUltraK P hP
  have hPne0 : P ≠ 0 := by intro h0; subst h0; exact hP (zero_inCanonicalSubgroup q hq 3)
  rcases hpt : (tateCurveAt q hq).pointCoeffEquiv.symm (P : (tateCurveAt q hq).PointCoeff) with
      _ | ⟨xS, yS, hnsS⟩
  · exfalso; apply hPne0; ext : 1
    apply (tateCurveAt q hq).pointCoeffEquiv.symm.injective
    rw [hpt, ZeroMemClass.coe_zero, map_zero, ← WeierstrassCurve.Affine.Point.zero_def]
  · let M : IntermediateField K (SeparableClosure K) := IntermediateField.adjoin K {xS, yS}
    have hM_fin : FiniteDimensional K M :=
      IntermediateField.finiteDimensional_adjoin fun z hz => by
        rcases (by simpa using hz : z = xS ∨ z = yS) with rfl | rfl <;>
          exact (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
    let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) M
    let _ := finiteIntermediateFieldTopology K (SeparableClosure K) M
    have _ := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) M
    have _ := charZero_of_injective_algebraMap K M
    have _ : ValuativeExtension K M := finiteIntermediateField_valuativeExtension K _ M
    let _ := normalizedNormedField M
    have _ := normalizedNormedField_completeSpace M
    have _ := normalizedNormedField_isUltrametricDist M
    let xM : M := ⟨xS, IntermediateField.subset_adjoin K {xS, yS} (by simp)⟩
    let yM : M := ⟨yS, IntermediateField.subset_adjoin K {xS, yS} (by simp)⟩
    have hxM_val : algebraMap M (SeparableClosure K) xM = xS := rfl
    have hyM_val : algebraMap M (SeparableClosure K) yM = yS := rfl
    have hnsS' : ((tateCurveAt q hq)⁄(SeparableClosure K)).toAffine.Nonsingular
        (algebraMap M (SeparableClosure K) xM) (algebraMap M (SeparableClosure K) yM) := by
      simpa only [hxM_val, hyM_val] using hnsS
    let qM : Mˣ := Units.map (algebraMap K M : K →* M) q
    have hqM : @norm M (normalizedNormedField M).toNorm (qM.val : M) < 1 :=
      (algHom_norm_lt_one_iff (Algebra.ofId K M) (q : K)).mpr hq
    have hEqM : (tateCurveAt q hq)⁄M = tateCurveAt qM hqM :=
      tateCurveAt_map_of_continuous (algebraMap K M) (algHom_continuous (Algebra.ofId K M))
        q hq hqM
    have hnsM : ((tateCurveAt q hq)⁄M).toAffine.Nonsingular xM yM :=
      (((tateCurveAt q hq).toAffine).baseChange_nonsingular M.val.injective xM yM).mp hnsS'
    let ptM_base : ((tateCurveAt q hq)⁄M).toAffine.Point := .some xM yM hnsM
    let ptM : (tateCurveAt qM hqM).toAffine.Point :=
      AddEquiv.cast (M := fun V : WeierstrassCurve M => V.toAffine.Point) hEqM ptM_base
    have hptM_some : ptM = .some xM yM (by rw [← hEqM]; exact hnsM) := by
      simp only [ptM, ptM_base, addEquiv_cast_some hEqM]
    have hmap_pt : WeierstrassCurve.Affine.Point.map M.val ptM_base =
        (tateCurveAt q hq).pointCoeffEquiv.symm (P : (tateCurveAt q hq).PointCoeff) := by
      rw [hpt, WeierstrassCurve.Affine.Point.map_some]; rfl
    have htor_pt : (3 : ℕ) • ((tateCurveAt q hq).pointCoeffEquiv.symm
        (P : (tateCurveAt q hq).PointCoeff)) = 0 := by
      have h3n : (3 : ℕ) • (P : (tateCurveAt q hq).PointCoeff) = 0 :=
        AddSubgroup.torsionBy.nsmul_iff.mp P.prop
      rw [← map_nsmul, h3n, map_zero]
    have htor_ptM : (3 : ℕ) • ptM = 0 := by
      have htor_base : (3 : ℕ) • ptM_base = 0 := by
        apply WeierstrassCurve.Affine.Point.map_injective M.val
        rw [map_nsmul, map_zero, hmap_pt, htor_pt]
      dsimp only [ptM]; rw [← map_nsmul, htor_base, map_zero]
    obtain ⟨u, hu⟩ := tateUniformization_surjective qM hqM ptM
    have hu_ne1 : u ≠ 1 := by
      rintro rfl; rw [tateUniformization_one, hptM_some] at hu; exact absurd hu (by simp)
    have hu3 : u ^ 3 = 1 := by
      have hhom : tateUniformizationHom qM hqM ((3 : ℕ) • Additive.ofMul u) =
          tateUniformizationHom qM hqM 0 := by
        rw [map_nsmul, map_zero, tateUniformizationHom_apply]
        change (3 : ℕ) • tateUniformization qM hqM u = 0; rw [hu, htor_ptM]
      have h1 : Additive.toMul ((3 : ℕ) • Additive.ofMul u) = 1 := by
        rw [tateUniformizationHom_injective qM hqM hhom, toMul_zero]
      rwa [toMul_nsmul] at h1
    obtain ⟨u₀, v, s, hu_eq, hv_mk, _, _, hv3, hv_norms⟩ :=
      exists_rep_cubed_eq_pow_of_tateUniformization_torsion qM hqM hu3
    by_cases hs0 : s = 0
    · exfalso; apply hP
      rw [hs0, zpow_zero] at hv3
      let ζM : rootsOfUnity 3 M := ⟨v, by rw [mem_rootsOfUnity]; exact hv3⟩
      refine inCanonicalSubgroup_of_tateUniformization_root q hq M.val hqM hEqM P ζM xM yM
        (by rw [← hEqM]; exact hnsM) hnsM ?_ hmap_pt.symm
      change tateUniformization qM hqM (v : Mˣ) = _
      rw [hv_mk, hu_eq, hu, hptM_some]
    · obtain ⟨hq_lt_v, hv_lt_one⟩ := hv_norms hs0
      have hv_mk' : (v : Mˣ ⧸ Subgroup.zpowers qM) = u := hv_mk.trans hu_eq
      have hstr := (norm_tateQuotientCoordinates_fst_lt_one_and_snd_lt_one_iff qM hqM hu_ne1).mpr
        ⟨v, hv_mk', hq_lt_v, hv_lt_one⟩
      have hcoords := (tateUniformization_eq_some_iff qM hqM u
        (by rw [← hEqM]; exact hnsM)).mp (hu.trans hptM_some)
      obtain ⟨-, hx_c, hy_c⟩ := hcoords
      refine ⟨M, hM_fin, xM, yM, hnsS', ?_, ?_, ?_⟩
      · simp only [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hxM_val.symm, hyM_val.symm⟩
      · simpa only [← hx_c] using hstr.1
      · simpa only [← hy_c] using hstr.2

/-- For any elliptic curve `E / K` without potential good reduction, the canonical subgroup in
`E[3]` has exact cardinality `3`. -/
theorem card_inCanonicalSubgroup_eq_three_of_not_hasPotentialGoodReduction
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (E : WeierstrassCurve K) [E.IsElliptic] (hE : ¬ E.HasPotentialGoodReduction 𝒪[K]) :
    Nat.card { P : E.TorsionCoeff 3 // InCanonicalSubgroup E 3 P } = 3 := by
  let _ := normalizedNormedField K
  have _ := normalizedNormedField_completeSpace K
  have _ := normalizedNormedField_isUltrametricDist K
  obtain ⟨F, _, q, hq, C, -, hC⟩ :=
    exists_finiteIntermediateField_tateCurve_iso_of_not_hasPotentialGoodReduction E hE
  let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) F
  let _ := finiteIntermediateFieldTopology K (SeparableClosure K) F
  have _ := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) F
  have _ : ValuativeExtension K F := finiteIntermediateField_valuativeExtension K _ F
  let _ := normalizedNormedField F
  have _ := normalizedNormedField_completeSpace F
  have _ := normalizedNormedField_isUltrametricDist F
  have _ := charZero_of_injective_algebraMap K F
  have : (tateCurveAt q hq).IsElliptic := isElliptic_tateCurveAt q hq
  let τ : SeparableClosure K →ₐ[K] SeparableClosure F := IsSepClosed.lift
  let e_base : E.TorsionCoeff 3 ≃ (E⁄F).TorsionCoeff 3 :=
    Equiv.ofBijective (E.torsionCoeffBaseChange τ 3)
      (E.torsionCoeffBaseChange_bijective 3 (algHom_isSepClosed_bijective τ))
  let e_smul : (tateCurveAt q hq).TorsionCoeff 3 ≃+ (E⁄F).TorsionCoeff 3 :=
    variableChangeTorsionCoeffEquiv (tateCurveAt q hq) (E⁄F) C hC 3
  let e : { Q : (tateCurveAt q hq).TorsionCoeff 3 //
      InCanonicalSubgroup (tateCurveAt q hq) 3 Q } ≃
      { P : E.TorsionCoeff 3 // InCanonicalSubgroup E 3 P } :=
    { toFun := fun Q => ⟨e_base.symm (e_smul Q.1), by
        rw [inCanonicalSubgroup_iff_baseChange F τ E 3]
        change InCanonicalSubgroup (E⁄F) 3 (e_base (e_base.symm (e_smul Q.1)))
        rw [e_base.apply_symm_apply, ← inCanonicalSubgroup_of_smul C hC 3 Q.1]
        exact Q.2⟩
      invFun := fun P => ⟨e_smul.symm (e_base P.1), by
        rw [inCanonicalSubgroup_of_smul C hC 3]
        change InCanonicalSubgroup (E⁄F) 3 (e_smul (e_smul.symm (e_base P.1)))
        rw [e_smul.apply_symm_apply]
        change InCanonicalSubgroup (E⁄F) 3 (E.torsionCoeffBaseChange τ 3 P.1)
        rw [← inCanonicalSubgroup_iff_baseChange F τ E 3 P.1]
        exact P.2⟩
      left_inv := fun Q => Subtype.ext (by simp [e_base, e_smul])
      right_inv := fun P => Subtype.ext (by simp [e_base, e_smul]) }
  rw [← Nat.card_congr e]
  exact card_inCanonicalSubgroup_tateCurveAt_eq_three q hq

end CanonicalCardinality

end SelmerCompanions

end
