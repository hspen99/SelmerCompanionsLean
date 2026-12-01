module

public import SelmerCompanions.Tate.Uniformization

import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.LocalDiscriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Valuation
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.DoubleRoot
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Terminal
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.NumberTheory.LocalField.GaloisAction
import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.NumberTheory.LocalField.RamificationIndex
import TauCeti.NumberTheory.LocalField.Unramified.Criterion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Non-Forbidden Kodaira Symbols Outside Potential Good Reduction

Proves `not_isForbiddenKodaira_of_not_hasPotentialGoodReduction`: over a local field `K` of
characteristic zero, any elliptic curve without potential good reduction has non-forbidden Kodaira
reduction symbol (`I n` or `I* n`).
-/

public section

noncomputable section

universe u

open TauCeti
open scoped TauCeti WeierstrassCurve Classical Polynomial ValuativeRel

namespace SelmerCompanions

section KodairaNonGood

/-- Shared helper: if a curve `W` is minimal-model isomorphic via `D • X = W.minimal 𝒪[K]` to a
minimal elliptic curve `X` having unit `c₄` and non-unit `Δ`, then `W.minimal 𝒪[K]` has
multiplicative reduction and `W` has non-forbidden Kodaira symbol. -/
private theorem not_isForbiddenKodaira_of_isMinimal_smul_multiplicative
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (W X : WeierstrassCurve K) [W.IsElliptic] [X.IsMinimal 𝒪[K]] [X.IsElliptic]
    (D : WeierstrassCurve.VariableChange K) (hD : D • X = W.minimal 𝒪[K])
    (hΔ_X : ¬ IsUnit (X.integralModel 𝒪[K]).Δ) (hc4_X : IsUnit (X.integralModel 𝒪[K]).c₄) :
    ¬ IsForbiddenKodaira (W.reductionSymbol 𝒪[K]) := by
  have hmult_W : (W.minimal 𝒪[K]).HasMultiplicativeReduction 𝒪[K] := by
    have hΔ_W : ¬ IsUnit ((W.minimal 𝒪[K]).integralModel 𝒪[K]).Δ := by
      intro huΔ
      have hv1 : IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal 𝒪[K]) (W.minimal 𝒪[K]).Δ = 1 := by
        rw [← WeierstrassCurve.integralModel_Δ_eq 𝒪[K], ← isUnit_integer_iff_valuation_eq_one]
        exact huΔ
      rw [WeierstrassCurve.valuation_Δ_eq_of_isMinimal_smul 𝒪[K] D hD] at hv1
      apply hΔ_X
      rw [isUnit_integer_iff_valuation_eq_one, WeierstrassCurve.integralModel_Δ_eq 𝒪[K]]
      exact hv1
    have hc4_W : IsUnit ((W.minimal 𝒪[K]).integralModel 𝒪[K]).c₄ := by
      rw [isUnit_integer_iff_valuation_eq_one, WeierstrassCurve.integralModel_c₄_eq,
        WeierstrassCurve.valuation_c₄_eq_of_isMinimal_smul 𝒪[K] D hD,
        ← WeierstrassCurve.integralModel_c₄_eq 𝒪[K] X, ← isUnit_integer_iff_valuation_eq_one]
      exact hc4_X
    exact hasMultiplicativeReduction_of_isMinimal_of_isUnit_c₄_of_not_isUnit_Δ _ hΔ_W hc4_W
  obtain ⟨n, hn⟩ := (WeierstrassCurve.exists_reductionSymbol_eq_I_add_one_iff W).mpr hmult_W
  rw [hn]; simp [IsForbiddenKodaira]

/-- An element `b : 𝒪[L]` generating `𝒪[L]` over `𝒪[K]` in a quadratic extension is not in `K`. -/
private theorem notMem_range_algebraMap_of_adjoin_eq_top {K L : Type*}
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L] [ValuativeExtension K L] [Algebra.IsQuadraticExtension K L]
    {b : 𝒪[L]} (hgen : Algebra.adjoin 𝒪[K] {b} = ⊤) :
    (b : L) ∉ Set.range (algebraMap K L) := by
  rintro ⟨c, hc⟩
  have hc_mem : c ∈ 𝒪[K] := mem_integer_of_algebraMap_mem (L := L) (by rw [hc]; exact b.2)
  have hb_range : b ∈ (⊥ : Subalgebra 𝒪[K] 𝒪[L]) :=
    ⟨⟨c, hc_mem⟩, Subtype.ext (by change algebraMap K L c = (b : L); exact hc)⟩
  have htop : Algebra.adjoin 𝒪[K] {b} ≤ (⊥ : Subalgebra 𝒪[K] 𝒪[L]) := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]; exact hb_range
  have hsub : ∀ x : 𝒪[L], x ∈ Set.range (algebraMap 𝒪[K] 𝒪[L]) := fun x =>
    htop (by rw [hgen]; trivial)
  obtain ⟨θ, hθ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap K L
  rcases le_or_gt (ValuativeRel.valuation L θ) 1 with hle | hlt
  · obtain ⟨⟨c₀, _⟩, hc₀⟩ := hsub ⟨θ, (Valuation.mem_integer_iff _ _).mpr hle⟩
    exact hθ ⟨c₀, congrArg (fun z : 𝒪[L] => (z : L)) hc₀⟩
  · have hθinv : θ⁻¹ ∈ 𝒪[L] := by
      rw [Valuation.mem_integer_iff, map_inv₀]; exact inv_le_one_of_one_le₀ hlt.le
    obtain ⟨⟨c₀, _⟩, hc₀⟩ := hsub ⟨θ⁻¹, hθinv⟩
    have hc₀' : algebraMap K L c₀ = θ⁻¹ := congrArg (fun z : 𝒪[L] => (z : L)) hc₀
    exact hθ ⟨c₀⁻¹, by rw [map_inv₀, hc₀', inv_inv]⟩

/-- The quadratic characteristic polynomial of `x : L \ K` over `K` has no roots in `K`. -/
private theorem not_isRoot_charpoly_of_notMem_range {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Algebra.IsQuadraticExtension K L]
    {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) {x : L} (hx : x ∉ Set.range (algebraMap K L)) :
    ∀ c : K, ¬ (Polynomial.X ^ 2 - Polynomial.C (Algebra.trace K L x) * Polynomial.X +
      Polynomial.C (Algebra.norm K x)).IsRoot c := by
  intro c hc
  rw [Polynomial.IsRoot.def] at hc
  have hfactor : ((Polynomial.X ^ 2 - Polynomial.C (Algebra.trace K L x) * Polynomial.X +
      Polynomial.C (Algebra.norm K x)).map (algebraMap K L)).eval (algebraMap K L c) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, hc, map_zero]
  have hquad : (Polynomial.X ^ 2 - Polynomial.C (Algebra.trace K L x) * Polynomial.X +
      Polynomial.C (Algebra.norm K x)).map (algebraMap K L) =
      (Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C (σ x)) := by
    have htr : algebraMap K L (Algebra.trace K L x) = x + σ x :=
      Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K L hσ x
    have hnm : algebraMap K L (Algebra.norm K x) = x * σ x :=
      Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul K L hσ x
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, htr, hnm, map_add, map_mul]
    ring
  rw [hquad, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero,
    sub_eq_zero] at hfactor
  rcases hfactor with hcb | hcσb
  · exact hx ⟨c, hcb⟩
  · have : algebraMap K L (Algebra.trace K L x - c) = x := by
      rw [map_sub, Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K L hσ x, ← hcσb]
      ring
    exact hx ⟨Algebra.trace K L x - c, this⟩

/-- From a unit derivative of `minpoly 𝒪[K] b` with quadratic base-change `X² - t₀ X + c`, deduce
`2 * b - t₀` is a unit in `𝒪[L]`. -/
private theorem isUnit_two_mul_sub_of_isUnit_aeval_derivative_minpoly {K L : Type*}
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L] [ValuativeExtension K L]
    {b : 𝒪[L]} {t₀ : 𝒪[K]} (c : K)
    (hq_map_eq : (minpoly 𝒪[K] b).map (algebraMap 𝒪[K] K) =
      Polynomial.X ^ 2 - Polynomial.C (t₀ : K) * Polynomial.X + Polynomial.C c)
    (hderiv : IsUnit (Polynomial.aeval b (Polynomial.derivative (minpoly 𝒪[K] b)))) :
    IsUnit (⟨2 * (b : L) - algebraMap K L (t₀ : K),
      sub_mem (mul_mem (by norm_num) b.2) (algebraMap 𝒪[K] 𝒪[L] t₀).2⟩ : 𝒪[L]) := by
  have hEq_b : (⟨2 * (b : L) - algebraMap K L (t₀ : K),
      sub_mem (mul_mem (by norm_num) b.2) (algebraMap 𝒪[K] 𝒪[L] t₀).2⟩ : 𝒪[L]) =
      Polynomial.aeval b (Polynomial.derivative (minpoly 𝒪[K] b)) := by
    apply Subtype.ext
    change 2 * (b : L) - algebraMap K L (t₀ : K) =
      algebraMap 𝒪[L] L (Polynomial.aeval b (Polynomial.derivative (minpoly 𝒪[K] b)))
    have h1 : algebraMap 𝒪[L] L (Polynomial.aeval b (Polynomial.derivative (minpoly 𝒪[K] b))) =
        Polynomial.aeval (b : L)
          (Polynomial.derivative ((minpoly 𝒪[K] b).map (algebraMap 𝒪[K] K))) := by
      rw [Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.aeval_def,
        Polynomial.hom_eval₂]
      have hcomp : (algebraMap 𝒪[L] L).comp (algebraMap 𝒪[K] 𝒪[L]) =
          (algebraMap K L).comp (algebraMap 𝒪[K] K) := by
        ext x
        exact (IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[L] L x).symm.trans
          (IsScalarTower.algebraMap_apply 𝒪[K] K L x)
      rw [hcomp, ← Polynomial.eval₂_map]; rfl
    rw [h1, hq_map_eq]
    have hder : Polynomial.derivative
        (Polynomial.X ^ 2 - Polynomial.C (t₀ : K) * Polynomial.X + Polynomial.C c) =
        2 * Polynomial.X - Polynomial.C (t₀ : K) := by
      simp only [map_add, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul_X,
        Polynomial.derivative_C, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, add_zero]
      rw [map_ofNat (Polynomial.C : K →+* K[X]) 2]
    rw [hder, map_sub, map_mul, map_ofNat, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [hEq_b]; exact hderiv

/-- An element of `𝒪[K]` whose image in `𝒪[L]` is a unit is already a unit in `𝒪[K]`. -/
private theorem isUnit_of_isUnit_algebraMap_integer {K L : Type*}
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L] [ValuativeExtension K L]
    {d : 𝒪[K]} (hd : IsUnit (algebraMap 𝒪[K] 𝒪[L] d)) : IsUnit d := by
  obtain ⟨uL, huL⟩ := hd
  have hinvK : (d : K)⁻¹ ∈ 𝒪[K] := by
    refine mem_integer_of_algebraMap_mem (L := L) ?_
    rw [map_inv₀]
    have huL_val : algebraMap K L (d : K) = (uL : L) := by
      have h := congrArg ((↑) : 𝒪[L] → L) huL
      change (uL : L) = algebraMap 𝒪[L] L (algebraMap 𝒪[K] 𝒪[L] d) at h
      rw [← IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[L] L,
        IsScalarTower.algebraMap_apply 𝒪[K] K L] at h
      exact h.symm
    rw [huL_val]
    have hinv_eq : ((uL : 𝒪[L]) : L)⁻¹ = (((uL⁻¹ : 𝒪[L]ˣ) : 𝒪[L]) : L) := by
      apply inv_eq_of_mul_eq_one_right
      exact_mod_cast uL.mul_inv
    rw [hinv_eq]
    exact ((uL⁻¹ : 𝒪[L]ˣ) : 𝒪[L]).2
  have hne0 : (d : K) ≠ 0 := by
    intro h0
    have := congrArg (algebraMap 𝒪[K] 𝒪[L]) (Subtype.ext h0 : d = 0)
    rw [map_zero, ← huL] at this
    exact Units.ne_zero uL this
  exact isUnit_iff_exists_inv.mpr ⟨⟨(d : K)⁻¹, hinvK⟩, Subtype.ext (mul_inv_cancel₀ hne0)⟩

/-- Unramified quadratic witness: an integral primitive element `b : 𝒪[L]` not in `K` whose trace
and norm lie in `𝒪[K]` with unit quadratic discriminant. -/
private theorem exists_unit_discrim_twist_of_isUnramified
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
    (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1) (hu : IsUnramified K L) :
    ∃ (b : 𝒪[L]) (t₀ n₀ : 𝒪[K]),
      (b : L) ∉ Set.range (algebraMap K L) ∧
      (t₀ : K) = Algebra.trace K L (b : L) ∧
      (n₀ : K) = Algebra.norm K (b : L) ∧
      IsUnit (t₀ ^ 2 - 4 * n₀) := by
  obtain ⟨b, hgen, hderiv⟩ :=
    (isUnramified_iff_exists_adjoin_eq_top_and_isUnit_aeval_derivative_minpoly
      (K := K) (L := L)).mp hu
  have hb_notMem : (b : L) ∉ Set.range (algebraMap K L) :=
    notMem_range_algebraMap_of_adjoin_eq_top hgen
  have ht_mem : Algebra.trace K L (b : L) ∈ 𝒪[K] := by
    refine mem_integer_of_algebraMap_mem (L := L) ?_
    rw [Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K L hσ]
    exact add_mem b.2 (algEquiv_mem_integer σ b.2)
  have hn_mem : Algebra.norm K (b : L) ∈ 𝒪[K] := by
    refine mem_integer_of_algebraMap_mem (L := L) ?_
    rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul K L hσ]
    exact mul_mem b.2 (algEquiv_mem_integer σ b.2)
  let t₀ : 𝒪[K] := ⟨Algebra.trace K L (b : L), ht_mem⟩
  let n₀ : 𝒪[K] := ⟨Algebra.norm K (b : L), hn_mem⟩
  let p_K : K[X] := Polynomial.X ^ 2 - Polynomial.C (t₀ : K) * Polynomial.X + Polynomial.C (n₀ : K)
  let p : (𝒪[K])[X] := Polynomial.X ^ 2 - Polynomial.C t₀ * Polynomial.X + Polynomial.C n₀
  have hp_b : Polynomial.aeval b p = 0 := by
    apply Subtype.ext
    have hsq := Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero K (b : L)
    rw [Algebra.smul_def] at hsq
    simpa [p, t₀, n₀, Polynomial.aeval_def, ← IsScalarTower.algebraMap_apply 𝒪[K] K L,
      IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[L] L] using hsq
  have hpK_no_root : ∀ c : K, ¬ p_K.IsRoot c :=
    not_isRoot_charpoly_of_notMem_range hσ hb_notMem
  have hdeg2 : p_K.natDegree = 2 := by dsimp [p_K]; compute_degree!
  have hpK_irr : Irreducible p_K :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg2]; simp) hpK_no_root
  have hp_K_eq_min : p_K = minpoly K (b : L) := by
    have hp_monic : p_K.Monic := by dsimp [p_K]; monicity!
    have hp_ev : Polynomial.aeval (b : L) p_K = 0 := by
      have h0 := congrArg ((↑) : 𝒪[L] → L) hp_b
      rw [ZeroMemClass.coe_zero] at h0
      simpa [p, p_K, Polynomial.aeval_def, ← IsScalarTower.algebraMap_apply 𝒪[K] K L,
        IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[L] L] using h0
    exact minpoly.eq_of_irreducible_of_monic hpK_irr hp_ev hp_monic
  have hq_map_eq : (minpoly 𝒪[K] b).map (algebraMap 𝒪[K] K) = p_K := by
    have hfrac := minpoly.isIntegrallyClosed_eq_field_fractions K L (IsIntegral.of_finite 𝒪[K] b)
    change minpoly K (b : L) = (minpoly 𝒪[K] b).map (algebraMap 𝒪[K] K) at hfrac
    rw [← hfrac, ← hp_K_eq_min]
  have hderiv_L : IsUnit (⟨2 * (b : L) - algebraMap K L (t₀ : K),
      sub_mem (mul_mem (by norm_num) b.2) (algebraMap 𝒪[K] 𝒪[L] t₀).2⟩ : 𝒪[L]) :=
    isUnit_two_mul_sub_of_isUnit_aeval_derivative_minpoly (n₀ : K) hq_map_eq hderiv
  have hdisc_L : IsUnit (algebraMap 𝒪[K] 𝒪[L] (t₀ ^ 2 - 4 * n₀)) := by
    have hsq : (⟨2 * (b : L) - algebraMap K L (t₀ : K),
        sub_mem (mul_mem (by norm_num) b.2) (algebraMap 𝒪[K] 𝒪[L] t₀).2⟩ : 𝒪[L]) ^ 2 =
        algebraMap 𝒪[K] 𝒪[L] (t₀ ^ 2 - 4 * n₀) := by
      apply Subtype.ext
      have htr : algebraMap K L (t₀ : K) = (b : L) + σ (b : L) :=
        Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K L hσ (b : L)
      have hnm : algebraMap K L (n₀ : K) = (b : L) * σ (b : L) :=
        Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul K L hσ (b : L)
      change (2 * (b : L) - algebraMap K L (t₀ : K)) ^ 2 =
        algebraMap K L ((t₀ : K) ^ 2 - 4 * (n₀ : K))
      rw [map_sub, map_pow, map_mul, map_ofNat, htr, hnm]
      ring
    rw [← hsq]; exact hderiv_L.pow 2
  have hdisc_unit : IsUnit (t₀ ^ 2 - 4 * n₀) :=
    isUnit_of_isUnit_algebraMap_integer hdisc_L
  exact ⟨b, t₀, n₀, hb_notMem, rfl, rfl, hdisc_unit⟩

/-- Unramified quadratic twist of a Tate curve has multiplicative reduction on its minimal model
and therefore a non-forbidden Kodaira symbol. -/
private theorem not_isForbiddenKodaira_of_quadraticTwist_tateCurve_unramified
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C₀ : WeierstrassCurve.VariableChange K)
    (hC₀ : letI := normalizedNormedField K
      haveI := normalizedNormedField_completeSpace K
      haveI := normalizedNormedField_isUltrametricDist K
      C₀ • (tateCurveAt q hq).quadraticTwist L = W)
    (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1) (hu : IsUnramified K L) :
    ¬ IsForbiddenKodaira (W.reductionSymbol 𝒪[K]) := by
  let := normalizedNormedField K
  have := normalizedNormedField_completeSpace K
  have := normalizedNormedField_isUltrametricDist K
  let E_q := tateCurveAt q hq
  have : E_q.IsElliptic := isElliptic_tateCurveAt q hq
  have : E_q.IsMinimal 𝒪[K] := (hasSplitMultiplicativeReduction_tateCurveAt q hq).1
  obtain ⟨b, t₀, n₀, hb_notMem, ht₀, hn₀, hdisc_unit⟩ :=
    exists_unit_discrim_twist_of_isUnramified σ hσ hu
  obtain ⟨C_tw, hC_tw⟩ := E_q.exists_smul_quadraticTwist_eq hb_notMem
  rw [← ht₀, ← hn₀] at hC_tw
  let Q := E_q.quadraticTwistOf (t₀ : K) (n₀ : K)
  have : Q.IsIntegral 𝒪[K] := by
    refine isIntegral_of_coeffs_mem Q ?_ ?_ ?_ ?_ ?_
    · rw [WeierstrassCurve.a₁_quadraticTwistOf, tateCurveAt_a₁]; simp
    · rw [WeierstrassCurve.a₂_quadraticTwistOf, tateCurveAt_a₁, tateCurveAt_a₂]; simp
    · rw [WeierstrassCurve.a₃_quadraticTwistOf, tateCurveAt_a₃, mul_zero]; exact zero_mem _
    · rw [WeierstrassCurve.a₄_quadraticTwistOf, tateCurveAt_a₃, mul_zero, sub_zero]
      refine mul_mem (pow_mem (sub_mem (pow_mem t₀.2 2) (mul_mem (by norm_num) n₀.2)) 2) ?_
      rw [← norm_le_one_iff_mem_integer, tateCurveAt_a₄]
      exact (norm_tateCurveA₄_le (q : K) hq).trans hq.le
    · rw [WeierstrassCurve.a₆_quadraticTwistOf, tateCurveAt_a₃, zero_pow two_ne_zero,
        mul_zero, sub_zero]
      refine mul_mem (pow_mem (sub_mem (pow_mem t₀.2 2) (mul_mem (by norm_num) n₀.2)) 3) ?_
      rw [← norm_le_one_iff_mem_integer, tateCurveAt_a₆]
      exact (norm_tateCurveA₆ (q : K) hq).le.trans hq.le
  have hc4_Q_unit : IsUnit (Q.integralModel 𝒪[K]).c₄ := by
    have hdisc_c4 :
        (Q.integralModel 𝒪[K]).c₄ = (t₀ ^ 2 - 4 * n₀) ^ 2 * (E_q.integralModel 𝒪[K]).c₄ := by
      apply Subtype.ext
      change algebraMap 𝒪[K] K (Q.integralModel 𝒪[K]).c₄ =
        (t₀.1 ^ 2 - 4 * n₀.1) ^ 2 * algebraMap 𝒪[K] K (E_q.integralModel 𝒪[K]).c₄
      rw [WeierstrassCurve.integralModel_c₄_eq, WeierstrassCurve.integralModel_c₄_eq]
      exact WeierstrassCurve.c₄_quadraticTwistOf E_q t₀.1 n₀.1
    rw [hdisc_c4]
    exact (hdisc_unit.pow 2).mul
      (isUnit_integralModel_c₄_of_norm_eq_one E_q (norm_tateCurveAt_c₄ q hq))
  have : Q.IsMinimal 𝒪[K] := by
    apply WeierstrassCurve.isMinimal_of_valuation_c₄_eq_one 𝒪[K] Q
    rw [← WeierstrassCurve.integralModel_c₄_eq 𝒪[K] Q, ← isUnit_integer_iff_valuation_eq_one]
    exact hc4_Q_unit
  have hΔ_Q : ¬ IsUnit (Q.integralModel 𝒪[K]).Δ := by
    intro huΔ
    have hnorm : ‖Q.Δ‖ = 1 := by
      rw [← WeierstrassCurve.integralModel_Δ_eq 𝒪[K] Q]
      exact (norm_eq_one_iff_isUnit _).mpr huΔ
    have hnorm_disc : ‖(t₀ : K) ^ 2 - 4 * (n₀ : K)‖ = 1 :=
      (norm_eq_one_iff_isUnit (t₀ ^ 2 - 4 * n₀)).mpr hdisc_unit
    have hQΔ : Q.Δ = ((t₀ : K) ^ 2 - 4 * (n₀ : K)) ^ 6 * E_q.Δ :=
      WeierstrassCurve.Δ_quadraticTwistOf E_q t₀.1 n₀.1
    rw [hQΔ, norm_mul, norm_pow, hnorm_disc, one_pow, one_mul, norm_tateCurveAt_Δ q hq] at hnorm
    exact hq.ne hnorm
  obtain ⟨CW, hCW⟩ := W.exists_smul_eq_minimal 𝒪[K]
  have hDQW : (CW * C₀ * C_tw⁻¹) • Q = W.minimal 𝒪[K] := by
    dsimp [Q]
    rw [mul_smul, mul_smul, ← hC_tw, inv_smul_smul, hC₀, hCW]
  have : Q.IsElliptic := by dsimp [Q]; rw [← hC_tw]; infer_instance
  exact not_isForbiddenKodaira_of_isMinimal_smul_multiplicative W Q (CW * C₀ * C_tw⁻¹) hDQW hΔ_Q
    hc4_Q_unit

/-- An element of `Kˣ` of valuation `ofAdd 2` in an `e = 2` extension has valuation `ofAdd 1`. -/
private theorem normalizedValuation_eq_ofAdd_one_of_ramificationIndex_eq_two {K L : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L]
    (he2 : ramificationIndex K L = 2) {x : Kˣ}
    (hx : normalizedValuation L (Units.map (algebraMap K L : K →* L) x) =
      Multiplicative.ofAdd (2 : ℤ)) :
    normalizedValuation K x = Multiplicative.ofAdd (1 : ℤ) := by
  have hL := (ramificationIndex_eq_iff (K := K) (L := L)).mp he2 x
  change normalizedValuation L (Units.map (algebraMap K L : K →* L) x) =
    normalizedValuation K x ^ 2 at hL
  rw [hx] at hL
  have hpow : Multiplicative.toAdd (normalizedValuation K x) * 2 = 2 := by
    have := congrArg Multiplicative.toAdd hL.symm
    rw [toAdd_pow, nsmul_eq_mul, toAdd_ofAdd] at this
    omega
  have : Multiplicative.toAdd (normalizedValuation K x) = 1 := by
    omega
  exact Multiplicative.toAdd.injective this

/-- The square of a uniformizer does not divide an element of `𝒪[K]` of valuation `ofAdd 1`. -/
private theorem not_sq_dvd_of_normalizedValuation_eq_ofAdd_one {K : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ϖ n : 𝒪[K]} (hϖ : Irreducible ϖ) {hϖ0 : (ϖ : K) ≠ 0} {hn0 : (n : K) ≠ 0}
    (hval_ϖ : normalizedValuation K (Units.mk0 (ϖ : K) hϖ0) = Multiplicative.ofAdd (1 : ℤ))
    (hval_n : normalizedValuation K (Units.mk0 (n : K) hn0) = Multiplicative.ofAdd (1 : ℤ)) :
    ¬ ϖ ^ 2 ∣ n := by
  rintro ⟨z, hz⟩
  have hϖz_ne : (ϖ : K) * (z : K) ≠ 0 := by
    intro h0; apply hn0
    have hcoe := congrArg ((↑) : 𝒪[K] → K) hz
    change (n : K) = (ϖ : K) ^ 2 * (z : K) at hcoe
    rw [hcoe, sq, mul_assoc, h0, mul_zero]
  have hmul : Units.mk0 (n : K) hn0 * (Units.mk0 (ϖ : K) hϖ0)⁻¹ =
      Units.mk0 ((ϖ : K) * (z : K)) hϖz_ne := by
    apply Units.ext
    have hcoe := congrArg ((↑) : 𝒪[K] → K) hz
    change (n : K) = (ϖ : K) ^ 2 * (z : K) at hcoe
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [hcoe]
    field_simp [hϖ0]
  have hval1 : normalizedValuation K (Units.mk0 ((ϖ : K) * (z : K)) hϖz_ne) = 1 := by
    rw [← hmul, map_mul, map_inv, hval_n, hval_ϖ, mul_inv_cancel]
  rw [normalizedValuation_eq_one_iff] at hval1
  have hunit_ϖz : IsUnit (ϖ * z) :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (ValuativeRel.valuation K))).mpr hval1
  exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left hunit_ϖz)

/-- A uniformizer of `𝒪[K]` divides `t₀ : 𝒪[K]` equal to the trace of a uniformizer of `𝒪[L]`. -/
private theorem irreducible_dvd_of_coe_eq_trace_irreducible {K L : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Algebra.IsQuadraticExtension K L]
    {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) {ϖK : 𝒪[K]} (hϖK : Irreducible ϖK)
    {ϖL : 𝒪[L]} (hϖL : Irreducible ϖL) {hσϖL_mem : σ (ϖL : L) ∈ 𝒪[L]}
    (hσϖL_irr : Irreducible (⟨σ (ϖL : L), hσϖL_mem⟩ : 𝒪[L]))
    {t₀ : 𝒪[K]} (ht₀ : (t₀ : K) = Algebra.trace K L (ϖL : L)) :
    ϖK ∣ t₀ := by
  let := normalizedNormedField L
  have := normalizedNormedField_completeSpace L
  have := normalizedNormedField_isUltrametricDist L
  have ht_m : t₀ ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [← norm_lt_one_iff_mem_maximalIdeal, norm_lt_one_iff_val_lt_one,
      ← ValuativeExtension.valuation_algebraMap_lt_one_iff (A := K) (B := L)]
    let tL : 𝒪[L] := ⟨algebraMap K L (t₀ : K), (algebraMap 𝒪[K] 𝒪[L] t₀).2⟩
    change ValuativeRel.valuation L (tL : L) < 1
    rw [← norm_lt_one_iff_val_lt_one, norm_lt_one_iff_mem_maximalIdeal]
    have hmem_L : tL = ϖL + ⟨σ (ϖL : L), hσϖL_mem⟩ := by
      apply Subtype.ext
      dsimp [tL]
      rw [ht₀]
      exact Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K L hσ (ϖL : L)
    rw [hmem_L]
    exact Ideal.add_mem _ ((IsLocalRing.mem_maximalIdeal _).mpr hϖL.not_isUnit)
      ((IsLocalRing.mem_maximalIdeal _).mpr hσϖL_irr.not_isUnit)
  rwa [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖK).mp hϖK,
    Ideal.mem_span_singleton] at ht_m

/-- Ramified quadratic witness: uniformizers `ϖK : 𝒪[K]`, `ϖL : 𝒪[L]` with `(ϖL : L) ∉ K`,
and `t₀ = trace(ϖL)`, `n₀ = norm(ϖL)` satisfying `ϖK ∣ t₀`, `ϖK ∣ n₀`, `¬ ϖK ^ 2 ∣ n₀`. -/
private theorem exists_uniformizer_twist_of_ramified
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Algebra.IsQuadraticExtension K L]
    (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1) (hu : ¬ IsUnramified K L) :
    ∃ (ϖK : 𝒪[K]) (ϖL : 𝒪[L]) (t₀ n₀ : 𝒪[K]),
      Irreducible ϖK ∧
      (ϖL : L) ∉ Set.range (algebraMap K L) ∧
      (t₀ : K) = Algebra.trace K L (ϖL : L) ∧
      (n₀ : K) = Algebra.norm K (ϖL : L) ∧
      ϖK ∣ t₀ ∧
      ϖK ∣ n₀ ∧
      ¬ ϖK ^ 2 ∣ n₀ := by
  have he_ne1 : ramificationIndex K L ≠ 1 :=
    mt (isUnramified_iff_ramificationIndex_eq_one K L).mpr hu
  have hef : ramificationIndex K L * inertiaDegree K L = 2 := by
    rw [ramificationIndex_mul_inertiaDegree K L, Algebra.IsQuadraticExtension.finrank_eq_two K L]
  have he2 : ramificationIndex K L = 2 := by
    have hpos : 0 < ramificationIndex K L := ramificationIndex_pos
    have hle : ramificationIndex K L ≤ 2 :=
      Nat.le_of_dvd (by norm_num) ⟨inertiaDegree K L, hef.symm⟩
    omega
  obtain ⟨ϖK, hϖK⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨ϖL, hϖL⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have hϖK0 : (ϖK : K) ≠ 0 := Subtype.coe_ne_coe.mpr hϖK.ne_zero
  have hϖL0 : (ϖL : L) ≠ 0 := Subtype.coe_ne_coe.mpr hϖL.ne_zero
  have ht_mem : Algebra.trace K L (ϖL : L) ∈ 𝒪[K] := by
    refine mem_integer_of_algebraMap_mem (L := L) ?_
    rw [Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K L hσ]
    exact add_mem ϖL.2 (algEquiv_mem_integer σ ϖL.2)
  have hn_mem : Algebra.norm K (ϖL : L) ∈ 𝒪[K] := by
    refine mem_integer_of_algebraMap_mem (L := L) ?_
    rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul K L hσ]
    exact mul_mem ϖL.2 (algEquiv_mem_integer σ ϖL.2)
  let t₀ : 𝒪[K] := ⟨Algebra.trace K L (ϖL : L), ht_mem⟩
  let n₀ : 𝒪[K] := ⟨Algebra.norm K (ϖL : L), hn_mem⟩
  have hn0_ne : (n₀ : K) ≠ 0 := by
    intro h0
    have := congrArg (algebraMap K L) h0
    rw [map_zero] at this
    change algebraMap K L (Algebra.norm K (ϖL : L)) = 0 at this
    rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul K L hσ] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hϖL0 h1
    · exact hϖL0 (σ.injective (by simpa using h1))
  have hval_ϖK : normalizedValuation K (Units.mk0 (ϖK : K) hϖK0) =
      Multiplicative.ofAdd (1 : ℤ) := normalizedValuation_irreducible hϖK
  have hval_ϖL : normalizedValuation L (Units.mk0 (ϖL : L) hϖL0) =
      Multiplicative.ofAdd (1 : ℤ) := normalizedValuation_irreducible hϖL
  have hσϖL_mem : σ (ϖL : L) ∈ 𝒪[L] := algEquiv_mem_integer σ ϖL.2
  have hσϖL_irr : Irreducible (⟨σ (ϖL : L), hσϖL_mem⟩ : 𝒪[L]) := by
    let eL : 𝒪[L] ≃+* 𝒪[L] := (AlgEquiv.integerRingEquiv σ).toRingEquiv
    have heq : eL.toMulEquiv ϖL = ⟨σ (ϖL : L), hσϖL_mem⟩ := by
      apply Subtype.ext
      change ((AlgEquiv.integerRingEquiv σ ϖL : 𝒪[L]) : L) = σ (ϖL : L)
      rw [AlgEquiv.integerRingEquiv_apply, AlgEquiv.coe_smul_integerRing]
    rw [← heq]
    exact (MulEquiv.irreducible_iff eL.toMulEquiv).mpr hϖL
  have hval_σϖL : normalizedValuation L
      (Units.mk0 (σ (ϖL : L)) (by simp [hϖL0])) = Multiplicative.ofAdd (1 : ℤ) :=
    normalizedValuation_irreducible hσϖL_irr
  have hval_n0_L : normalizedValuation L
      (Units.map (algebraMap K L : K →* L) (Units.mk0 (n₀ : K) hn0_ne)) =
      Multiplicative.ofAdd (2 : ℤ) := by
    have hmul : Units.map (algebraMap K L : K →* L) (Units.mk0 (n₀ : K) hn0_ne) =
        Units.mk0 (ϖL : L) hϖL0 * Units.mk0 (σ (ϖL : L)) (by simp [hϖL0]) := by
      ext
      change algebraMap K L (Algebra.norm K (ϖL : L)) = (ϖL : L) * σ (ϖL : L)
      exact Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul K L hσ (ϖL : L)
    rw [hmul, map_mul, hval_ϖL, hval_σϖL, ← ofAdd_add]
    rfl
  have hval_n0_K : normalizedValuation K (Units.mk0 (n₀ : K) hn0_ne) =
      Multiplicative.ofAdd (1 : ℤ) :=
    normalizedValuation_eq_ofAdd_one_of_ramificationIndex_eq_two he2 hval_n0_L
  have hϖK_dvd_n0 : ϖK ∣ n₀ := by
    have hnm : n₀ ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu_n
      have h1 : normalizedValuation K (Units.mk0 (n₀ : K) hn0_ne) = 1 := by
        rw [normalizedValuation_eq_one_iff]
        exact (Valuation.Integers.isUnit_iff_valuation_eq_one
          (Valuation.integer.integers (ValuativeRel.valuation K))).mp hu_n
      rw [hval_n0_K] at h1
      have := congrArg Multiplicative.toAdd h1
      simp at this
    rwa [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖK).mp hϖK,
      Ideal.mem_span_singleton] at hnm
  have hϖK2_ndvd_n0 : ¬ ϖK ^ 2 ∣ n₀ :=
    not_sq_dvd_of_normalizedValuation_eq_ofAdd_one hϖK hval_ϖK hval_n0_K
  have hϖK_dvd_t0 : ϖK ∣ t₀ :=
    irreducible_dvd_of_coe_eq_trace_irreducible hσ hϖK hϖL hσϖL_irr rfl
  have hϖL_notMem : (ϖL : L) ∉ Set.range (algebraMap K L) := by
    rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by intro h0; apply hϖL0; rw [← hc, h0, map_zero]
    have hL := (ramificationIndex_eq_iff (K := K) (L := L)).mp he2 (Units.mk0 c hc0)
    change normalizedValuation L (Units.map (algebraMap K L : K →* L) (Units.mk0 c hc0)) =
      normalizedValuation K (Units.mk0 c hc0) ^ 2 at hL
    have h1 : normalizedValuation L (Units.map (algebraMap K L : K →* L) (Units.mk0 c hc0)) =
        Multiplicative.ofAdd (1 : ℤ) := by
      convert hval_ϖL; ext; exact hc
    rw [h1] at hL
    have := congrArg Multiplicative.toAdd hL
    rw [toAdd_pow, nsmul_eq_mul, toAdd_ofAdd] at this
    omega
  exact ⟨ϖK, ϖL, t₀, n₀, hϖK, hϖL_notMem, rfl, rfl, hϖK_dvd_t0, hϖK_dvd_n0, hϖK2_ndvd_n0⟩

/-- Ramified quadratic twist of a Tate curve achieves Tate Type I* terminal form and therefore
has a non-forbidden Kodaira symbol. -/
private theorem not_isForbiddenKodaira_of_quadraticTwist_tateCurve_ramified
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Algebra.IsQuadraticExtension K L]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C₀ : WeierstrassCurve.VariableChange K)
    (hC₀ : letI := normalizedNormedField K
      haveI := normalizedNormedField_completeSpace K
      haveI := normalizedNormedField_isUltrametricDist K
      C₀ • (tateCurveAt q hq).quadraticTwist L = W)
    (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1) (hu : ¬ IsUnramified K L) :
    ¬ IsForbiddenKodaira (W.reductionSymbol 𝒪[K]) := by
  let := normalizedNormedField K
  have := normalizedNormedField_completeSpace K
  have := normalizedNormedField_isUltrametricDist K
  let E_q := tateCurveAt q hq
  have : E_q.IsElliptic := isElliptic_tateCurveAt q hq
  have : E_q.IsMinimal 𝒪[K] := (hasSplitMultiplicativeReduction_tateCurveAt q hq).1
  obtain ⟨ϖK, _, t₀, n₀, hϖK, hϖL_notMem, ht₀, hn₀, hϖK_dvd_t0, hϖK_dvd_n0, hϖK2_ndvd_n0⟩ :=
    exists_uniformizer_twist_of_ramified σ hσ hu
  obtain ⟨C_tw, hC_tw⟩ := E_q.exists_smul_quadraticTwist_eq hϖL_notMem
  rw [← ht₀, ← hn₀] at hC_tw
  let V := (E_q.integralModel 𝒪[K]).quadraticTwistOf t₀ n₀
  have hV_base : V.baseChange K = E_q.quadraticTwistOf (t₀ : K) (n₀ : K) := by
    rw [WeierstrassCurve.baseChange_quadraticTwistOf, WeierstrassCurve.baseChange_integralModel_eq]
    rfl
  have hDW : (C_tw * C₀⁻¹) • W = V.baseChange K := by
    rw [mul_smul, ← hC₀, inv_smul_smul, hC_tw, ← hV_base]
  have ha1_Eq : (E_q.integralModel 𝒪[K]).a₁ = 1 := by
    apply Subtype.ext; change algebraMap 𝒪[K] K (E_q.integralModel 𝒪[K]).a₁ = 1
    rw [WeierstrassCurve.integralModel_a₁_eq, tateCurveAt_a₁]
  have ha2_Eq : (E_q.integralModel 𝒪[K]).a₂ = 0 := by
    apply Subtype.ext; change algebraMap 𝒪[K] K (E_q.integralModel 𝒪[K]).a₂ = 0
    rw [WeierstrassCurve.integralModel_a₂_eq, tateCurveAt_a₂]
  have ha3_Eq : (E_q.integralModel 𝒪[K]).a₃ = 0 := by
    apply Subtype.ext; change algebraMap 𝒪[K] K (E_q.integralModel 𝒪[K]).a₃ = 0
    rw [WeierstrassCurve.integralModel_a₃_eq, tateCurveAt_a₃]
  have ha4_Eq : ϖK ∣ (E_q.integralModel 𝒪[K]).a₄ := by
    rw [← Ideal.mem_span_singleton,
      ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖK).mp hϖK,
      ← norm_lt_one_iff_mem_maximalIdeal]
    change ‖algebraMap 𝒪[K] K (E_q.integralModel 𝒪[K]).a₄‖ < 1
    rw [WeierstrassCurve.integralModel_a₄_eq, tateCurveAt_a₄]
    exact (norm_tateCurveA₄_le (q : K) hq).trans_lt hq
  have ha6_Eq : ϖK ∣ (E_q.integralModel 𝒪[K]).a₆ := by
    rw [← Ideal.mem_span_singleton,
      ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖK).mp hϖK,
      ← norm_lt_one_iff_mem_maximalIdeal]
    change ‖algebraMap 𝒪[K] K (E_q.integralModel 𝒪[K]).a₆‖ < 1
    rw [WeierstrassCurve.integralModel_a₆_eq, tateCurveAt_a₆, norm_tateCurveA₆ (q : K) hq]
    exact hq
  have hdvd_disc : ϖK ∣ (t₀ ^ 2 - 4 * n₀) :=
    dvd_sub (dvd_pow hϖK_dvd_t0 two_ne_zero) (dvd_mul_of_dvd_right hϖK_dvd_n0 4)
  have hodd : V.IsTateOddStage ϖK 0 := by
    rw [WeierstrassCurve.isTateOddStage_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [WeierstrassCurve.a₁_quadraticTwistOf]
      exact dvd_mul_of_dvd_left hϖK_dvd_t0 _
    · rw [WeierstrassCurve.a₂_quadraticTwistOf, ha2_Eq, ha1_Eq, mul_zero, zero_sub, one_pow,
        mul_one]
      exact dvd_neg.mpr hϖK_dvd_n0
    · rw [WeierstrassCurve.a₂_quadraticTwistOf, ha2_Eq, ha1_Eq, mul_zero, zero_sub, one_pow,
        mul_one, dvd_neg]
      exact hϖK2_ndvd_n0
    · rw [WeierstrassCurve.a₃_quadraticTwistOf, ha3_Eq, mul_zero]; exact dvd_zero _
    · rw [WeierstrassCurve.a₄_quadraticTwistOf, ha3_Eq, mul_zero, sub_zero]
      convert mul_dvd_mul (pow_dvd_pow_of_dvd hdvd_disc 2) ha4_Eq using 1; ring
    · rw [WeierstrassCurve.a₆_quadraticTwistOf]
      rw [show (t₀ ^ 2 - 4 * n₀) ^ 3 * (E_q.integralModel 𝒪[K]).a₆ -
          (t₀ ^ 2 - 4 * n₀) ^ 2 * n₀ * (E_q.integralModel 𝒪[K]).a₃ ^ 2 =
          (t₀ ^ 2 - 4 * n₀) ^ 3 * (E_q.integralModel 𝒪[K]).a₆ by rw [ha3_Eq]; ring]
      convert mul_dvd_mul (pow_dvd_pow_of_dvd hdvd_disc 3) ha6_Eq using 1; ring
  have hV_ell : (V.baseChange K).IsElliptic := by rw [← hDW]; infer_instance
  have hV_Δ : V.Δ ≠ 0 := by
    intro h0
    have hΔK : (V.baseChange K).Δ = 0 := by
      change (V.map (algebraMap 𝒪[K] K)).Δ = 0
      rw [WeierstrassCurve.map_Δ, h0, map_zero]
    exact (@WeierstrassCurve.IsElliptic.isUnit _ _ (V.baseChange K) hV_ell).ne_zero hΔK
  obtain ⟨h₁, h₂, h₂', h₃, h₄, h₆⟩ := WeierstrassCurve.isTateOddStage_iff.mp hodd
  obtain ⟨r, t, k, g₁, g₂, g₂', h_case⟩ :=
    WeierstrassCurve.exists_variableChange_not_pow_dvd_b₆_or_discrim hϖK V hV_Δ h₁ h₂ h₂' h₃ h₄ h₆
  let C' : WeierstrassCurve.VariableChange 𝒪[K] := ⟨1, r, 0, t⟩
  have of_IStar : ∀ (n : ℕ), (C' • V).IsTateTerminal ϖK (.IStar n) →
      ¬ IsForbiddenKodaira (W.reductionSymbol 𝒪[K]) := by
    intro n hterm
    have hsym :=
      WeierstrassCurve.reductionSymbol_eq_of_isTateTerminal (C'.baseChange K * (C_tw * C₀⁻¹))
        (by rw [mul_smul, hDW, WeierstrassCurve.baseChange_smul_baseChange]) hϖK hterm
    rw [hsym]; simp [IsForbiddenKodaira]
  rcases h_case with h_odd | h_even
  · exact of_IStar (2 * k + 1) (by
      rw [WeierstrassCurve.isTateTerminal_IStar_add_one]
      exact .inl ⟨k, rfl, WeierstrassCurve.isTateOddStage_iff.mpr
        ⟨g₁, g₂, g₂', h_odd.1, h_odd.2.1, h_odd.2.2.1⟩, h_odd.2.2.2.1⟩)
  · exact of_IStar (2 * k + 2) (by
      rw [WeierstrassCurve.isTateTerminal_IStar_add_one]
      exact .inr ⟨k, rfl, WeierstrassCurve.isTateEvenStage_iff.mpr
        ⟨g₁, g₂, g₂', h_even.1, h_even.2.1, h_even.2.2.1⟩, h_even.2.2.2.1⟩)

/-- Any quadratic twist of a Tate curve by a proper quadratic extension has a non-forbidden Kodaira
reduction symbol. -/
private theorem not_isForbiddenKodaira_of_quadraticTwist_tateCurve
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
    (q : Kˣ) (hq : @norm K (normalizedNormedField K).toNorm q < 1)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C₀ : WeierstrassCurve.VariableChange K)
    (hC₀ : letI := normalizedNormedField K
      haveI := normalizedNormedField_completeSpace K
      haveI := normalizedNormedField_isUltrametricDist K
      C₀ • (tateCurveAt q hq).quadraticTwist L = W) :
    ¬ IsForbiddenKodaira (W.reductionSymbol 𝒪[K]) := by
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K L
  by_cases hu : IsUnramified K L
  · exact not_isForbiddenKodaira_of_quadraticTwist_tateCurve_unramified q hq W C₀ hC₀ σ hσ hu
  · exact not_isForbiddenKodaira_of_quadraticTwist_tateCurve_ramified q hq W C₀ hC₀ σ hσ hu

/-- An elliptic curve without potential good reduction over a local field of characteristic zero
cannot have a forbidden Kodaira reduction symbol (`II`, `III`, `IV`, `IV*`, `III*`, `II*`). -/
theorem not_isForbiddenKodaira_of_not_hasPotentialGoodReduction
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] (hW : ¬ W.HasPotentialGoodReduction 𝒪[K]) :
    ¬ IsForbiddenKodaira (W.reductionSymbol 𝒪[K]) := by
  let := normalizedNormedField K
  have := normalizedNormedField_completeSpace K
  have := normalizedNormedField_isUltrametricDist K
  obtain ⟨q, hq, hcases⟩ := exists_tateCurveAt_smul_or_quadraticTwist W hW
  let E_q := tateCurveAt q hq
  have : E_q.IsElliptic := isElliptic_tateCurveAt q hq
  rcases hcases with ⟨C₀, hC₀⟩ | ⟨L, _, _, _, C₀, hC₀⟩
  · have : E_q.IsMinimal 𝒪[K] := (hasSplitMultiplicativeReduction_tateCurveAt q hq).1
    obtain ⟨CW, hCW⟩ := W.exists_smul_eq_minimal 𝒪[K]
    have hCW' : (CW * C₀) • E_q = W.minimal 𝒪[K] := by
      rw [mul_smul, show C₀ • E_q = W from hC₀, hCW]
    have hΔ_Eq : ¬ IsUnit (E_q.integralModel 𝒪[K]).Δ := by
      intro hu
      have hnorm : @norm K (normalizedNormedField K).toNorm
          ((E_q.integralModel 𝒪[K]).Δ : K) = 1 :=
        (norm_eq_one_iff_isUnit _).mpr hu
      change ‖algebraMap 𝒪[K] K (E_q.integralModel 𝒪[K]).Δ‖ = 1 at hnorm
      rw [WeierstrassCurve.integralModel_Δ_eq, norm_tateCurveAt_Δ q hq] at hnorm
      exact hq.ne hnorm
    have hc4_Eq : IsUnit (E_q.integralModel 𝒪[K]).c₄ :=
      isUnit_integralModel_c₄_of_norm_eq_one E_q (norm_tateCurveAt_c₄ q hq)
    exact not_isForbiddenKodaira_of_isMinimal_smul_multiplicative W E_q (CW * C₀) hCW' hΔ_Eq hc4_Eq
  · let := finiteIntermediateFieldValuativeRel K (SeparableClosure K) L
    let := finiteIntermediateFieldTopology K (SeparableClosure K) L
    have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) L
    have : ValuativeExtension K L :=
      finiteIntermediateField_valuativeExtension K (SeparableClosure K) L
    exact not_isForbiddenKodaira_of_quadraticTwist_tateCurve (L := L) q hq W C₀ hC₀

end KodairaNonGood

end SelmerCompanions

end
