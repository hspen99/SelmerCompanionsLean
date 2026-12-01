module

public import SelmerCompanions.Defs

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapEquiv
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel

/-!
# Cyclic Factorisation and Odd-Degree 2-Torsion Discriminant Obstruction

This module proves:
* `exists_cyclic_isogeny_of_isogeny`: any `ℚ`-isogeny factors through multiplication by `m` to
  leave a cyclic `ℚ`-isogeny with the same endpoints.
* `exists_sq_mul_Δ_eq_of_odd_degree_isogeny`: an odd-degree `ℚ`-isogeny makes `W₂.Δ / W₁.Δ` a
  rational square by tracking Galois permutations of nonzero `2`-torsion points.
* `odd_of_mem_mazurKenku_not_even`: arithmetic helper excluding even Mazur–Kenku degrees.
-/

public section

noncomputable section

open TauCeti
-- `Classical` supplies decidable equality on `AlgebraicClosure`.
open scoped WeierstrassCurve Classical

namespace SelmerCompanions

/-! ## Cyclic Factorisation over `ℚ` -/

private lemma exists_prime_card_torsionBy_gt_of_not_isAddCyclic
    {A : Type*} [AddCommGroup A] [Finite A] (hncyc : ¬ IsAddCyclic A) :
    ∃ p : ℕ, p.Prime ∧ p < Nat.card (AddSubgroup.torsionBy A (p : ℤ)) := by
  let : Fintype A := Fintype.ofFinite A
  have hex_n : ∃ n : ℕ, 0 < n ∧ n < Nat.card (AddSubgroup.torsionBy A (n : ℤ)) := by
    by_contra hle
    push Not at hle
    apply hncyc
    apply isAddCyclic_of_card_nsmul_eq_zero_le
    intro n hn
    have hcard_eq : ({a : A | n • a = 0} : Finset A).card =
        Nat.card (AddSubgroup.torsionBy A (n : ℤ)) := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ ?_)
      change a ∈ ({a : A | n • a = 0} : Finset A) ↔ (n : ℤ) • a = 0
      simp [natCast_zsmul]
    rw [hcard_eq]
    exact hle n hn
  let p := Nat.find hex_n
  have hp_spec : 0 < p ∧ p < Nat.card (AddSubgroup.torsionBy A (p : ℤ)) := Nat.find_spec hex_n
  have hp_min : ∀ q : ℕ, 0 < q → q < p →
      Nat.card (AddSubgroup.torsionBy A (q : ℤ)) ≤ q := fun q hq0 hqp ↦ by
    by_contra hgt
    push Not at hgt
    exact absurd (Nat.find_min' hex_n ⟨hq0, hgt⟩) (by omega)
  have hp_ne1 : p ≠ 1 := by
    intro h1
    have hbot : AddSubgroup.torsionBy A ((1 : ℕ) : ℤ) = ⊥ := by
      ext x
      rw [AddSubgroup.mem_bot]
      change ((1 : ℕ) : ℤ) • x = 0 ↔ x = 0
      simp
    have hcard1 : Nat.card (AddSubgroup.torsionBy A ((1 : ℕ) : ℤ)) = 1 := by
      rw [hbot]; exact Nat.card_unique
    rw [h1, hcard1] at hp_spec
    exact absurd hp_spec.2 (by omega)
  refine ⟨p, ?_, hp_spec.2⟩
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun a ha hap ⟨b, hab⟩ ↦ ?_⟩
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [mul_zero] at hab; omega
    · exact hb
  have hbp : b < p := by nlinarith
  have ha_le : Nat.card (AddSubgroup.torsionBy A (a : ℤ)) ≤ a := hp_min a (by omega) hap
  have hb_le : Nat.card (AddSubgroup.torsionBy A (b : ℤ)) ≤ b := hp_min b hb0 hbp
  let Tp := AddSubgroup.torsionBy A (p : ℤ)
  let Ta := AddSubgroup.torsionBy A (a : ℤ)
  let Tb := AddSubgroup.torsionBy A (b : ℤ)
  let fa : Tp →+ Tb :=
    { toFun := fun x ↦ ⟨(a : ℤ) • x.1, by
        change (b : ℤ) • ((a : ℤ) • x.1) = 0
        rw [← mul_zsmul, mul_comm (b : ℤ) (a : ℤ)]
        have hx : (p : ℤ) • x.1 = 0 := x.2
        rwa [hab, Nat.cast_mul] at hx⟩
      map_zero' := Subtype.ext (smul_zero _)
      map_add' := fun x y ↦ Subtype.ext (smul_add _ _ _) }
  have hker_le : Nat.card fa.ker ≤ Nat.card Ta := by
    let g : fa.ker → Ta := fun x ↦ ⟨x.1.1, by
      change (a : ℤ) • x.1.1 = 0
      exact congrArg Subtype.val (fa.mem_ker.mp x.2)⟩
    exact Nat.card_le_card_of_injective g fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : Ta ↦ (z.1 : A)) hxy))
  have hrange_le : Nat.card fa.range ≤ Nat.card Tb :=
    Nat.card_le_card_of_injective fa.range.subtype fa.range.subtype_injective
  have hcard_mul : Nat.card Tp = Nat.card fa.ker * Nat.card fa.range := by
    have hq := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange fa).toEquiv
    have hidx := AddSubgroup.card_mul_index fa.ker
    rw [AddSubgroup.index_eq_card, hq] at hidx
    exact hidx.symm
  have hle_p : Nat.card Tp ≤ p := by
    calc Nat.card Tp = Nat.card fa.ker * Nat.card fa.range := hcard_mul
      _ ≤ Nat.card Ta * Nat.card Tb := Nat.mul_le_mul hker_le hrange_le
      _ ≤ a * b := Nat.mul_le_mul ha_le hb_le
      _ = p := hab.symm
  exact absurd hp_spec.2 (not_lt.mpr hle_p)

/-- If `ψ.ker` has more than `p` points of `p`-torsion for a prime `p`, then `W₁[p] ≤ ψ.ker`. -/
private theorem torsionBy_le_ker_of_prime_lt_card
    {K : Type*} [Field K] [DecidableEq K] [CharZero K] [IsSepClosed K]
    {W₁ W₂ : WeierstrassCurve.Affine K} [W₁.IsElliptic]
    (ψ : Isogeny W₁ W₂) {p : ℕ} (hp_prime : p.Prime)
    (hp_card : p < Nat.card (AddSubgroup.torsionBy ψ.ker (p : ℤ))) :
    AddSubgroup.torsionBy W₁.Point (p : ℤ) ≤ ψ.ker := by
  let TpE := AddSubgroup.torsionBy W₁.Point (p : ℤ)
  let Kp : AddSubgroup W₁.Point :=
    (AddSubgroup.torsionBy ψ.ker (p : ℤ)).map ψ.ker.subtype
  have hKp_le : Kp ≤ TpE := by
    rintro P ⟨x, hx, rfl⟩
    change (p : ℤ) • x.1 = 0
    exact congrArg Subtype.val hx
  have hcard_TpE : Nat.card TpE = p ^ 2 := by
    have h := W₁.natCard_torsionBy
      (Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr hp_prime.ne_zero))
    rw [WeierstrassCurve.Affine.baseChange_self] at h
    simpa [TpE] using h
  have hcard_Kp : Nat.card Kp = Nat.card (AddSubgroup.torsionBy ψ.ker (p : ℤ)) :=
    Nat.card_congr ((AddSubgroup.torsionBy ψ.ker (p : ℤ)).equivMapOfInjective
      ψ.ker.subtype ψ.ker.subtype_injective).toEquiv.symm
  have : Finite TpE :=
    Nat.finite_of_card_ne_zero (by rw [hcard_TpE]; exact pow_ne_zero 2 hp_prime.ne_zero)
  have hdvd_Kp : Nat.card Kp ∣ p ^ 2 := by
    let K_sub : AddSubgroup TpE := AddSubgroup.comap TpE.subtype Kp
    have hcard_K_sub : Nat.card K_sub = Nat.card Kp := Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hKp_le y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← hcard_K_sub, ← hcard_TpE]
    exact ⟨K_sub.index, (AddSubgroup.card_mul_index K_sub).symm⟩
  obtain ⟨k, hk_le, hcard_k⟩ := (Nat.dvd_prime_pow hp_prime).mp hdvd_Kp
  have hk2 : k = 2 := by
    have hgt_p : p < p ^ k := by rw [← hcard_k, hcard_Kp]; exact hp_card
    have h1_lt : 1 < k := by
      rcases le_or_gt k 1 with hk1 | hk1
      · have hle : p ^ k ≤ p ^ 1 := Nat.pow_le_pow_right hp_prime.pos hk1
        rw [pow_one] at hle
        omega
      · exact hk1
    omega
  have hKp_eq : Kp = TpE :=
    AddSubgroup.eq_of_le_of_card_ge hKp_le (by rw [hcard_k, hk2, hcard_TpE])
  have hTpE_le : TpE ≤ ψ.ker := fun Q hQ ↦ by
    rw [← hKp_eq] at hQ
    rcases hQ with ⟨x, -, rfl⟩
    exact x.2
  exact hTpE_le

/-- If `φ = ψ ∘ [m]` and `W₁[p] ≤ ψ.ker`, then `W₁[p * m] ≤ φ.ker`. -/
private theorem torsionBy_mul_le_ker_of_comp_mulByIntIsogeny
    {K : Type*} [Field K] [DecidableEq K] [CharZero K] [IsSepClosed K]
    {W₁ W₂ : WeierstrassCurve.Affine K} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ ψ : Isogeny W₁ W₂) (p m : ℕ) (hm : (m : ℤ) ≠ 0)
    (hψ_comp : ψ.comp (Isogeny.mulByIntIsogenyOfNeZero W₁ hm) = φ)
    (hTp_le : AddSubgroup.torsionBy W₁.Point (p : ℤ) ≤ ψ.ker) :
    AddSubgroup.torsionBy W₁.Point ((p * m : ℕ) : ℤ) ≤ φ.ker := by
  intro P hP
  change ((p * m : ℕ) : ℤ) • P = 0 at hP
  have hmP_ker : (m : ℤ) • P ∈ ψ.ker := hTp_le (by
    change (p : ℤ) • ((m : ℤ) • P) = 0
    rw [← mul_zsmul]
    simpa [Nat.cast_mul] using hP)
  have : CharZero φ.fieldPullback.fieldRange := inferInstance
  have : Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField :=
    inferInstance
  have : CharZero ψ.fieldPullback.fieldRange := inferInstance
  have : Algebra.IsSeparable ψ.fieldPullback.fieldRange W₁.FunctionField :=
    inferInstance
  let e := WeierstrassCurve.Affine.Point.equivBaseChangeSelf W₁
  let P₀ : W₁.Point :=
    e.symm (P : (WeierstrassCurve.toAffine (W₁.baseChange K)).Point)
  have hP₀ : e P₀ = P := e.apply_symm_apply _
  have hmP_ker' : e ((m : ℤ) • P₀) ∈ ψ.ker := by rwa [map_zsmul, hP₀]
  have hmP_zero : ψ.toPointHom ((m : ℤ) • P₀) = 0 :=
    (Isogeny.mem_ker_iff_toPointHom_eq_zero ψ ((m : ℤ) • P₀)).mp hmP_ker'
  rw [← hP₀]
  refine (Isogeny.mem_ker_iff_toPointHom_eq_zero φ P₀).mpr ?_
  rw [← Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom, ← hψ_comp,
    ← Isogeny.Hom.ofIsogeny_comp_ofIsogeny, Isogeny.Hom.comp_pointMap,
    show Isogeny.Hom.ofIsogeny (Isogeny.mulByIntIsogenyOfNeZero W₁ hm) =
      (m : ℤ) • Isogeny.Hom.id W₁ from Isogeny.ofIsogeny_mulByIntIsogeny W₁ _,
    Isogeny.Hom.zsmul_pointMap, Isogeny.Hom.id_pointMap,
    Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom]
  exact hmP_zero

/-- Given any isogeny `φ₀ : E ⟶ H` over `ℚ`, factors out its maximal multiplication-by-`m` kernel
to produce a cyclic `ℚ`-isogeny `ψ : E ⟶ H`. -/
theorem exists_cyclic_isogeny_of_isogeny {E H : WeierstrassCurve ℚ}
    [E.IsElliptic] [H.IsElliptic] (φ₀ : Isogeny E.toAffine H.toAffine) :
    ∃ ψ : Isogeny E.toAffine H.toAffine, IsCyclicIsogeny ψ := by
  let Ω := AlgebraicClosure ℚ
  have : IsGalois ℚ Ω := inferInstance
  let φ : Isogeny (E⁄Ω).toAffine (H⁄Ω).toAffine := φ₀.baseChange Ω
  let S : Finset ℕ := (Finset.Icc 1 φ.degree).filter fun m ↦
    AddSubgroup.torsionBy (E⁄Ω).toAffine.Point (m : ℤ) ≤ φ.ker
  have h1_mem : 1 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_rfl, Isogeny.degree_pos φ⟩, fun P hP ↦ ?_⟩
    change (1 : ℤ) • P = 0 at hP
    rw [one_zsmul] at hP
    rw [hP]
    exact φ.ker.zero_mem
  have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
  let m := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).1
  have hm_int : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm_pos)
  have hm_le : AddSubgroup.torsionBy (E⁄Ω).toAffine.Point (m : ℤ) ≤ φ.ker :=
    (Finset.mem_filter.mp hm_mem).2
  have hm_max : ∀ n : ℕ, 1 ≤ n →
      AddSubgroup.torsionBy (E⁄Ω).toAffine.Point (n : ℤ) ≤ φ.ker → n ≤ m := by
    intro n hn hn_le
    apply Finset.le_max'
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hcard_n : Nat.card (AddSubgroup.torsionBy (E⁄Ω).toAffine.Point (n : ℤ)) = n ^ 2 := by
      simpa using WeierstrassCurve.natCard_torsionBy (E⁄Ω)
        (Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr (by omega)))
    have hle_ker : Nat.card (AddSubgroup.torsionBy (E⁄Ω).toAffine.Point (n : ℤ)) ≤
        Nat.card φ.ker :=
      Nat.card_le_card_of_injective (AddSubgroup.inclusion hn_le)
        (AddSubgroup.inclusion_injective _)
    have hle_deg : n ^ 2 ≤ φ.degree :=
      hcard_n.symm.trans_le (hle_ker.trans (Isogeny.card_ker_le_degree φ))
    exact ⟨⟨hn, (Nat.le_self_pow two_ne_zero n).trans hle_deg⟩, hn_le⟩
  let μ₀ : Isogeny E.toAffine E.toAffine := Isogeny.mulByIntIsogenyOfNeZero E.toAffine hm_int
  let μ : Isogeny (E⁄Ω).toAffine (E⁄Ω).toAffine :=
    Isogeny.mulByIntIsogenyOfNeZero (E⁄Ω).toAffine hm_int
  have hμ_ker : μ.ker = AddSubgroup.torsionBy (E⁄Ω).toAffine.Point (m : ℤ) := by
    ext P
    exact Isogeny.mem_ker_mulByIntIsogenyOfNeZero_iff (E⁄Ω).toAffine hm_int
  have hμ_card : Nat.card μ.ker = μ.degree := by
    have : CharZero μ.fieldPullback.fieldRange := inferInstance
    have : Algebra.IsSeparable μ.fieldPullback.fieldRange (E⁄Ω).toAffine.FunctionField :=
      inferInstance
    exact Isogeny.card_ker_eq_degree μ
  obtain ⟨ψ_Ω, hψ_comp, hψ_uniq⟩ :=
    (Isogeny.existsUnique_comp_eq_iff_ker_le hμ_card φ).mpr (hμ_ker ▸ hm_le)
  have hμ_base : μ₀.baseChange Ω = μ := by
    dsimp only [μ₀, μ, Isogeny.baseChange]
    exact Isogeny.mulByIntIsogeny_map E.toAffine (algebraMap ℚ Ω) _
  have hψ_conj : ∀ σ : Ω ≃ₐ[ℚ] Ω, ψ_Ω.galoisConj E H σ = ψ_Ω := fun σ ↦ by
    apply hψ_uniq
    have hμ_conj : μ.galoisConj E E σ = μ := by
      rw [← hμ_base]
      exact Isogeny.galoisConj_map_algebraMap E E μ₀ σ
    have hφ_conj : φ.galoisConj E H σ = φ := Isogeny.galoisConj_map_algebraMap E H φ₀ σ
    calc (ψ_Ω.galoisConj E H σ).comp μ
        = (ψ_Ω.galoisConj E H σ).comp (μ.galoisConj E E σ) := by rw [hμ_conj]
      _ = (ψ_Ω.comp μ).galoisConj E H σ := (Isogeny.galoisConj_comp E E H ψ_Ω μ σ).symm
      _ = φ.galoisConj E H σ := by rw [hψ_comp]
      _ = φ := hφ_conj
  obtain ⟨ψ, hψ_map, -⟩ := (Isogeny.existsUnique_map_eq_iff_galoisFixed E H ψ_Ω).mpr hψ_conj
  refine ⟨ψ, ?_⟩
  rw [IsCyclicIsogeny, show ψ.baseChange Ω = ψ_Ω from hψ_map]
  by_contra hncyc
  obtain ⟨p, hp_prime, hp_card⟩ := exists_prime_card_torsionBy_gt_of_not_isAddCyclic hncyc
  have hTpE_le : AddSubgroup.torsionBy (E⁄Ω).toAffine.Point (p : ℤ) ≤ ψ_Ω.ker :=
    torsionBy_le_ker_of_prime_lt_card ψ_Ω hp_prime hp_card
  have hpm_le : AddSubgroup.torsionBy (E⁄Ω).toAffine.Point ((p * m : ℕ) : ℤ) ≤ φ.ker :=
    torsionBy_mul_le_ker_of_comp_mulByIntIsogeny φ ψ_Ω p m hm_int hψ_comp hTpE_le
  have hpm_le_m : p * m ≤ m := hm_max (p * m) (Nat.mul_pos hp_prime.pos hm_pos) hpm_le
  have h2m : 2 * m ≤ p * m := Nat.mul_le_mul_right m hp_prime.two_le
  omega

/-! ## Odd-Degree 2-Torsion Discriminant Obstruction -/

private lemma exists_some_of_mem_twoTorsion_ne_zero {F : Type*} [Field F] [CharZero F]
    {W : WeierstrassCurve.Affine F} (P : W.Point)
    (h2 : P ∈ AddSubgroup.torsionBy W.Point (2 : ℤ)) (h0 : P ≠ 0) :
    ∃ (x y : F) (h : W.Nonsingular x y),
      P = .some x y h ∧ 2 * y = -(W.a₁ * x + W.a₃) ∧ W.twoTorsionPolynomial.toPoly.IsRoot x := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl h0
  · have hadd : WeierstrassCurve.Affine.Point.some x y h +
        WeierstrassCurve.Affine.Point.some x y h = 0 := by rwa [← two_zsmul]
    have hneg : WeierstrassCurve.Affine.Point.some x y h =
        -WeierstrassCurve.Affine.Point.some x y h := eq_neg_of_add_eq_zero_left hadd
    rw [WeierstrassCurve.Affine.Point.neg_some] at hneg
    have hy : y = W.negY x y := (WeierstrassCurve.Affine.Point.some.inj hneg).2
    rw [WeierstrassCurve.Affine.negY] at hy
    exact ⟨x, y, h, rfl, by linear_combination hy,
      WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self h hadd⟩

private lemma sq_prod_twoTorsion_roots {F : Type*} [Field F] [CharZero F]
    (W : WeierstrassCurve F) [W.IsElliptic] (r : Fin 3 → F) (hr_inj : Function.Injective r)
    (hr_root : ∀ i, W.twoTorsionPolynomial.toPoly.IsRoot (r i)) :
    (4 * (r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)) ^ 2 = W.Δ := by
  open Polynomial in
  let p : F[X] := W.twoTorsionPolynomial.toPoly
  have hp_eq : p = C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆ := by
    dsimp only [p]
    simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly]
  have hp_deg : p.natDegree = 3 := by rw [hp_eq]; compute_degree!
  have hp_lc : p.coeff 3 = 4 := by rw [hp_eq]; simp
  have hdvd0 : (X - C (r 0)) ∣ p := Polynomial.dvd_iff_isRoot.mpr (hr_root 0)
  obtain ⟨p₁, hp₁⟩ := hdvd0
  have hr1 : p₁.IsRoot (r 1) := by
    have h : p.IsRoot (r 1) := hr_root 1
    rw [hp₁, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hr_inj.ne (by decide)))
  obtain ⟨p₂, hp₂⟩ := Polynomial.dvd_iff_isRoot.mpr hr1
  have hr2 : p₂.IsRoot (r 2) := by
    have h : p.IsRoot (r 2) := hr_root 2
    rw [hp₁, hp₂] at h
    simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at h
    have h1 : r 2 - r 0 ≠ 0 := sub_ne_zero.mpr (hr_inj.ne (by decide))
    have h2 : r 2 - r 1 ≠ 0 := sub_ne_zero.mpr (hr_inj.ne (by decide))
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h1)).resolve_left h2
  obtain ⟨p₃, hp₃⟩ := Polynomial.dvd_iff_isRoot.mpr hr2
  have hp_fac : p = p₃ * ((X - C (r 0)) * (X - C (r 1)) * (X - C (r 2))) := by
    rw [hp₁, hp₂, hp₃]; ring
  let q : F[X] := (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2))
  have hq_monic : q.Monic :=
    ((Polynomial.monic_X_sub_C (r 0)).mul (Polynomial.monic_X_sub_C (r 1))).mul
      (Polynomial.monic_X_sub_C (r 2))
  have hq_deg : q.natDegree = 3 := by dsimp only [q]; compute_degree!
  have hp₃_ne0 : p₃ ≠ 0 := fun h0 ↦ by
    rw [hp_fac, h0, zero_mul] at hp_lc
    norm_num at hp_lc
  have hp₃_deg : p₃.natDegree = 0 := by
    have h := hp_deg
    rw [hp_fac, Polynomial.natDegree_mul hp₃_ne0 hq_monic.ne_zero, hq_deg] at h
    omega
  obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hp₃_deg
  have hc4 : c = 4 := by
    have h := hp_lc
    rw [hp_fac] at h
    change (C c * q).coeff 3 = 4 at h
    rw [Polynomial.coeff_C_mul,
      show q.coeff 3 = 1 from by rw [← hq_deg]; exact hq_monic.coeff_natDegree, mul_one] at h
    exact h
  rw [hc4] at hp_fac
  have hexp : C 4 * q = C 4 * X ^ 3 + C (-4 * (r 0 + r 1 + r 2)) * X ^ 2 +
      C (4 * (r 0 * r 1 + r 0 * r 2 + r 1 * r 2)) * X + C (-4 * (r 0 * r 1 * r 2)) := by
    apply Eq.symm
    rw [← sub_eq_zero]
    dsimp only [q]
    simp only [map_neg, map_mul, map_add, map_ofNat]
    ring
  rw [hexp] at hp_fac
  have coeff_eq : ∀ n, (C 4 * X ^ 3 + C (-4 * (r 0 + r 1 + r 2)) * X ^ 2 +
        C (4 * (r 0 * r 1 + r 0 * r 2 + r 1 * r 2)) * X + C (-4 * (r 0 * r 1 * r 2))).coeff n =
      (C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆).coeff n := fun n ↦ by
    rw [← hp_fac, hp_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C] at coeff_eq
  have hb₂ : W.b₂ = -4 * (r 0 + r 1 + r 2) := by
    have h := coeff_eq 2; norm_num at h; rw [← h]; ring
  have hb₄ : 2 * W.b₄ = 4 * (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) := by
    have h := coeff_eq 1; norm_num at h; exact h.symm
  have hb₆ : W.b₆ = -4 * (r 0 * r 1 * r 2) := by
    have h := coeff_eq 0; norm_num at h; rw [← h]; ring
  have hdiscr := W.twoTorsionPolynomial_discr
  simp only [WeierstrassCurve.twoTorsionPolynomial, Cubic.discr] at hdiscr
  have h16 : 16 * (4 * (r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)) ^ 2 = 16 * W.Δ := by
    rw [← hdiscr, hb₂, hb₄, hb₆]
    ring
  exact mul_left_cancel₀ (by norm_num : (16 : F) ≠ 0) h16

private lemma prod_sub_perm_fin_three {F : Type*} [CommRing F]
    (π : Equiv.Perm (Fin 3)) (x y : Fin 3 → F) :
    (x (π 0) - x (π 1)) * (x (π 0) - x (π 2)) * (x (π 1) - x (π 2)) *
        ((y 0 - y 1) * (y 0 - y 2) * (y 1 - y 2)) =
      (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2) *
        ((y (π 0) - y (π 1)) * (y (π 0) - y (π 2)) * (y (π 1) - y (π 2))) := by
  have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
  have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
  have hfin : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a ↦ by fin_cases a <;> simp
  rcases hfin (π 0) with h0 | h0 | h0 <;>
    rcases hfin (π 1) with h1 | h1 | h1 <;>
    rcases hfin (π 2) with h2 | h2 | h2 <;>
    simp only [h0, h1, h2] at h01 h02 h12 ⊢ <;>
    first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 | ring

private lemma odd_zsmul_eq_self_of_two_torsion {G : Type*} [AddCommGroup G]
    {P : G} (h2 : (2 : ℤ) • P = 0) (k : ℕ) : ((2 * k + 1 : ℕ) : ℤ) • P = P := by
  rw [show ((2 * k + 1 : ℕ) : ℤ) = (k : ℤ) * 2 + 1 by push_cast; ring, add_zsmul, mul_zsmul,
    one_zsmul, h2, smul_zero, zero_add]

private abbrev TwoTorsionNonzero (W : WeierstrassCurve ℚ) :=
  {P : (W⁄(AlgebraicClosure ℚ)).toAffine.Point //
    P ∈ AddSubgroup.torsionBy (W⁄(AlgebraicClosure ℚ)).toAffine.Point (2 : ℤ) ∧ P ≠ 0}

private def twoTorsionX (W : WeierstrassCurve ℚ) (P : TwoTorsionNonzero W) :
    AlgebraicClosure ℚ :=
  (exists_some_of_mem_twoTorsion_ne_zero P.1 P.2.1 P.2.2).choose

private lemma twoTorsionX_spec (W : WeierstrassCurve ℚ) (P : TwoTorsionNonzero W) :
    ∃ y h, P.1 = .some (twoTorsionX W P) y h ∧
      2 * y = -((W⁄(AlgebraicClosure ℚ)).toAffine.a₁ * twoTorsionX W P +
        (W⁄(AlgebraicClosure ℚ)).toAffine.a₃) ∧
      (W⁄(AlgebraicClosure ℚ)).twoTorsionPolynomial.toPoly.IsRoot (twoTorsionX W P) :=
  (exists_some_of_mem_twoTorsion_ne_zero P.1 P.2.1 P.2.2).choose_spec

private lemma twoTorsionX_injective (W : WeierstrassCurve ℚ)
    {b : Fin 3 → TwoTorsionNonzero W} (hb : Function.Injective b) :
    Function.Injective fun i ↦ twoTorsionX W (b i) := by
  intro i j hij
  obtain ⟨y₁, h₁, hp₁, hy₁, _⟩ := twoTorsionX_spec W (b i)
  obtain ⟨y₂, h₂, hp₂, hy₂, _⟩ := twoTorsionX_spec W (b j)
  have hyeq : y₁ = y₂ := mul_left_cancel₀ (by norm_num : (2 : AlgebraicClosure ℚ) ≠ 0) (by
    rw [hy₁, hy₂]
    exact congrArg (fun t ↦ -((W⁄(AlgebraicClosure ℚ)).toAffine.a₁ * t +
      (W⁄(AlgebraicClosure ℚ)).toAffine.a₃)) hij)
  subst hyeq
  have hPe : (b i).1 = (b j).1 := by
    rw [hp₁, hp₂]
    exact (by
      rintro x _ h h' rfl; rfl : ∀ {x x' : AlgebraicClosure ℚ}
        (h : (W⁄(AlgebraicClosure ℚ)).toAffine.Nonsingular x y₁)
        (h' : (W⁄(AlgebraicClosure ℚ)).toAffine.Nonsingular x' y₁), x = x' →
        WeierstrassCurve.Affine.Point.some x y₁ h =
          WeierstrassCurve.Affine.Point.some x' y₁ h') h₁ h₂ hij
  exact hb (Subtype.ext hPe)

private lemma sq_prod_twoTorsionX_eq_Δ (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {b : Fin 3 → TwoTorsionNonzero W} (hb : Function.Injective b) :
    (4 * (twoTorsionX W (b 0) - twoTorsionX W (b 1)) *
        (twoTorsionX W (b 0) - twoTorsionX W (b 2)) *
        (twoTorsionX W (b 1) - twoTorsionX W (b 2))) ^ 2 =
      algebraMap ℚ (AlgebraicClosure ℚ) W.Δ := by
  rw [← WeierstrassCurve.map_Δ W (algebraMap ℚ (AlgebraicClosure ℚ))]
  exact sq_prod_twoTorsion_roots (W⁄(AlgebraicClosure ℚ)) (fun i ↦ twoTorsionX W (b i))
    (twoTorsionX_injective W hb) fun i ↦ by
      obtain ⟨_, _, _, _, hr⟩ := twoTorsionX_spec W (b i)
      exact hr

private lemma mapEquiv_twoTorsionX (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (P Q : TwoTorsionNonzero W)
    (hPQ : WeierstrassCurve.Affine.Point.mapEquiv W σ P.1 = Q.1) :
    σ (twoTorsionX W P) = twoTorsionX W Q := by
  obtain ⟨y, h, hp, _, _⟩ := twoTorsionX_spec W P
  obtain ⟨y', h', hp', _, _⟩ := twoTorsionX_spec W Q
  rw [hp, hp', WeierstrassCurve.Affine.Point.mapEquiv_apply,
    WeierstrassCurve.Affine.Point.map_some] at hPQ
  exact (WeierstrassCurve.Affine.Point.some.inj hPQ).1

/-- Every elliptic curve over `ℚ` has exactly `3` nonzero `2`-torsion points over `ℚ̄`. -/
private theorem natCard_twoTorsionNonzero (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Nat.card (TwoTorsionNonzero W) = 3 := by
  let Ω := AlgebraicClosure ℚ
  let T := AddSubgroup.torsionBy (W⁄Ω).toAffine.Point (2 : ℤ)
  have hcard_T : Nat.card T = 4 := by
    simpa [T] using WeierstrassCurve.natCard_torsionBy (W⁄Ω) (by norm_num : ((2 : ℤ) : Ω) ≠ 0)
  have : Finite T := Nat.finite_of_card_ne_zero (by rw [hcard_T]; norm_num)
  let : Fintype T := Fintype.ofFinite T
  let equivS : TwoTorsionNonzero W ≃ {x : T // x ≠ 0} :=
    { toFun := fun ⟨P, hP, h0⟩ ↦ ⟨⟨P, hP⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, fun h ↦ hx (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : Fintype.card {x : T // x ≠ 0} = 3 := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ← Nat.card_eq_fintype_card, hcard_T]
  rw [Nat.card_congr equivS, Nat.card_eq_fintype_card, h1]

/-- The `2`-torsion `x`-difference product ratio is Galois-invariant under an equivariant map. -/
private theorem galois_fixed_div_prod_twoTorsionX
    {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic]
    (b₁ : Fin 3 ≃ TwoTorsionNonzero W₁) (b₂ : Fin 3 ≃ TwoTorsionNonzero W₂)
    (f : (W₁⁄(AlgebraicClosure ℚ)).toAffine.Point →
      (W₂⁄(AlgebraicClosure ℚ)).toAffine.Point)
    (hb₂ : ∀ i, (b₂ i).1 = f (b₁ i).1)
    (hgal_comm : ∀ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
        (P : (W₁⁄(AlgebraicClosure ℚ)).toAffine.Point),
      f (WeierstrassCurve.Affine.Point.mapEquiv W₁ σ P) =
        WeierstrassCurve.Affine.Point.mapEquiv W₂ σ (f P)) :
    let r₁ : Fin 3 → AlgebraicClosure ℚ := fun i ↦ twoTorsionX W₁ (b₁ i)
    let r₂ : Fin 3 → AlgebraicClosure ℚ := fun i ↦ twoTorsionX W₂ (b₂ i)
    let δ₁ : AlgebraicClosure ℚ := 4 * (r₁ 0 - r₁ 1) * (r₁ 0 - r₁ 2) * (r₁ 1 - r₁ 2)
    let δ₂ : AlgebraicClosure ℚ := 4 * (r₂ 0 - r₂ 1) * (r₂ 0 - r₂ 2) * (r₂ 1 - r₂ 2)
    δ₁ ≠ 0 → ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ (δ₂ / δ₁) = δ₂ / δ₁ := by
  intro r₁ r₂ δ₁ δ₂ hδ₁_ne0 σ
  let gS₁ : TwoTorsionNonzero W₁ → TwoTorsionNonzero W₁ := fun P ↦
    ⟨WeierstrassCurve.Affine.Point.mapEquiv W₁ σ P.1,
      by
        change (2 : ℤ) • WeierstrassCurve.Affine.Point.mapEquiv W₁ σ P.1 = 0
        rw [← map_zsmul, show (2 : ℤ) • P.1 = 0 from P.2.1, map_zero],
      fun h0 ↦ P.2.2 ((WeierstrassCurve.Affine.Point.mapEquiv W₁ σ).injective
        (by rwa [map_zero]))⟩
  have hgS₁_inj : Function.Injective gS₁ := fun P Q hPQ ↦ Subtype.ext
    ((WeierstrassCurve.Affine.Point.mapEquiv W₁ σ).injective (congrArg Subtype.val hPQ))
  let π₁ : Equiv.Perm (Fin 3) := Equiv.ofBijective (fun i ↦ b₁.symm (gS₁ (b₁ i)))
    (Finite.injective_iff_bijective.mp (b₁.symm.injective.comp (hgS₁_inj.comp b₁.injective)))
  have hπ₁_spec : ∀ i, WeierstrassCurve.Affine.Point.mapEquiv W₁ σ (b₁ i).1 = (b₁ (π₁ i)).1 :=
    fun i ↦ by
      change (gS₁ (b₁ i)).1 = (b₁ (b₁.symm (gS₁ (b₁ i)))).1
      rw [b₁.apply_symm_apply]
  have hπ₂_spec : ∀ i, WeierstrassCurve.Affine.Point.mapEquiv W₂ σ (b₂ i).1 = (b₂ (π₁ i)).1 :=
    fun i ↦ by
      rw [hb₂ i, hb₂ (π₁ i), ← hgal_comm σ (b₁ i).1, hπ₁_spec i]
  have hr₁_perm : ∀ i, σ (r₁ i) = r₁ (π₁ i) :=
    fun i ↦ mapEquiv_twoTorsionX W₁ σ (b₁ i) (b₁ (π₁ i)) (hπ₁_spec i)
  have hr₂_perm : ∀ i, σ (r₂ i) = r₂ (π₁ i) :=
    fun i ↦ mapEquiv_twoTorsionX W₂ σ (b₂ i) (b₂ (π₁ i)) (hπ₂_spec i)
  have hmul_eq : σ δ₂ * δ₁ = δ₂ * σ δ₁ := by
    dsimp only [δ₁, δ₂]
    simp only [map_mul, map_sub, map_ofNat, hr₁_perm, hr₂_perm]
    linear_combination (16 : AlgebraicClosure ℚ) * prod_sub_perm_fin_three π₁ r₂ r₁
  have hσδ₁_ne0 : σ δ₁ ≠ 0 := fun h0 ↦ hδ₁_ne0 (σ.injective (by simpa using h0))
  rw [map_div₀, div_eq_div_iff hσδ₁_ne0 hδ₁_ne0]
  exact hmul_eq

/-- Any odd-degree `ℚ`-isogeny `φ : W₁ ⟶ W₂` makes `W₂.Δ` a square multiple of `W₁.Δ`. -/
theorem exists_sq_mul_Δ_eq_of_odd_degree_isogeny {W₁ W₂ : WeierstrassCurve ℚ}
    [W₁.IsElliptic] [W₂.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine)
    (hodd : Odd φ.degree) :
    ∃ c : ℚˣ, W₂.Δ = (c : ℚ) ^ 2 * W₁.Δ := by
  let Ω := AlgebraicClosure ℚ
  have : IsGalois ℚ Ω := inferInstance
  let φbar : Isogeny (W₁⁄Ω).toAffine (W₂⁄Ω).toAffine := φ.baseChange Ω
  let f : Isogeny.Hom (W₁⁄Ω).toAffine (W₂⁄Ω).toAffine := Isogeny.Hom.ofIsogeny φbar
  let g : Isogeny.Hom (W₂⁄Ω).toAffine (W₁⁄Ω).toAffine := Isogeny.Hom.ofIsogeny φbar.dual
  have hdeg : φbar.degree = φ.degree := Isogeny.degree_map φ (algebraMap ℚ Ω)
  have : CharZero φbar.fieldPullback.fieldRange := inferInstance
  have : Algebra.IsSeparable φbar.fieldPullback.fieldRange (W₁⁄Ω).toAffine.FunctionField :=
    inferInstance
  have : CharZero φbar.dual.fieldPullback.fieldRange := inferInstance
  have : Algebra.IsSeparable φbar.dual.fieldPullback.fieldRange (W₂⁄Ω).toAffine.FunctionField :=
    inferInstance
  let T₁ := AddSubgroup.torsionBy (W₁⁄Ω).toAffine.Point (2 : ℤ)
  let T₂ := AddSubgroup.torsionBy (W₂⁄Ω).toAffine.Point (2 : ℤ)
  have hf_zsmul : ∀ (n : ℤ) P, f.pointMap (n • P) = n • f.pointMap P := fun n P ↦ by
    simp only [f, Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom, map_zsmul]
  have hg_zsmul : ∀ (n : ℤ) Q, g.pointMap (n • Q) = n • g.pointMap Q := fun n Q ↦ by
    simp only [g, Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom, map_zsmul]
  have hf_mem : ∀ {P}, P ∈ T₁ → f.pointMap P ∈ T₂ := fun {P} hP ↦ by
    change (2 : ℤ) • f.pointMap P = 0
    rw [← hf_zsmul, show (2 : ℤ) • P = 0 from hP, Isogeny.Hom.pointMap_zero]
  have hg_mem : ∀ {Q}, Q ∈ T₂ → g.pointMap Q ∈ T₁ := fun {Q} hQ ↦ by
    change (2 : ℤ) • g.pointMap Q = 0
    rw [← hg_zsmul, show (2 : ℤ) • Q = 0 from hQ, Isogeny.Hom.pointMap_zero]
  obtain ⟨k, hk⟩ := hodd
  have hgf : ∀ {P}, P ∈ T₁ → g.pointMap (f.pointMap P) = P := fun {P} hP ↦ by
    have hdual : g.comp f = (φbar.degree : ℤ) • Isogeny.Hom.id (W₁⁄Ω).toAffine := by
      rw [show g = f.dual from (Isogeny.Hom.dual_ofIsogeny φbar).symm,
        Isogeny.Hom.dual_comp_self, Isogeny.Hom.degree_ofIsogeny, natCast_zsmul]
    rw [← Isogeny.Hom.comp_pointMap, hdual, Isogeny.Hom.zsmul_pointMap, Isogeny.Hom.id_pointMap,
      hdeg, hk]
    exact odd_zsmul_eq_self_of_two_torsion hP k
  have hfg : ∀ {Q}, Q ∈ T₂ → f.pointMap (g.pointMap Q) = Q := fun {Q} hQ ↦ by
    have hdual : f.comp g = (φbar.degree : ℤ) • Isogeny.Hom.id (W₂⁄Ω).toAffine := by
      rw [show g = f.dual from (Isogeny.Hom.dual_ofIsogeny φbar).symm,
        Isogeny.Hom.comp_dual_self, Isogeny.Hom.degree_ofIsogeny, natCast_zsmul]
    rw [← Isogeny.Hom.comp_pointMap, hdual, Isogeny.Hom.zsmul_pointMap, Isogeny.Hom.id_pointMap,
      hdeg, hk]
    exact odd_zsmul_eq_self_of_two_torsion hQ k
  have hf_ne0 : ∀ {P}, P ∈ T₁ → P ≠ 0 → f.pointMap P ≠ 0 := fun {P} hP h0 hf0 ↦
    h0 ((hgf hP).symm.trans (by rw [hf0, Isogeny.Hom.pointMap_zero]))
  have hg_ne0 : ∀ {Q}, Q ∈ T₂ → Q ≠ 0 → g.pointMap Q ≠ 0 := fun {Q} hQ h0 hg0 ↦
    h0 ((hfg hQ).symm.trans (by rw [hg0, Isogeny.Hom.pointMap_zero]))
  let S₁ := TwoTorsionNonzero W₁
  let S₂ := TwoTorsionNonzero W₂
  have hcard_S₁ : Nat.card S₁ = 3 := natCard_twoTorsionNonzero W₁
  have : Finite S₁ := Nat.finite_of_card_ne_zero (by rw [hcard_S₁]; norm_num)
  let : Fintype S₁ := Fintype.ofFinite S₁
  have hcard_S₁' : Fintype.card S₁ = 3 := by rw [← Nat.card_eq_fintype_card, hcard_S₁]
  let b₁ : Fin 3 ≃ S₁ := (Fintype.equivFinOfCardEq hcard_S₁').symm
  let Φ : S₁ ≃ S₂ :=
    { toFun := fun P ↦ ⟨f.pointMap P.1, hf_mem P.2.1, hf_ne0 P.2.1 P.2.2⟩
      invFun := fun Q ↦ ⟨g.pointMap Q.1, hg_mem Q.2.1, hg_ne0 Q.2.1 Q.2.2⟩
      left_inv := fun P ↦ Subtype.ext (hgf P.2.1)
      right_inv := fun Q ↦ Subtype.ext (hfg Q.2.1) }
  let b₂ : Fin 3 ≃ S₂ := b₁.trans Φ
  let r₁ : Fin 3 → Ω := fun i ↦ twoTorsionX W₁ (b₁ i)
  let r₂ : Fin 3 → Ω := fun i ↦ twoTorsionX W₂ (b₂ i)
  let δ₁ : Ω := 4 * (r₁ 0 - r₁ 1) * (r₁ 0 - r₁ 2) * (r₁ 1 - r₁ 2)
  let δ₂ : Ω := 4 * (r₂ 0 - r₂ 1) * (r₂ 0 - r₂ 2) * (r₂ 1 - r₂ 2)
  have hδ₁_sq : δ₁ ^ 2 = algebraMap ℚ Ω W₁.Δ := sq_prod_twoTorsionX_eq_Δ W₁ b₁.injective
  have hδ₂_sq : δ₂ ^ 2 = algebraMap ℚ Ω W₂.Δ := sq_prod_twoTorsionX_eq_Δ W₂ b₂.injective
  have hδ₁_ne0 : δ₁ ≠ 0 := fun h0 ↦ by
    have hΔ0 : algebraMap ℚ Ω W₁.Δ = 0 := by rw [← hδ₁_sq, h0, zero_pow (by norm_num)]
    exact W₁.isUnit_Δ.ne_zero ((algebraMap ℚ Ω).injective (by simpa using hΔ0))
  have hgal_comm : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (P : (W₁⁄Ω).toAffine.Point),
      f.pointMap (WeierstrassCurve.Affine.Point.mapEquiv W₁ σ P) =
        WeierstrassCurve.Affine.Point.mapEquiv W₂ σ (f.pointMap P) := fun σ P ↦ by
    have hf₀ : f = (Isogeny.Hom.ofIsogeny φ).map (algebraMap ℚ Ω) := by
      dsimp only [f, φbar, Isogeny.baseChange]
      exact (Isogeny.Hom.ofIsogeny_map φ (algebraMap ℚ Ω)).symm
    rw [WeierstrassCurve.Affine.Point.mapEquiv_apply, WeierstrassCurve.Affine.Point.mapEquiv_apply,
      hf₀]
    exact Isogeny.Hom.pointMap_map_algebraMap_map (Isogeny.Hom.ofIsogeny φ) σ.toAlgHom P
  have hfixed : ∀ σ : Ω ≃ₐ[ℚ] Ω, σ (δ₂ / δ₁) = δ₂ / δ₁ :=
    galois_fixed_div_prod_twoTorsionX b₁ b₂ f.pointMap (fun _ ↦ rfl) hgal_comm hδ₁_ne0
  have hmem_bot : δ₂ / δ₁ ∈ (⊥ : IntermediateField ℚ Ω) := by
    rw [← IntermediateField.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ Ω),
      IntermediateField.fixingSubgroup_bot]
    exact fun σ ↦ hfixed σ.1
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hmem_bot
  have hc_ne0 : c ≠ 0 := fun h0 ↦ by
    have hc0 : δ₂ / δ₁ = 0 := by rw [← hc, h0, map_zero]
    rw [div_eq_zero_iff] at hc0
    rcases hc0 with hδ₂ | hδ₁
    · have hΔ0 : algebraMap ℚ Ω W₂.Δ = 0 := by rw [← hδ₂_sq, hδ₂, zero_pow (by norm_num)]
      exact W₂.isUnit_Δ.ne_zero ((algebraMap ℚ Ω).injective (by simpa using hΔ0))
    · exact hδ₁_ne0 hδ₁
  refine ⟨Units.mk0 c hc_ne0, ?_⟩
  apply (algebraMap ℚ Ω).injective
  rw [map_mul, map_pow, Units.val_mk0, hc, ← hδ₂_sq, ← hδ₁_sq, div_pow,
    div_mul_cancel₀ _ (pow_ne_zero 2 hδ₁_ne0)]

/-- Any Mazur–Kenku degree that is not in the even list `{2, 4, 6, 8, 10, 12, 14, 16, 18}` is odd.
-/
theorem odd_of_mem_mazurKenku_not_even (n : ℕ)
    (hn1 : n ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
      21, 25, 27, 37, 43, 67, 163} : Finset ℕ))
    (hn2 : n ∉ ({2, 4, 6, 8, 10, 12, 14, 16, 18} : Finset ℕ)) : Odd n := by
  revert hn2
  fin_cases hn1 <;> decide

end SelmerCompanions

end
