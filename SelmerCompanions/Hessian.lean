module

public import SelmerCompanions.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Line

/-!
# Hessian Curves and the 3-Torsion Isomorphism

This file proves the algebraic invariance properties of `SelmerCompanions.hessian` (Remark 3.2),
the discriminant identity `Δ(hessian W) = -110592 * W.c₄^6 * W.Δ`, the identification
`(E_qt q t).hessian ≅ H_qt q t`, and Proposition 3.6 (`prop_tors_isom`).
-/

public section

noncomputable section

open TauCeti
open scoped WeierstrassCurve Classical

namespace SelmerCompanions

section Algebraic

/-- **Remark 3.2 (invariance under admissible variable changes).**
Changing variables on `W` by `C = (u, r, s, t)` changes `hessian W` by `(u^3, 0, 0, 0)`. -/
theorem hessian_smul {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (C : WeierstrassCurve.VariableChange R) :
    hessian (C • W) =
      (⟨C.u ^ 3, 0, 0, 0⟩ : WeierstrassCurve.VariableChange R) • hessian W := by
  rw [hessian, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_c₆,
    WeierstrassCurve.variableChange_def]
  simp only [hessian, ← inv_pow, Units.val_pow_eq_pow_val]
  ext <;> simp <;> ring

/-- Mapping a Weierstrass curve along a ring homomorphism commutes with `hessian`. -/
theorem hessian_map {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve R)
    (f : R →+* S) :
    hessian (W.map f) = (hessian W).map f := by
  rw [hessian, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, hessian]
  ext <;> simp [WeierstrassCurve.map, map_ofNat, map_mul, map_pow]

/-- Base change commutes with `hessian`. -/
theorem hessian_baseChange {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (W : WeierstrassCurve R) :
    hessian (W⁄S) = (hessian W)⁄S :=
  hessian_map W (algebraMap R S)

/-- Standard discriminant identity `1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2`. -/
theorem mul_Δ_eq_c₄_cube_sub_c₆_sq {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₈, WeierstrassCurve.b₆, WeierstrassCurve.b₄, WeierstrassCurve.b₂]
  ring

/-- The discriminant of `hessian W` is `-110592 * W.c₄ ^ 6 * W.Δ`. -/
theorem Δ_hessian {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    (hessian W).Δ = -110592 * W.c₄ ^ 6 * W.Δ := by
  have h1 := mul_Δ_eq_c₄_cube_sub_c₆_sq W
  have h2 : (hessian W).Δ = 64 * W.c₄ ^ 6 * (W.c₆ ^ 2 - W.c₄ ^ 3) := by
    simp only [hessian, WeierstrassCurve.Δ, WeierstrassCurve.b₈, WeierstrassCurve.b₆,
      WeierstrassCurve.b₄, WeierstrassCurve.b₂]
    ring
  linear_combination h2 + 64 * W.c₄ ^ 6 * h1

/-- If `W` is elliptic over a characteristic zero field with `W.c₄ ≠ 0`, then `hessian W` is
elliptic. -/
theorem isElliptic_hessian {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] (hc4 : W.c₄ ≠ 0) :
    (hessian W).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, Δ_hessian]
  refine isUnit_iff_ne_zero.mpr ?_
  have hc : (-110592 : K) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero 6 hc4)) W.isUnit_Δ.ne_zero

/-- For `q ≠ 0`, `hessian (E_qt q t)` is explicitly isomorphic to `H_qt q t`. -/
theorem hessian_E_qt {q t : ℚ} (hq : q ≠ 0) :
    hessian (E_qt q t) =
      (⟨(Units.mk0 (8 * q ^ 2) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq)))⁻¹,
        0, 0, 0⟩ : WeierstrassCurve.VariableChange ℚ) • H_qt q t := by
  ext <;>
    simp only [hessian, E_qt, H_qt, WeierstrassCurve.variableChange_def, WeierstrassCurve.c₄,
      WeierstrassCurve.c₆, WeierstrassCurve.b₆, WeierstrassCurve.b₄, WeierstrassCurve.b₂,
      inv_inv, Units.val_mk0] <;>
    ring

/-- The `c₄`-invariant of `hessian W` is `16 * (W.c₄ ^ 3 - 6912 * W.Δ)`. -/
theorem c₄_hessian {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    (hessian W).c₄ = 16 * (W.c₄ ^ 3 - 6912 * W.Δ) := by
  have h1 := mul_Δ_eq_c₄_cube_sub_c₆_sq W
  have h2 : (hessian W).c₄ = 64 * W.c₆ ^ 2 - 48 * W.c₄ ^ 3 := by
    simp only [hessian, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  linear_combination h2 + 64 * h1

/-- Rational formula for `(hessian W).j` in terms of `W.j` in characteristic zero. -/
theorem j_hessian {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] [(hessian W).IsElliptic] (hc4 : W.c₄ ≠ 0) :
    (hessian W).j = -(W.j - 6912) ^ 3 / (27 * W.j ^ 2) := by
  rw [WeierstrassCurve.j_eq (hessian W), WeierstrassCurve.j_eq W,
    c₄_hessian, Δ_hessian, inv_mul_eq_div, inv_mul_eq_div]
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have h27 : (27 : K) ≠ 0 := by norm_num
  have hden : (-110592 : K) * W.c₄ ^ 6 * W.Δ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 hc4)) hΔ
  field_simp [hΔ, hc4, h27, hden]
  ring

/-- The `c₄`-invariant of `E_{q,t}` is `16 q³ (q - 9)`. -/
theorem E_qt_c₄ (q t : ℚ) : (E_qt q t).c₄ = 16 * q ^ 3 * (q - 9) := by
  simp only [E_qt, WeierstrassCurve.c₄, WeierstrassCurve.b₄, WeierstrassCurve.b₂]
  ring

/-- Exact discriminant formula for `E_{q,t}`. -/
theorem Δ_E_qt (q t : ℚ) :
    (E_qt q t).Δ =
      (16 / 27 : ℚ) * q ^ 9 * (4 * (q - 9) ^ 3 - q * (2 * q - 27 + 81 * q * t) ^ 2) := by
  simp only [E_qt, WeierstrassCurve.Δ, WeierstrassCurve.b₈, WeierstrassCurve.b₆,
    WeierstrassCurve.b₄, WeierstrassCurve.b₂]
  ring

/-- The discriminant ratio `Δ(H_{q,t}) / Δ(E_{q,t})` equals `-3 * (3(q-9)³/q³)²`. -/
theorem Δ_H_qt_eq_mul_Δ_E_qt {q t : ℚ} (hq : q ≠ 0) :
    (H_qt q t).Δ = -3 * (3 * (q - 9) ^ 3 / q ^ 3) ^ 2 * (E_qt q t).Δ := by
  simp only [H_qt, E_qt, WeierstrassCurve.Δ, WeierstrassCurve.b₈, WeierstrassCurve.b₆,
    WeierstrassCurve.b₄, WeierstrassCurve.b₂]
  field_simp [hq]
  ring

/-- Rational formula for `j(E_{q,t})` for `q ≠ 0`. -/
theorem j_E_qt {q t : ℚ} (hq : q ≠ 0) [(E_qt q t).IsElliptic] :
    (E_qt q t).j =
      6912 * (q - 9) ^ 3 / (4 * (q - 9) ^ 3 - q * (2 * q - 27 + 81 * q * t) ^ 2) := by
  rw [WeierstrassCurve.j_eq, E_qt_c₄, Δ_E_qt, inv_mul_eq_div]
  have hden : (4 * (q - 9) ^ 3 - q * (2 * q - 27 + 81 * q * t) ^ 2 : ℚ) ≠ 0 := by
    intro h0
    apply (E_qt q t).isUnit_Δ.ne_zero
    rw [Δ_E_qt, h0]
    ring
  field_simp [hq, hden]
  ring

end Algebraic

section ShortWeierstrassTorsion

private lemma three_smul_eq_dbl_eq_neg {G : Type*} [AddCommGroup G] {P : G}
    (h3 : (3 : ℕ) • P = 0) : P + P = -P := by
  have hsum : (3 : ℕ) • P = (P + P) + P := by module
  rw [h3] at hsum
  exact eq_neg_of_add_eq_zero_left hsum.symm

private lemma short_c₄ {F : Type*} [Field F] {W : WeierstrassCurve F}
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) : W.c₄ = -48 * W.a₄ := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    ha₁, ha₂, ha₃]
  ring

private lemma short_c₆ {F : Type*} [Field F] {W : WeierstrassCurve F}
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) : W.c₆ = -864 * W.a₆ := by
  simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, ha₁, ha₂, ha₃]
  ring

private lemma short_y_sq {F : Type*} [Field F] {W : WeierstrassCurve F}
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) {x y : F}
    (heq : W.toAffine.Equation x y) : y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by
  rw [WeierstrassCurve.Affine.equation_iff, ha₁, ha₂, ha₃] at heq
  linear_combination heq

private lemma short_a₆ {F : Type*} [Field F] [CharZero F] {W : WeierstrassCurve F}
    {x : F} (hx₀ : x ≠ 0)
    (hψ : 3 * x ^ 4 + 6 * W.a₄ * x ^ 2 + 12 * W.a₆ * x - W.a₄ ^ 2 = 0) :
    W.a₆ = (W.a₄ ^ 2 - 3 * x ^ 4 - 6 * W.a₄ * x ^ 2) / (12 * x) := by
  have h12 : (12 : F) ≠ 0 := by norm_num
  have hmul : 12 * x * W.a₆ = W.a₄ ^ 2 - 3 * x ^ 4 - 6 * W.a₄ * x ^ 2 := by
    linear_combination hψ
  field_simp [hx₀, h12]
  linear_combination hmul

private lemma short_hessian_Y_ne_negY {F : Type*} [Field F] [CharZero F]
    {W : WeierstrassCurve F} (hc₄ : W.c₄ ≠ 0) {x y : F} (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) :
    (2 * W.c₄ ^ 2 * y / x) ≠
      (hessian W).toAffine.negY (W.c₄ ^ 2 / (12 * x)) (2 * W.c₄ ^ 2 * y / x) := by
  simp only [hessian, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
  intro heqv
  have hzero : 4 * W.c₄ ^ 2 * y / x = 0 := by linear_combination heqv
  rcases div_eq_zero_iff.mp hzero with hnum | hden
  · exact absurd hnum (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc₄)) hy₀)
  · exact hx₀ hden

private lemma equation_hessian_short {F : Type*} [Field F] [CharZero F]
    {W : WeierstrassCurve F}
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) {x y : F} (hx₀ : x ≠ 0)
    (heq : W.toAffine.Equation x y)
    (hψ : 3 * x ^ 4 + 6 * W.a₄ * x ^ 2 + 12 * W.a₆ * x - W.a₄ ^ 2 = 0) :
    (hessian W).toAffine.Equation (W.c₄ ^ 2 / (12 * x)) (2 * W.c₄ ^ 2 * y / x) := by
  have h12 : (12 : F) ≠ 0 := by norm_num
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [hessian, zero_mul, add_zero]
  rw [div_pow, mul_pow, short_y_sq ha₁ ha₂ ha₃ heq, short_c₄ ha₁ ha₂ ha₃,
    short_c₆ ha₁ ha₂ ha₃, short_a₆ hx₀ hψ]
  field_simp [hx₀, h12]
  ring

private lemma nonsingular_hessian_short {F : Type*} [Field F] [CharZero F]
    {W : WeierstrassCurve F} (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (hc₄ : W.c₄ ≠ 0) {x y : F} (hx₀ : x ≠ 0) (hy₀ : y ≠ 0)
    (heq : W.toAffine.Equation x y)
    (hψ : 3 * x ^ 4 + 6 * W.a₄ * x ^ 2 + 12 * W.a₆ * x - W.a₄ ^ 2 = 0) :
    (hessian W).toAffine.Nonsingular (W.c₄ ^ 2 / (12 * x)) (2 * W.c₄ ^ 2 * y / x) := by
  refine ⟨equation_hessian_short ha₁ ha₂ ha₃ hx₀ heq hψ, Or.inr ?_⟩
  rw [WeierstrassCurve.Affine.evalEval_polynomialY]
  simp only [hessian, zero_mul, add_zero]
  exact mul_ne_zero (by norm_num) (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 hc₄)) hy₀) hx₀)

private lemma dblX_hessian_short {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {W : WeierstrassCurve F} (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    {x y : F} (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (heq : W.toAffine.Equation x y)
    (hψ : 3 * x ^ 4 + 6 * W.a₄ * x ^ 2 + 12 * W.a₆ * x - W.a₄ ^ 2 = 0) :
    (hessian W).toAffine.addX (W.c₄ ^ 2 / (12 * x)) (W.c₄ ^ 2 / (12 * x))
        ((hessian W).toAffine.slope (W.c₄ ^ 2 / (12 * x)) (W.c₄ ^ 2 / (12 * x))
          (2 * W.c₄ ^ 2 * y / x) (2 * W.c₄ ^ 2 * y / x)) =
      W.c₄ ^ 2 / (12 * x) := by
  have h12 : (12 : F) ≠ 0 := by norm_num
  have hne := short_hessian_Y_ne_negY hc₄ hx₀ hy₀
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
  have hden_negY : (2 * W.c₄ ^ 2 * y / x) -
      (hessian W).toAffine.negY (W.c₄ ^ 2 / (12 * x)) (2 * W.c₄ ^ 2 * y / x) =
      4 * W.c₄ ^ 2 * y / x := by
    simp only [hessian, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
    ring
  rw [hden_negY]
  simp only [WeierstrassCurve.Affine.addX, hessian, zero_mul, sub_zero, add_zero, div_pow,
    mul_pow]
  rw [short_c₄ ha₁ ha₂ ha₃, short_c₆ ha₁ ha₂ ha₃]
  have ha₄ : W.a₄ ≠ 0 := fun h ↦ hc₄ (by simp [short_c₄ ha₁ ha₂ ha₃, h])
  field_simp [hx₀, hy₀, ha₄, h12]
  rw [short_y_sq ha₁ ha₂ ha₃ heq, short_a₆ hx₀ hψ]
  field_simp [hx₀, h12]
  ring

private lemma short_psi3_of_three_smul {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {W : WeierstrassCurve F} (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (hc₄ : W.c₄ ≠ 0) {x y : F} (h : W.toAffine.Nonsingular x y)
    (h3 : (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ 3 * x ^ 4 + 6 * W.a₄ * x ^ 2 + 12 * W.a₆ * x - W.a₄ ^ 2 = 0 := by
  set P : W.toAffine.Point := .some x y h
  have h2P : (2 : ℕ) • P ≠ 0 := by
    intro h0
    have hP0 : P = 0 := by
      have hsum : (3 : ℕ) • P = (2 : ℕ) • P + P := by module
      rw [h3, h0, zero_add] at hsum
      exact hsum.symm
    exact absurd hP0 (by simp [P])
  have hne : y ≠ W.toAffine.negY x y := fun hy ↦ h2P <| by
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy]
  have hy₀ : y ≠ 0 := fun hy ↦ hne <| by simp [WeierstrassCurve.Affine.negY, ha₁, ha₃, hy]
  have hdbl : P + P = -P := three_smul_eq_dbl_eq_neg h3
  have hx_eq : W.toAffine.addX x x (W.toAffine.slope x x y y) = x := by
    have hadd := WeierstrassCurve.Affine.Point.add_some (hxy := fun hpair ↦ hne hpair.2)
      (h₁ := h) (h₂ := h)
    have hneg := WeierstrassCurve.Affine.Point.neg_some h
    rw [hadd, hneg] at hdbl
    exact (WeierstrassCurve.Affine.Point.some.inj hdbl).1
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne] at hx_eq
  have hnegY : W.toAffine.negY x y = -y := by simp [WeierstrassCurve.Affine.negY, ha₁, ha₃]
  rw [hnegY] at hx_eq
  simp only [WeierstrassCurve.Affine.addX, ha₁, ha₂, zero_mul, sub_zero, mul_zero,
    add_zero] at hx_eq
  have hy₂ := short_y_sq ha₁ ha₂ ha₃ h.left
  have hψ : 3 * x ^ 4 + 6 * W.a₄ * x ^ 2 + 12 * W.a₆ * x - W.a₄ ^ 2 = 0 := by
    have hden : 2 * y ≠ 0 := mul_ne_zero (by norm_num) hy₀
    have hsq : (3 * x ^ 2 + W.a₄) ^ 2 = 12 * x * y ^ 2 := by
      field_simp [hden] at hx_eq
      linear_combination hx_eq
    linear_combination -hsq - 12 * x * hy₂
  have hx₀ : x ≠ 0 := by
    intro hx
    rw [hx] at hψ
    have ha₄ : W.a₄ = 0 := sq_eq_zero_iff.mp (neg_eq_zero.mp (by simpa using hψ))
    exact hc₄ (by simp [short_c₄ ha₁ ha₂ ha₃, ha₄])
  exact ⟨hx₀, hy₀, hψ⟩

private lemma short_psi3_of_torsion {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {W : WeierstrassCurve F} (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (hc₄ : W.c₄ ≠ 0) (P : AddSubgroup.torsionBy W.toAffine.Point 3)
    {x y : F} {h : W.toAffine.Nonsingular x y} (hP : (P : W.toAffine.Point) = .some x y h) :
    x ≠ 0 ∧ y ≠ 0 ∧ 3 * x ^ 4 + 6 * W.a₄ * x ^ 2 + 12 * W.a₆ * x - W.a₄ ^ 2 = 0 :=
  short_psi3_of_three_smul ha₁ ha₂ ha₃ hc₄ h
    (by rw [← hP]; exact AddSubgroup.torsionBy.nsmul_iff.mp P.2)

/-- Maps a `3`-torsion point on a short Weierstrass curve `W` to the corresponding `3`-torsion
point on `hessian W` via `(x, y) ↦ (c₄² / (12x), 2 c₄² y / x)`. -/
private noncomputable def shortHessianPointFun {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {W : WeierstrassCurve F} (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (hc₄ : W.c₄ ≠ 0) (P : AddSubgroup.torsionBy W.toAffine.Point 3) :
    (hessian W).toAffine.Point :=
  match (P : W.toAffine.Point) with
  | 0 => 0
  | .some x y h =>
    if h3 : (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0 then
      let info := short_psi3_of_three_smul ha₁ ha₂ ha₃ hc₄ h h3
      .some (W.c₄ ^ 2 / (12 * x)) (2 * W.c₄ ^ 2 * y / x)
        (nonsingular_hessian_short ha₁ ha₂ ha₃ hc₄ info.1 info.2.1 h.left info.2.2)
    else 0

@[simp]
private lemma shortHessianPointFun_zero {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {W : WeierstrassCurve F} (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (hc₄ : W.c₄ ≠ 0) (P : AddSubgroup.torsionBy W.toAffine.Point 3)
    (hP : (P : W.toAffine.Point) = 0) :
    shortHessianPointFun ha₁ ha₂ ha₃ hc₄ P = 0 := by
  unfold shortHessianPointFun
  rw [hP]

private lemma shortHessianPointFun_some {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {W : WeierstrassCurve F} (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (hc₄ : W.c₄ ≠ 0) (P : AddSubgroup.torsionBy W.toAffine.Point 3)
    {x y : F} {h : W.toAffine.Nonsingular x y} (hP : (P : W.toAffine.Point) = .some x y h)
    (hx₀ : x ≠ 0) (hy₀ : y ≠ 0)
    (hψ : 3 * x ^ 4 + 6 * W.a₄ * x ^ 2 + 12 * W.a₆ * x - W.a₄ ^ 2 = 0) :
    shortHessianPointFun ha₁ ha₂ ha₃ hc₄ P =
      .some (W.c₄ ^ 2 / (12 * x)) (2 * W.c₄ ^ 2 * y / x)
        (nonsingular_hessian_short ha₁ ha₂ ha₃ hc₄ hx₀ hy₀ h.left hψ) := by
  unfold shortHessianPointFun
  rw [hP]
  dsimp only
  have h3 : (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0 := by
    rw [← hP]; exact AddSubgroup.torsionBy.nsmul_iff.mp P.2
  split_ifs
  rfl

private lemma three_smul_shortHessianPointFun {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {W : WeierstrassCurve F} (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (hc₄ : W.c₄ ≠ 0) (P : AddSubgroup.torsionBy W.toAffine.Point 3) :
    (3 : ℕ) • shortHessianPointFun ha₁ ha₂ ha₃ hc₄ P = 0 := by
  rcases hP : (P : W.toAffine.Point) with _ | ⟨x, y, h⟩
  · rw [shortHessianPointFun_zero ha₁ ha₂ ha₃ hc₄ P hP, smul_zero]
  · obtain ⟨hx₀, hy₀, hψ⟩ := short_psi3_of_torsion ha₁ ha₂ ha₃ hc₄ P hP
    rw [shortHessianPointFun_some ha₁ ha₂ ha₃ hc₄ P hP hx₀ hy₀ hψ]
    set xH := W.c₄ ^ 2 / (12 * x)
    set yH := 2 * W.c₄ ^ 2 * y / x
    set hnsH := nonsingular_hessian_short ha₁ ha₂ ha₃ hc₄ hx₀ hy₀ h.left hψ
    set Q : (hessian W).toAffine.Point := .some xH yH hnsH
    have hne := short_hessian_Y_ne_negY hc₄ hx₀ hy₀
    have hdblX := dblX_hessian_short ha₁ ha₂ ha₃ hx₀ hy₀ hc₄ h.left hψ
    set x₂ := (hessian W).toAffine.addX xH xH ((hessian W).toAffine.slope xH xH yH yH)
    set y₂ := (hessian W).toAffine.addY xH xH yH ((hessian W).toAffine.slope xH xH yH yH)
    have hadd := WeierstrassCurve.Affine.Point.add_some (hxy := fun hp ↦ hne hp.2)
      (h₁ := hnsH) (h₂ := hnsH)
    obtain ⟨hns₂, hQQ⟩ : ∃ h2 : (hessian W).toAffine.Nonsingular x₂ y₂,
        Q + Q = .some x₂ y₂ h2 := ⟨_, hadd⟩
    have hy2sq : y₂ ^ 2 = yH ^ 2 := by
      have eq1 := hns₂.left
      have eq2 := hnsH.left
      rw [WeierstrassCurve.Affine.equation_iff] at eq1 eq2
      simp only [hessian, zero_mul, add_zero] at eq1 eq2
      rw [hdblX] at eq1
      linear_combination eq1 - eq2
    rcases mul_eq_zero.mp (show (y₂ - yH) * (y₂ + yH) = 0 by linear_combination hy2sq) with
        hypos | hyneg
    · have hQQ' : Q + Q = Q := by
        rw [hQQ]; simp [Q, xH, yH, hdblX, sub_eq_zero.mp hypos]
      have hQ0 : Q = 0 := by
        calc Q = Q + Q - Q := by abel
          _ = Q - Q := by rw [hQQ']
          _ = 0 := sub_self Q
      exact absurd hQ0 (by simp [Q])
    · have hy₂eq : y₂ = (hessian W).toAffine.negY xH yH := by
        simp only [hessian, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
        linear_combination hyneg
      have hQQ' : Q + Q = -Q := by
        rw [hQQ, WeierstrassCurve.Affine.Point.neg_some]
        simp [xH, yH, hdblX, hy₂eq]
      have h3Q : (3 : ℕ) • Q = (Q + Q) + Q := by module
      rw [h3Q, hQQ', neg_add_cancel]

private lemma shortHessianPointFun_neg {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {W : WeierstrassCurve F} (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (hc₄ : W.c₄ ≠ 0) (P : AddSubgroup.torsionBy W.toAffine.Point 3) :
    shortHessianPointFun ha₁ ha₂ ha₃ hc₄ (-P) =
      -shortHessianPointFun ha₁ ha₂ ha₃ hc₄ P := by
  rcases hP : (P : W.toAffine.Point) with _ | ⟨x, y, h⟩
  · have hneg0 : ((-P : AddSubgroup.torsionBy W.toAffine.Point 3) : W.toAffine.Point) = 0 := by
      rw [AddSubgroup.coe_neg, hP]; rfl
    rw [shortHessianPointFun_zero ha₁ ha₂ ha₃ hc₄ (-P) hneg0,
      shortHessianPointFun_zero ha₁ ha₂ ha₃ hc₄ P hP,
      WeierstrassCurve.Affine.Point.neg_zero]
  · obtain ⟨hx₀, hy₀, hψ⟩ := short_psi3_of_torsion ha₁ ha₂ ha₃ hc₄ P hP
    have hnegY : W.toAffine.negY x y = -y := by simp [WeierstrassCurve.Affine.negY, ha₁, ha₃]
    have hneg_ns : W.toAffine.Nonsingular x (-y) :=
      hnegY ▸ (WeierstrassCurve.Affine.nonsingular_neg x y).mpr h
    have hnegP : ((-P : AddSubgroup.torsionBy W.toAffine.Point 3) : W.toAffine.Point) =
        .some x (-y) hneg_ns := by
      rw [AddSubgroup.coe_neg, hP, WeierstrassCurve.Affine.Point.neg_some]
      simp_rw [hnegY]
    rw [shortHessianPointFun_some ha₁ ha₂ ha₃ hc₄ (-P) hnegP hx₀
        (neg_ne_zero.mpr hy₀) hψ,
      shortHessianPointFun_some ha₁ ha₂ ha₃ hc₄ P hP hx₀ hy₀ hψ,
      WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨rfl, by simp only [hessian, WeierstrassCurve.Affine.negY]; ring⟩

private lemma short_X_ne_neg_add_left {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {W : WeierstrassCurve F} (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (P₁ P₂ : AddSubgroup.torsionBy W.toAffine.Point 3)
    {x₁ y₁ : F} {h₁ : W.toAffine.Nonsingular x₁ y₁}
    (hP₁ : (P₁ : W.toAffine.Point) = .some x₁ y₁ h₁)
    {x₂ y₂ : F} {h₂ : W.toAffine.Nonsingular x₂ y₂}
    (hP₂ : (P₂ : W.toAffine.Point) = .some x₂ y₂ h₂)
    (hxeq : x₁ ≠ x₂)
    {x₃ y₃ : F} {h₃ : W.toAffine.Nonsingular x₃ y₃}
    (hP₃ : ((-(P₁ + P₂) : AddSubgroup.torsionBy W.toAffine.Point 3) : W.toAffine.Point) =
      .some x₃ y₃ h₃) :
    x₁ ≠ x₃ := by
  set P₃ : AddSubgroup.torsionBy W.toAffine.Point 3 := -(P₁ + P₂)
  intro hx13
  have hysq : y₁ ^ 2 = y₃ ^ 2 := by
    have e1 := short_y_sq ha₁ ha₂ ha₃ h₁.left
    have e3 := short_y_sq ha₁ ha₂ ha₃ h₃.left
    rw [hx13] at e1
    linear_combination e1 - e3
  rcases mul_eq_zero.mp (show (y₁ - y₃) * (y₁ + y₃) = 0 by linear_combination hysq) with
      hypos | hyneg
  · have hP13 : P₃ = P₁ := Subtype.ext <| by
      rw [hP₁, hP₃, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx13.symm, (sub_eq_zero.mp hypos).symm⟩
    have hP2eq : P₂ = P₁ := by
      have hp : (3 : ℕ) • P₁ = 0 := Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp P₁.2)
      have h3p : (3 : ℕ) • P₁ = P₁ + P₁ + P₁ := by module
      have h123 : -(P₁ + P₂) = P₁ := by simpa [P₃] using hP13
      calc P₂ = P₁ + P₂ - P₁ := by abel
        _ = -P₁ - P₁ := by rw [neg_eq_iff_eq_neg.mp h123]
        _ = (3 : ℕ) • P₁ - P₁ - P₁ := by rw [hp, zero_sub]
        _ = P₁ := by rw [h3p]; abel
    have hc := congrArg Subtype.val hP2eq
    rw [hP₁, hP₂, WeierstrassCurve.Affine.Point.some.injEq] at hc
    exact hxeq hc.1.symm
  · have hP13 : P₃ = -P₁ := Subtype.ext <| by
      rw [hP₃, AddSubgroup.coe_neg, hP₁, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.some.injEq]
      simp only [WeierstrassCurve.Affine.negY, ha₁, ha₃, zero_mul, sub_zero, hx13, true_and]
      linear_combination hyneg
    have hP20 : (P₂ : W.toAffine.Point) = 0 := by
      have h123 : -(P₁ + P₂) = -P₁ := by simpa [P₃] using hP13
      have hP12 : P₁ + P₂ = P₁ := neg_inj.mp h123
      have : P₂ = 0 := add_left_cancel (by simpa using hP12 : P₁ + P₂ = P₁ + 0)
      simp [this]
    rw [hP₂] at hP20
    exact absurd hP20 (by simp)

private lemma shortHessianPointFun_add_of_X_ne {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {W : WeierstrassCurve F} (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (hc₄ : W.c₄ ≠ 0) (P₁ P₂ : AddSubgroup.torsionBy W.toAffine.Point 3)
    {x₁ y₁ : F} {h₁ : W.toAffine.Nonsingular x₁ y₁}
    (hP₁ : (P₁ : W.toAffine.Point) = .some x₁ y₁ h₁)
    {x₂ y₂ : F} {h₂ : W.toAffine.Nonsingular x₂ y₂}
    (hP₂ : (P₂ : W.toAffine.Point) = .some x₂ y₂ h₂)
    (hxeq : x₁ ≠ x₂) :
    shortHessianPointFun ha₁ ha₂ ha₃ hc₄ (P₁ + P₂) =
      shortHessianPointFun ha₁ ha₂ ha₃ hc₄ P₁ +
        shortHessianPointFun ha₁ ha₂ ha₃ hc₄ P₂ := by
  set f := shortHessianPointFun ha₁ ha₂ ha₃ hc₄
  obtain ⟨hx₁₀, hy₁₀, hψ₁⟩ :=
    short_psi3_of_torsion ha₁ ha₂ ha₃ hc₄ P₁ hP₁
  obtain ⟨hx₂₀, hy₂₀, hψ₂⟩ :=
    short_psi3_of_torsion ha₁ ha₂ ha₃ hc₄ P₂ hP₂
  set P₃ : AddSubgroup.torsionBy W.toAffine.Point 3 := -(P₁ + P₂)
  have hP₃ne : (P₃ : W.toAffine.Point) ≠ 0 := by
    intro h0
    have hP2eq : P₂ = -P₁ := eq_neg_of_add_eq_zero_right (neg_eq_zero.mp (Subtype.ext h0))
    have hc := congrArg Subtype.val hP2eq
    rw [AddSubgroup.coe_neg, hP₁, hP₂, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq] at hc
    exact hxeq hc.1.symm
  rcases hP₃ : (P₃ : W.toAffine.Point) with _ | ⟨x₃, y₃, h₃⟩
  · exact absurd hP₃ hP₃ne
  obtain ⟨hx₃₀, hy₃₀, hψ₃⟩ :=
    short_psi3_of_torsion ha₁ ha₂ ha₃ hc₄ P₃ hP₃
  have hx₁₃ : x₁ ≠ x₃ :=
    short_X_ne_neg_add_left ha₁ ha₂ ha₃ P₁ P₂ hP₁ hP₂ hxeq hP₃
  have hx₂₃ : x₂ ≠ x₃ :=
    short_X_ne_neg_add_left ha₁ ha₂ ha₃ P₂ P₁ hP₂ hP₁ hxeq.symm
      (by simpa only [P₃, add_comm] using hP₃)
  set μ := (y₂ - y₁) / (x₂ - x₁)
  set ν := y₁ - μ * x₁
  have hline₁ : y₁ = μ * x₁ + ν := by ring
  have hline₂ : y₂ = μ * x₂ + ν := by
    have hne12 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hxeq)
    dsimp [μ, ν]
    field_simp [hne12]
    ring
  have hline₃ : y₃ = μ * x₃ + ν := by
    have hadd := WeierstrassCurve.Affine.Point.add_some
      (hxy := fun hp ↦ hxeq hp.1) (h₁ := h₁) (h₂ := h₂)
    have hP123 : (P₃ : W.toAffine.Point) =
        -(WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + .some x₂ y₂ h₂) := by
      calc (P₃ : W.toAffine.Point) = -(P₁ + P₂ : W.toAffine.Point) := rfl
        _ = -((P₁ : W.toAffine.Point) + (P₂ : W.toAffine.Point)) := rfl
        _ = _ := by rw [hP₁, hP₂]
    rw [hadd, WeierstrassCurve.Affine.Point.neg_some, hP₃,
      WeierstrassCurve.Affine.Point.some.injEq] at hP123
    have hμeq : W.toAffine.slope x₁ x₂ y₁ y₂ = μ := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hxeq]
      have hne12 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hxeq)
      dsimp [μ]; field_simp [hne12]; ring
    rw [hμeq] at hP123
    rw [hP123.1, hP123.2]
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, ha₁, ha₃, zero_mul, sub_zero, ν]
    ring
  have hQ₁ :=
    shortHessianPointFun_some ha₁ ha₂ ha₃ hc₄ P₁ hP₁ hx₁₀ hy₁₀ hψ₁
  have hQ₂ :=
    shortHessianPointFun_some ha₁ ha₂ ha₃ hc₄ P₂ hP₂ hx₂₀ hy₂₀ hψ₂
  have hQ₃ :=
    shortHessianPointFun_some ha₁ ha₂ ha₃ hc₄ P₃ hP₃ hx₃₀ hy₃₀ hψ₃
  have hxH_ne {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
      W.c₄ ^ 2 / (12 * u) ≠ W.c₄ ^ 2 / (12 * v) := by
    intro h
    have h12 : (12 : F) ≠ 0 := by norm_num
    have hsq : W.c₄ ^ 2 ≠ 0 := pow_ne_zero 2 hc₄
    field_simp [hu, hv, h12, hsq] at h
    exact huv h.symm
  have hyHline (x y : F) (hx₀ : x ≠ 0) (hy : y = μ * x + ν) :
      2 * W.c₄ ^ 2 * y / x = (24 * ν) * (W.c₄ ^ 2 / (12 * x)) + 2 * W.c₄ ^ 2 * μ := by
    rw [hy]
    have h12 : (12 : F) ≠ 0 := by norm_num
    field_simp [hx₀, h12]
    ring
  have hsumQ := WeierstrassCurve.Affine.Point.some_add_some_add_some_eq_zero
    (nonsingular_hessian_short ha₁ ha₂ ha₃ hc₄ hx₁₀ hy₁₀ h₁.left hψ₁)
    (nonsingular_hessian_short ha₁ ha₂ ha₃ hc₄ hx₂₀ hy₂₀ h₂.left hψ₂)
    (nonsingular_hessian_short ha₁ ha₂ ha₃ hc₄ hx₃₀ hy₃₀ h₃.left hψ₃)
    (hxH_ne hx₁₀ hx₂₀ hxeq)
    (hxH_ne hx₁₀ hx₃₀ hx₁₃)
    (hxH_ne hx₂₀ hx₃₀ hx₂₃)
    (hyHline x₁ y₁ hx₁₀ hline₁)
    (hyHline x₂ y₂ hx₂₀ hline₂)
    (hyHline x₃ y₃ hx₃₀ hline₃)
  have hadd_eq : f P₁ + f P₂ = -f P₃ := by
    dsimp [f]
    rw [hQ₁, hQ₂, hQ₃]
    exact eq_neg_of_add_eq_zero_left hsumQ
  have hP_eq : P₁ + P₂ = -P₃ := by simp [P₃]
  rw [hP_eq]
  dsimp [f]
  rw [shortHessianPointFun_neg, hadd_eq]

private lemma shortHessianPointFun_add {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {W : WeierstrassCurve F} (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (hc₄ : W.c₄ ≠ 0) (P₁ P₂ : AddSubgroup.torsionBy W.toAffine.Point 3) :
    shortHessianPointFun ha₁ ha₂ ha₃ hc₄ (P₁ + P₂) =
      shortHessianPointFun ha₁ ha₂ ha₃ hc₄ P₁ +
        shortHessianPointFun ha₁ ha₂ ha₃ hc₄ P₂ := by
  set f := shortHessianPointFun ha₁ ha₂ ha₃ hc₄
  rcases hP₁ : (P₁ : W.toAffine.Point) with _ | ⟨x₁, y₁, h₁⟩
  · have hP10 : P₁ = 0 := Subtype.ext hP₁
    rw [hP10, zero_add]
    dsimp [f]
    rw [shortHessianPointFun_zero ha₁ ha₂ ha₃ hc₄ 0 rfl, zero_add]
  rcases hP₂ : (P₂ : W.toAffine.Point) with _ | ⟨x₂, y₂, h₂⟩
  · have hP20 : P₂ = 0 := Subtype.ext hP₂
    rw [hP20, add_zero]
    dsimp [f]
    rw [shortHessianPointFun_zero ha₁ ha₂ ha₃ hc₄ 0 rfl, add_zero]
  by_cases hxeq : x₁ = x₂
  · have hysq : y₁ ^ 2 = y₂ ^ 2 := by
      have e1 := short_y_sq ha₁ ha₂ ha₃ h₁.left
      have e2 := short_y_sq ha₁ ha₂ ha₃ h₂.left
      rw [hxeq] at e1
      linear_combination e1 - e2
    rcases mul_eq_zero.mp (show (y₁ - y₂) * (y₁ + y₂) = 0 by linear_combination hysq) with
        hyeq | hyneg
    · have hP12 : P₁ = P₂ := Subtype.ext <| by
        rw [hP₁, hP₂, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hxeq, sub_eq_zero.mp hyeq⟩
      rw [← hP12,
        three_smul_eq_dbl_eq_neg (Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp P₁.2)),
        three_smul_eq_dbl_eq_neg (three_smul_shortHessianPointFun ha₁ ha₂ ha₃ hc₄ P₁)]
      exact shortHessianPointFun_neg ha₁ ha₂ ha₃ hc₄ P₁
    · have hy12 : y₂ = -y₁ := by linear_combination hyneg
      have hP12 : P₂ = -P₁ := Subtype.ext <| by
        rw [AddSubgroup.coe_neg, hP₁, hP₂, WeierstrassCurve.Affine.Point.neg_some,
          WeierstrassCurve.Affine.Point.some.injEq]
        simp [WeierstrassCurve.Affine.negY, ha₁, ha₃, hxeq, hy12]
      rw [hP12, add_neg_cancel]
      dsimp [f]
      rw [shortHessianPointFun_zero ha₁ ha₂ ha₃ hc₄ 0 rfl,
        shortHessianPointFun_neg, add_neg_cancel]
  · exact shortHessianPointFun_add_of_X_ne ha₁ ha₂ ha₃ hc₄ P₁ P₂ hP₁ hP₂ hxeq

/-- Group homomorphism `W[3] →+ (hessian W)[3]` on a short Weierstrass curve `W`. -/
private noncomputable def shortHessianHom {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {W : WeierstrassCurve F} (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (hc₄ : W.c₄ ≠ 0) :
    AddSubgroup.torsionBy W.toAffine.Point 3 →+
      AddSubgroup.torsionBy (hessian W).toAffine.Point 3 where
  toFun P := ⟨shortHessianPointFun ha₁ ha₂ ha₃ hc₄ P,
    AddSubgroup.torsionBy.nsmul_iff.mpr
      (three_smul_shortHessianPointFun ha₁ ha₂ ha₃ hc₄ P)⟩
  map_zero' := Subtype.ext (shortHessianPointFun_zero ha₁ ha₂ ha₃ hc₄ 0 rfl)
  map_add' P Q := Subtype.ext (shortHessianPointFun_add ha₁ ha₂ ha₃ hc₄ P Q)

private lemma shortHessianHom_injective {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {W : WeierstrassCurve F} (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (hc₄ : W.c₄ ≠ 0) :
    Function.Injective (shortHessianHom ha₁ ha₂ ha₃ hc₄) := by
  intro P₁ P₂ heq
  have hcoe := congrArg Subtype.val heq
  rcases hP₁ : (P₁ : W.toAffine.Point) with _ | ⟨x₁, y₁, h₁⟩
  · rcases hP₂ : (P₂ : W.toAffine.Point) with _ | ⟨x₂, y₂, h₂⟩
    · exact Subtype.ext (hP₁.trans hP₂.symm)
    · obtain ⟨hx₂₀, hy₂₀, hψ₂⟩ :=
        short_psi3_of_torsion ha₁ ha₂ ha₃ hc₄ P₂ hP₂
      dsimp [shortHessianHom] at hcoe
      rw [shortHessianPointFun_zero ha₁ ha₂ ha₃ hc₄ P₁ hP₁,
        shortHessianPointFun_some ha₁ ha₂ ha₃ hc₄
          P₂ hP₂ hx₂₀ hy₂₀ hψ₂] at hcoe
      exact absurd hcoe.symm (by simp)
  · rcases hP₂ : (P₂ : W.toAffine.Point) with _ | ⟨x₂, y₂, h₂⟩
    · obtain ⟨hx₁₀, hy₁₀, hψ₁⟩ :=
        short_psi3_of_torsion ha₁ ha₂ ha₃ hc₄ P₁ hP₁
      dsimp [shortHessianHom] at hcoe
      rw [shortHessianPointFun_some ha₁ ha₂ ha₃ hc₄ P₁ hP₁ hx₁₀ hy₁₀ hψ₁,
        shortHessianPointFun_zero ha₁ ha₂ ha₃ hc₄ P₂ hP₂] at hcoe
      exact absurd hcoe (by simp)
    · obtain ⟨hx₁₀, hy₁₀, hψ₁⟩ :=
        short_psi3_of_torsion ha₁ ha₂ ha₃ hc₄ P₁ hP₁
      obtain ⟨hx₂₀, hy₂₀, hψ₂⟩ :=
        short_psi3_of_torsion ha₁ ha₂ ha₃ hc₄ P₂ hP₂
      dsimp [shortHessianHom] at hcoe
      rw [shortHessianPointFun_some ha₁ ha₂ ha₃ hc₄ P₁ hP₁ hx₁₀ hy₁₀ hψ₁,
        shortHessianPointFun_some ha₁ ha₂ ha₃ hc₄ P₂ hP₂ hx₂₀ hy₂₀ hψ₂,
        WeierstrassCurve.Affine.Point.some.injEq] at hcoe
      have h12 : (12 : F) ≠ 0 := by norm_num
      have h2 : (2 : F) ≠ 0 := by norm_num
      have hc4sq : W.c₄ ^ 2 ≠ 0 := pow_ne_zero 2 hc₄
      have hx_eq : x₁ = x₂ := by
        have h1 := hcoe.1
        field_simp [hx₁₀, hx₂₀, h12, hc4sq] at h1
        exact h1.symm
      have hy_eq : y₁ = y₂ := by
        have h2' := hcoe.2
        rw [← hx_eq] at h2'
        field_simp [hx₁₀, h2, hc4sq] at h2'
        exact h2'
      exact Subtype.ext <| by
        rw [hP₁, hP₂, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hx_eq, hy_eq⟩

end ShortWeierstrassTorsion

section Prop36

/-- Variable change putting an elliptic curve in characteristic zero into short Weierstrass
form (`a₁ = a₂ = a₃ = 0`). -/
private def shortVarChange {K : Type*} [Field K] (E : WeierstrassCurve K) :
    WeierstrassCurve.VariableChange K :=
  ⟨1, -E.b₂ / 12, -E.a₁ / 2, (-E.a₃ + E.a₁ * E.b₂ / 12) / 2⟩

private lemma shortVarChange_a₁ {K : Type*} [Field K] [CharZero K] (E : WeierstrassCurve K) :
    (shortVarChange E • E).a₁ = 0 := by
  simp only [shortVarChange, WeierstrassCurve.variableChange_def, inv_one, Units.val_one]
  ring

private lemma shortVarChange_a₂ {K : Type*} [Field K] [CharZero K] (E : WeierstrassCurve K) :
    (shortVarChange E • E).a₂ = 0 := by
  simp only [shortVarChange, WeierstrassCurve.variableChange_def, WeierstrassCurve.b₂,
    inv_one, Units.val_one]
  ring

private lemma shortVarChange_a₃ {K : Type*} [Field K] [CharZero K] (E : WeierstrassCurve K) :
    (shortVarChange E • E).a₃ = 0 := by
  simp only [shortVarChange, WeierstrassCurve.variableChange_def, inv_one, Units.val_one]
  ring

private lemma hessian_shortVarChange {K : Type*} [Field K] (E : WeierstrassCurve K) :
    hessian (shortVarChange E • E) = hessian E := by
  rw [hessian_smul]
  ext <;> simp [shortVarChange, WeierstrassCurve.variableChange_def]

private lemma natCard_torsionBy_three_baseChange {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Nat.card (AddSubgroup.torsionBy (W⁄(SeparableClosure K)).toAffine.Point 3) = 9 := by
  have h1 := WeierstrassCurve.natCard_torsionCoeff W (m := 3)
    (isUnit_iff_ne_zero.mpr (by norm_num))
  have e1 := (W.pointCoeffEquiv.symm.torsionByCongr 3).toEquiv
  calc Nat.card (AddSubgroup.torsionBy (W⁄(SeparableClosure K)).toAffine.Point 3)
      = Nat.card (W.TorsionCoeff 3) := (Nat.card_congr e1).symm
    _ = 3 ^ 2 := by simpa using h1
    _ = 9 := by norm_num

private lemma shortVarChange_baseChange_coord {K : Type*} [Field K] (E : WeierstrassCurve K)
    (x y : SeparableClosure K) :
    let F := SeparableClosure K
    let C := (shortVarChange E).baseChange F
    let xW := x + algebraMap K F E.b₂ / 12
    let yW := y + (algebraMap K F E.a₁ * x + algebraMap K F E.a₃) / 2
    (C.u : F) ^ 2 * xW + C.r = x ∧ (C.u : F) ^ 3 * yW + C.u ^ 2 * C.s * xW + C.t = y := by
  simp only [WeierstrassCurve.VariableChange.baseChange,
    WeierstrassCurve.VariableChange.map_u, WeierstrassCurve.VariableChange.map_r,
    WeierstrassCurve.VariableChange.map_s, WeierstrassCurve.VariableChange.map_t,
    shortVarChange, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one]
  simp only [map_div₀, map_neg, map_add, map_mul, map_ofNat, map_one]
  constructor <;> ring

private lemma exists_isHessianTorsionMap {K : Type*} [Field K] [CharZero K]
    (E : WeierstrassCurve K) [E.IsElliptic] (hc4 : E.c₄ ≠ 0) [(hessian E).IsElliptic] :
    ∃ α : E.TorsionCoeff 3 ≃+ (hessian E).TorsionCoeff 3, IsHessianTorsionMap E α := by
  let F := SeparableClosure K
  let C := shortVarChange E
  let W := C • E
  have _ : W.IsElliptic := inferInstance
  have hWc4 : W.c₄ ≠ 0 := by
    simpa [W, WeierstrassCurve.variableChange_c₄, C, shortVarChange] using hc4
  have hWF₁ : (W⁄F).a₁ = 0 := by
    simpa [WeierstrassCurve.map] using congrArg (algebraMap K F) (shortVarChange_a₁ E)
  have hWF₂ : (W⁄F).a₂ = 0 := by
    simpa [WeierstrassCurve.map] using congrArg (algebraMap K F) (shortVarChange_a₂ E)
  have hWF₃ : (W⁄F).a₃ = 0 := by
    simpa [WeierstrassCurve.map] using congrArg (algebraMap K F) (shortVarChange_a₃ E)
  have hWFc4 : (W⁄F).c₄ ≠ 0 := by
    change (W.map (algebraMap K F)).c₄ ≠ 0
    rw [WeierstrassCurve.map_c₄]
    exact (map_ne_zero (algebraMap K F)).mpr hWc4
  have hWH : hessian (W⁄F) = (hessian E)⁄F := by
    rw [hessian_baseChange, hessian_shortVarChange]
  let φ_short := shortHessianHom (W := W⁄F) hWF₁ hWF₂ hWF₃ hWFc4
  have hinj : Function.Injective φ_short := shortHessianHom_injective hWF₁ hWF₂ hWF₃ hWFc4
  have hcardW : Nat.card (AddSubgroup.torsionBy (W⁄F).toAffine.Point 3) = 9 :=
    natCard_torsionBy_three_baseChange W
  have hcardH : Nat.card (AddSubgroup.torsionBy (hessian (W⁄F)).toAffine.Point 3) = 9 := by
    let eH : AddSubgroup.torsionBy (hessian (W⁄F)).toAffine.Point 3 ≃+
        AddSubgroup.torsionBy ((hessian E)⁄F).toAffine.Point 3 :=
      (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) hWH).torsionByCongr 3
    rw [Nat.card_congr eH.toEquiv]
    exact natCard_torsionBy_three_baseChange (hessian E)
  have hfinW : Finite (AddSubgroup.torsionBy (W⁄F).toAffine.Point 3) :=
    (Nat.card_pos_iff.mp (hcardW ▸ by omega)).2
  have hfinH : Finite (AddSubgroup.torsionBy (hessian (W⁄F)).toAffine.Point 3) :=
    (Nat.card_pos_iff.mp (hcardH ▸ by omega)).2
  have hbij : Function.Bijective φ_short :=
    ⟨hinj, fun y ↦ (hinj.bijective_of_nat_card_le (by rw [hcardW, hcardH])).2 y⟩
  let e_short : AddSubgroup.torsionBy (W⁄F).toAffine.Point 3 ≃+
      AddSubgroup.torsionBy (hessian (W⁄F)).toAffine.Point 3 :=
    AddEquiv.ofBijective φ_short hbij
  let e_castH : AddSubgroup.torsionBy (hessian (W⁄F)).toAffine.Point 3 ≃+
      AddSubgroup.torsionBy ((hessian E)⁄F).toAffine.Point 3 :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) hWH).torsionByCongr 3
  let e_E : AddSubgroup.torsionBy (E⁄F).toAffine.Point 3 ≃+
      AddSubgroup.torsionBy (W⁄F).toAffine.Point 3 :=
    ((E.pointEquivVariableChange F C).symm).torsionByCongr 3
  let e_in : E.TorsionCoeff 3 ≃+ AddSubgroup.torsionBy (E⁄F).toAffine.Point 3 :=
    E.pointCoeffEquiv.symm.torsionByCongr 3
  let e_out : AddSubgroup.torsionBy ((hessian E)⁄F).toAffine.Point 3 ≃+
      (hessian E).TorsionCoeff 3 :=
    (hessian E).pointCoeffEquiv.torsionByCongr 3
  let α : E.TorsionCoeff 3 ≃+ (hessian E).TorsionCoeff 3 :=
    (((e_in.trans e_E).trans e_short).trans e_castH).trans e_out
  refine ⟨α, fun P x y hx hPx ↦ ?_⟩
  let xW := x + algebraMap K F E.b₂ / 12
  let yW := y + (algebraMap K F E.a₁ * x + algebraMap K F E.a₃) / 2
  have heq_coord := shortVarChange_baseChange_coord E x y
  have hWns : (W⁄F).toAffine.Nonsingular xW yW := by
    have hC := (WeierstrassCurve.Affine.variableChange_nonsingular (E⁄F)
      (C.baseChange F) xW yW).mp
    rw [heq_coord.1, heq_coord.2] at hC
    exact WeierstrassCurve.baseChange_smul_baseChange F C E ▸ hC hx
  have hWeq : (W⁄F).toAffine.Equation xW yW :=
    ((WeierstrassCurve.Affine.nonsingular_iff' _ _).mp hWns).1
  have hVC : E.pointEquivVariableChange F C (.some xW yW hWns) = .some x y hx := by
    rw [WeierstrassCurve.pointEquivVariableChange_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact heq_coord
  have hVC_symm : (E.pointEquivVariableChange F C).symm (.some x y hx) = .some xW yW hWns :=
    (E.pointEquivVariableChange F C).symm_apply_eq.mpr hVC.symm
  let Q_W : AddSubgroup.torsionBy (W⁄F).toAffine.Point 3 := e_E (e_in P)
  have hQW_coe : (Q_W : (W⁄F).toAffine.Point) = .some xW yW hWns := by
    dsimp [Q_W, e_E, e_in]
    rw [AddEquiv.torsionByCongr_apply_coe, AddEquiv.torsionByCongr_apply_coe, hPx, hVC_symm]
  obtain ⟨hxW₀, hyW₀, hψW⟩ := short_psi3_of_torsion hWF₁ hWF₂ hWF₃ hWFc4 Q_W hQW_coe
  let x' := (W⁄F).c₄ ^ 2 / (12 * xW)
  let y' := 2 * (W⁄F).c₄ ^ 2 * yW / xW
  have hnsH_W := nonsingular_hessian_short hWF₁ hWF₂ hWF₃ hWFc4 hxW₀ hyW₀ hWeq hψW
  have hnsH_E : ((hessian E)⁄F).toAffine.Nonsingular x' y' := hWH ▸ hnsH_W
  have hc4eq : (W⁄F).c₄ = algebraMap K F E.c₄ := by
    change (W.map (algebraMap K F)).c₄ = algebraMap K F E.c₄
    rw [WeierstrassCurve.map_c₄]
    dsimp only [W]
    rw [WeierstrassCurve.variableChange_c₄]
    simp [C, shortVarChange]
  have h12 : (12 : F) ≠ 0 := by norm_num
  have hden : 12 * x + algebraMap K F E.b₂ = 12 * xW := by dsimp [xW]; ring
  refine ⟨x', y', hnsH_E, ?_, ?_, ?_⟩
  · dsimp [α, e_out, e_castH, e_short]
    rw [AddEquiv.torsionByCongr_apply_coe, AddEquiv.torsionByCongr_apply_coe]
    change (hessian E).pointCoeffEquiv.symm ((hessian E).pointCoeffEquiv
      (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) hWH
        (φ_short Q_W : (hessian (W⁄F)).toAffine.Point))) = .some x' y' hnsH_E
    rw [(hessian E).pointCoeffEquiv.symm_apply_apply]
    dsimp [φ_short, shortHessianHom]
    rw [shortHessianPointFun_some hWF₁ hWF₂ hWF₃ hWFc4 Q_W hQW_coe hxW₀ hyW₀ hψW,
      AddEquiv.cast_apply, WeierstrassCurve.Affine.Point.cast_some hWH]
  · rw [hden]
    dsimp [x', F]
    rw [hc4eq, map_pow]
    dsimp only [F]
    field_simp [hxW₀, h12]
  · rw [hden]
    dsimp [y', yW, F]
    rw [hc4eq, map_pow]
    dsimp only [F]
    field_simp [hxW₀, h12]
    ring

private lemma isHessianTorsionMap_map_smul {K : Type*} [Field K] [CharZero K]
    (E : WeierstrassCurve K) [E.IsElliptic] (hc4 : E.c₄ ≠ 0) [(hessian E).IsElliptic]
    (α : E.TorsionCoeff 3 ≃+ (hessian E).TorsionCoeff 3)
    (hmap : IsHessianTorsionMap E α) (g : AbsoluteGaloisGroup K) (P : E.TorsionCoeff 3) :
    α (g • P) = g • α P := by
  rcases hPx : E.pointCoeffEquiv.symm (P : E.PointCoeff) with _ | ⟨x, y, hx⟩
  · change E.pointCoeffEquiv.symm (P : E.PointCoeff) = 0 at hPx
    have hP0 : P = 0 := Subtype.ext ((E.pointCoeffEquiv.symm_apply_eq.mp hPx).trans
      E.pointCoeffEquiv.map_zero)
    rw [hP0, smul_zero, map_zero, smul_zero]
  · let hx_g : (E⁄(SeparableClosure K)).toAffine.Nonsingular (g x) (g y) :=
      (E.toAffine.baseChange_nonsingular g.toAlgHom.injective x y).mpr hx
    have hsmulP : E.pointCoeffEquiv.symm ((g • P : E.TorsionCoeff 3) : E.PointCoeff) =
        .some (g x) (g y) hx_g := by
      rw [WeierstrassCurve.coe_smul_torsionCoeff, E.pointCoeffEquiv_symm_smul, hPx,
        WeierstrassCurve.Affine.Point.map_some]
      rfl
    obtain ⟨x', y', hx', hαP, hx'eq, hy'eq⟩ := hmap P x y hx hPx
    obtain ⟨x'', y'', hx'', hαgP, hx''eq, hy''eq⟩ := hmap (g • P) (g x) (g y) hx_g hsmulP
    have hden_ne :
        (12 : SeparableClosure K) * x + algebraMap K (SeparableClosure K) E.b₂ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hx'eq
      have : algebraMap K (SeparableClosure K) (E.c₄ ^ 2) = 0 := hx'eq.symm
      exact ((map_ne_zero (algebraMap K (SeparableClosure K))).mpr (pow_ne_zero 2 hc4)) this
    have hden_gne :
        (12 : SeparableClosure K) * g x + algebraMap K (SeparableClosure K) E.b₂ ≠ 0 := by
      have : (12 : SeparableClosure K) * g x + algebraMap K (SeparableClosure K) E.b₂ =
          g ((12 : SeparableClosure K) * x + algebraMap K (SeparableClosure K) E.b₂) := by
        simp [map_add, map_mul, map_ofNat, g.commutes]
      rw [this]
      exact (map_ne_zero g).mpr hden_ne
    have hgx' :
        ((12 : SeparableClosure K) * g x + algebraMap K (SeparableClosure K) E.b₂) * g x' =
          algebraMap K (SeparableClosure K) (E.c₄ ^ 2) := by
      calc ((12 : SeparableClosure K) * g x + algebraMap K (SeparableClosure K) E.b₂) * g x'
          = g (((12 : SeparableClosure K) * x +
              algebraMap K (SeparableClosure K) E.b₂) * x') := by
            simp [map_add, map_mul, map_ofNat, g.commutes]
        _ = g (algebraMap K (SeparableClosure K) (E.c₄ ^ 2)) := congrArg g hx'eq
        _ = algebraMap K (SeparableClosure K) (E.c₄ ^ 2) := g.commutes _
    have hgy' :
        ((12 : SeparableClosure K) * g x + algebraMap K (SeparableClosure K) E.b₂) * g y' =
          24 * algebraMap K (SeparableClosure K) (E.c₄ ^ 2) *
            (g y + (algebraMap K (SeparableClosure K) E.a₁ * g x +
              algebraMap K (SeparableClosure K) E.a₃) / 2) := by
      calc ((12 : SeparableClosure K) * g x + algebraMap K (SeparableClosure K) E.b₂) * g y'
          = g (((12 : SeparableClosure K) * x +
              algebraMap K (SeparableClosure K) E.b₂) * y') := by
            simp [map_add, map_mul, map_ofNat, g.commutes]
        _ = g (24 * algebraMap K (SeparableClosure K) (E.c₄ ^ 2) *
              (y + (algebraMap K (SeparableClosure K) E.a₁ * x +
                algebraMap K (SeparableClosure K) E.a₃) / 2)) :=
            congrArg g hy'eq
        _ = 24 * algebraMap K (SeparableClosure K) (E.c₄ ^ 2) *
              (g y + (algebraMap K (SeparableClosure K) E.a₁ * g x +
                algebraMap K (SeparableClosure K) E.a₃) / 2) := by
            simp [map_add, map_mul, map_div₀, map_ofNat, g.commutes]
    have hx_eq : x'' = g x' := mul_left_cancel₀ hden_gne (hx''eq.trans hgx'.symm)
    have hy_eq : y'' = g y' := mul_left_cancel₀ hden_gne (hy''eq.trans hgy'.symm)
    apply Subtype.ext
    apply (hessian E).pointCoeffEquiv.symm.injective
    rw [hαgP, WeierstrassCurve.coe_smul_torsionCoeff,
      (hessian E).pointCoeffEquiv_symm_smul, hαP, WeierstrassCurve.Affine.Point.map_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    simpa [AlgEquiv.coe_toAlgHom] using ⟨hx_eq, hy_eq⟩

namespace Impl

/-- **Proposition 3.6 (`prop_tors_isom`).** If `E` is an elliptic curve in characteristic zero
with `E.c₄ ≠ 0` (`j(E) ≠ 0`), then `hessian E` is elliptic and there is a `G_K`-equivariant
isomorphism `E[3] ≃+ (hessian E)[3]` given by the inflection-point map. -/
theorem prop_tors_isom {K : Type*} [Field K] [CharZero K]
    (E : WeierstrassCurve K) [E.IsElliptic] (hc4 : E.c₄ ≠ 0) :
    ∃ (_ : (hessian E).IsElliptic) (α : E.TorsionCoeff 3 ≃+ (hessian E).TorsionCoeff 3),
      (∀ (g : AbsoluteGaloisGroup K) (P : E.TorsionCoeff 3), α (g • P) = g • α P) ∧
      IsHessianTorsionMap E α := by
  have _ : (hessian E).IsElliptic := isElliptic_hessian E hc4
  obtain ⟨α, hmap⟩ := exists_isHessianTorsionMap E hc4
  exact ⟨inferInstance, α, isHessianTorsionMap_map_smul E hc4 α hmap, hmap⟩

end Impl

end Prop36

end SelmerCompanions

end
