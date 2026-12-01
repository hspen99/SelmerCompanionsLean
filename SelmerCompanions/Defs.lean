module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Basic
public import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
public import TauCeti.NumberTheory.LocalField.NormedField
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Shared Definitions and Approved Axioms for 3-Selmer Companions

This file defines the elliptic curve families $E_{q,t}$ and $H_{q,t}$, the Hessian construction,
Selmer companionship, the canonical subgroup, cyclic isogenies, and the three external theorems
approved as axioms (Mazur–Rubin Theorem 2.3, Mazur–Kenku Theorem 4.4, and the finite modular
polynomial computation of Option B).
-/

@[expose] public section

noncomputable section

open TauCeti TauCeti.ContCohomology TauCeti.GlobalNumberFields
open scoped WeierstrassCurve Classical

namespace SelmerCompanions

/-! ## Hessian Curve and Curve Families -/

/-- The Hessian curve associated to a Weierstrass equation `W` (`[MPT24, §2.2]`). -/
def hessian {R : Type*} [CommRing R] (W : WeierstrassCurve R) : WeierstrassCurve R :=
  ⟨0, 2 * W.c₆, 0, W.c₄ ^ 3, 0⟩

/-- The two-parameter elliptic curve family `E_{q,t} : y² = x³ + q²x² + 3q³x + 3q⁶t`. -/
def E_qt (q t : ℚ) : WeierstrassCurve ℚ :=
  ⟨0, q ^ 2, 0, 3 * q ^ 3, 3 * q ^ 6 * t⟩

/-- The Hessian family `H_{q,t} : y² = x³ + q(27 - 2q - 81qt)x² + q(q - 9)³x`. -/
def H_qt (q t : ℚ) : WeierstrassCurve ℚ :=
  ⟨0, q * (27 - 2 * q - 81 * q * t), 0, q * (q - 9) ^ 3, 0⟩

/-- The 12 values of `q` appearing in Table 1 of the paper. -/
def Table1Q : Finset ℤ :=
  {-15, 1, 5, 13, 17, 21, 3, 7, 11, 8, 10, 12}

/-- The congruence conditions of Table 1 on `(q, t) ∈ ℤ²`. -/
def Table1Condition (q t : ℤ) : Prop :=
  (q ∈ ({-15, 1, 5, 13, 17, 21} : Finset ℤ) ∧ t % 8 = 1) ∨
  (q ∈ ({3, 7, 11} : Finset ℤ) ∧ t % 4 = 3) ∨
  q ∈ ({8, 10, 12} : Finset ℤ)

/-- The exceptional pairs excluded in Theorem 1.2. -/
def ExceptionalPair12 (q t : ℤ) : Prop :=
  (q, t) ∈ ({(1, 1), (1, 9), (3, -1), (8, 0), (12, 0)} : Finset (ℤ × ℤ))

/-- The exceptional pairs excluded in Proposition 4.5 (also excluding `(3, 0)`). -/
def ExceptionalPair45 (q t : ℤ) : Prop :=
  (q, t) ∈ ({(1, 1), (1, 9), (3, -1), (3, 0), (8, 0), (12, 0)} : Finset (ℤ × ℤ))

/-! ## Ellipticity Helpers for Base Change and Quadratic Twists -/

/-- Base change preserves ellipticity along a ring homomorphism between fields. -/
theorem isElliptic_baseChange {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve K) [W.IsElliptic] : (W⁄L).IsElliptic :=
  inferInstance

/-- Quadratic twist by `0, -d` preserves ellipticity in characteristic zero. -/
theorem isElliptic_quadraticTwistOf_neg {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] (d : Kˣ) :
    (W.quadraticTwistOf 0 (-d)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_quadraticTwistOf_iff]
  have h4 : (0 : K) ^ 2 - 4 * -(d : K) = 4 * d := by ring
  rw [h4]
  exact ⟨isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) d.ne_zero), inferInstance⟩

/-- `E` and `H` are related by a quadratic twist over `ℚ` (including `d = 1`, isomorphism over `ℚ`). -/
def IsQuadraticTwistOf (E H : WeierstrassCurve ℚ) : Prop :=
  ∃ (d : ℚˣ) (C : WeierstrassCurve.VariableChange ℚ), C • (E.quadraticTwistOf 0 (-d)) = H

/-! ## Selmer Groups and Companionship -/

/-- The `m`-Selmer group of an elliptic curve over a number field `K`. -/
def selmerGroupNF {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (m : ℕ) :
    AddSubgroup (H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)) :=
  W.selmerGroup (L := fun v : Place K ↦ v.Completion) (fun _ ↦ IsSepClosed.lift) m

/-- Two elliptic curves over a number field `K` are `n`-Selmer companions over `K` if
`Sel_n(E^χ / K) ≅ Sel_n(H^χ / K)` for all quadratic characters `χ` of `K`
(including the trivial character, represented by `d = 1`). -/
def AreSelmerCompanions {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (E H : WeierstrassCurve K) [E.IsElliptic] [H.IsElliptic] : Prop :=
  ∀ d : Kˣ,
    haveI : (E.quadraticTwistOf 0 (-d)).IsElliptic := isElliptic_quadraticTwistOf_neg E d
    haveI : (H.quadraticTwistOf 0 (-d)).IsElliptic := isElliptic_quadraticTwistOf_neg H d
    Nonempty (selmerGroupNF (E.quadraticTwistOf 0 (-d)) n ≃+
      selmerGroupNF (H.quadraticTwistOf 0 (-d)) n)

/-- `E` and `H` are `n`-Selmer companions over every finite extension `F` of `K`. -/
def AreSelmerCompanionsAllExtensions {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (E H : WeierstrassCurve K) [E.IsElliptic] [H.IsElliptic] : Prop :=
  ∀ (F : Type 0) [Field F] [Algebra K F] [NumberField F],
    haveI : (E⁄F).IsElliptic := isElliptic_baseChange E
    haveI : (H⁄F).IsElliptic := isElliptic_baseChange H
    AreSelmerCompanions n (E⁄F) (H⁄F)

/-! ## Canonical Subgroup and Hessian Inflection Map -/

/-- `InCanonicalSubgroup W m P` asserts that `P ∈ W(Kˢ)[m]` lies in the canonical subgroup
`𝒞_{W/K}[m]` (Definition 2.1): there exists a finite extension `L/K` inside `Kˢ`, a Tate
parameter `q ∈ Lˣ` with `‖q‖ < 1` identifying `W⁄L` with `tateCurveAt q hq`, and a root of
unity `ζ ∈ μ_m(L)` mapping to `P`. -/
def InCanonicalSubgroup {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] (m : ℕ) (P : W.TorsionCoeff m) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
    (_ : IsNonarchimedeanLocalField L) (_ : Algebra K L) (_ : FiniteDimensional K L)
    (_ : ValuativeExtension K L) (ι : L →ₐ[K] SeparableClosure K)
    (q : Lˣ) (hq : @norm L (TauCeti.normalizedNormedField L).toNorm q < 1)
    (C : WeierstrassCurve.VariableChange L) (ζ : Additive (rootsOfUnity m L)),
    letI := TauCeti.normalizedNormedField L
    haveI := TauCeti.normalizedNormedField_completeSpace L
    haveI := TauCeti.normalizedNormedField_isUltrametricDist L
    ∃ hC : C • TauCeti.tateCurveAt q hq = W⁄L,
      W.pointCoeffEquiv (WeierstrassCurve.Affine.Point.map ι
        (AddEquiv.cast (M := fun V : WeierstrassCurve L ↦ V.toAffine.Point)
          (by
            rw [hC]
            exact WeierstrassCurve.map_baseChange W (IsScalarTower.toAlgHom K L L))
          (((TauCeti.tateCurveAt q hq).pointEquivVariableChange L C).symm
            (TauCeti.tateRootsOfUnityHom L q hq m ζ :
              ((TauCeti.tateCurveAt q hq)⁄L).toAffine.Point)))) =
        (P : W.PointCoeff)

/-- Predicate stating that an isomorphism `α : E[3] ≃+ hessian E[3]` agrees with the
rational inflection-point formula `(x, y) ↦ (c₄²/(12x+b₂), 24 c₄²(y + (a₁x+a₃)/2)/(12x+b₂))`
away from `0`. -/
def IsHessianTorsionMap {K : Type*} [Field K] (E : WeierstrassCurve K)
    (α : E.TorsionCoeff 3 ≃+ (hessian E).TorsionCoeff 3) : Prop :=
  ∀ (P : E.TorsionCoeff 3) (x y : SeparableClosure K)
    (hx : (E⁄(SeparableClosure K)).toAffine.Nonsingular x y),
    E.pointCoeffEquiv.symm (P : E.PointCoeff) = .some x y hx →
    ∃ (x' y' : SeparableClosure K)
      (hx' : ((hessian E)⁄(SeparableClosure K)).toAffine.Nonsingular x' y'),
      (hessian E).pointCoeffEquiv.symm ((α P : (hessian E).TorsionCoeff 3) :
        (hessian E).PointCoeff) = .some x' y' hx' ∧
      ((12 : SeparableClosure K) * x + algebraMap K (SeparableClosure K) E.b₂) * x' =
        algebraMap K (SeparableClosure K) (E.c₄ ^ 2) ∧
      ((12 : SeparableClosure K) * x + algebraMap K (SeparableClosure K) E.b₂) * y' =
        24 * algebraMap K (SeparableClosure K) (E.c₄ ^ 2) *
          (y + (algebraMap K (SeparableClosure K) E.a₁ * x +
            algebraMap K (SeparableClosure K) E.a₃) / 2)

/-- Kodaira reduction symbols excluded by Theorem 2.3 (II, II*, IV, IV*). -/
def IsForbiddenKodaira (s : TauCeti.ReductionSymbol) : Prop :=
  s = .II ∨ s = .IIStar ∨ s = .IV ∨ s = .IVStar

/-! ## Geometric and Cyclic Isogenies -/

/-- An isogeny `φ : W₁ → W₂` is cyclic if its geometric kernel over `Fbar` is cyclic. -/
def IsCyclicIsogeny {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : TauCeti.Isogeny W₁.toAffine W₂.toAffine) : Prop :=
  IsAddCyclic (φ.baseChange (AlgebraicClosure F)).ker

/-! ## Approved Axioms -/

/-- **Axiom 1 (Theorem 2.3, Mazur–Rubin [MazurRubin2012, Theorem 3.1 + Remark 3.3]).**
Sufficient local–global conditions on `3`-torsion and reduction for `E` and `H` to be
`3`-Selmer companions over every finite extension of `K`. -/
axiom mazurRubin_three_selmer_companions
    {K : Type 0} [Field K] [NumberField K]
    (E H : WeierstrassCurve K) [E.IsElliptic] [H.IsElliptic]
    (α : E.TorsionCoeff 3 ≃+ H.TorsionCoeff 3)
    (hgal : ∀ (g : AbsoluteGaloisGroup K) (P : E.TorsionCoeff 3), α (g • P) = g • α P)
    (hpot : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      (E⁄(v.adicCompletion K)).HasPotentialGoodReduction (v.adicCompletionIntegers K) ↔
      (H⁄(v.adicCompletion K)).HasPotentialGoodReduction (v.adicCompletionIntegers K))
    (hthree : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      ((3 : NumberField.RingOfIntegers K) ∈ v.asIdeal) →
      ¬ (E⁄(v.adicCompletion K)).HasPotentialGoodReduction (v.adicCompletionIntegers K))
    (hcanon : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      ¬ (E⁄(v.adicCompletion K)).HasPotentialGoodReduction (v.adicCompletionIntegers K) →
      ∀ P : E.TorsionCoeff 3,
        InCanonicalSubgroup (E⁄(v.adicCompletion K)) 3
          (E.torsionCoeffBaseChange (IsSepClosed.lift : SeparableClosure K →ₐ[K]
            SeparableClosure (v.adicCompletion K)) 3 P) ↔
        InCanonicalSubgroup (H⁄(v.adicCompletion K)) 3
          (H.torsionCoeffBaseChange (IsSepClosed.lift : SeparableClosure K →ₐ[K]
            SeparableClosure (v.adicCompletion K)) 3 (α P)))
    (hkod : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      ¬ IsForbiddenKodaira ((E⁄(v.adicCompletion K)).reductionSymbol (v.adicCompletionIntegers K)) ∧
      ¬ IsForbiddenKodaira ((H⁄(v.adicCompletion K)).reductionSymbol (v.adicCompletionIntegers K))) :
    AreSelmerCompanionsAllExtensions 3 E H

/-- **Axiom 2 (Theorem 4.4, Mazur–Kenku [Kenku1982, Theorem 1]).**
Any cyclic `ℚ`-isogeny between elliptic curves over `ℚ` has degree in the finite Mazur–Kenku list. -/
axiom mazurKenku_cyclic_isogeny_degree
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : TauCeti.Isogeny E₁.toAffine E₂.toAffine) (hcyc : IsCyclicIsogeny φ) :
    φ.degree ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
      21, 25, 27, 37, 43, 67, 163} : Finset ℕ)

/-- **Axiom 3 (Option B: Finite modular-polynomial verification `HessianIsogenyComp`).**
For each `q ∈ Table1Q` and `t ∈ ℤ` with `¬ ExceptionalPair45 q t`, no quadratic twist of `H_{q,t}`
admits a cyclic `ℚ`-isogeny from `E_{q,t}` of even degree in `{2, 4, 6, 8, 10, 12, 14, 16, 18}`. -/
axiom no_even_cyclic_isogeny_E_qt_H_qt
    (q t : ℤ) (hq : q ∈ Table1Q) (hne : ¬ ExceptionalPair45 q t)
    [(E_qt q t).IsElliptic]
    (H' : WeierstrassCurve ℚ) [H'.IsElliptic] (htw : IsQuadraticTwistOf (H_qt q t) H')
    (φ : TauCeti.Isogeny (E_qt q t).toAffine H'.toAffine) (hcyc : IsCyclicIsogeny φ) :
    φ.degree ∉ ({2, 4, 6, 8, 10, 12, 14, 16, 18} : Finset ℕ)

end SelmerCompanions

end
