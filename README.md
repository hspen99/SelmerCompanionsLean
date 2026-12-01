# SelmerCompanions

Lean 4 formalisation of *"Constructing families of 3-Selmer companions"* by Harry Spencer.

This repository formalises the construction of infinite families of non-isogenous $3$-Selmer companion elliptic curves $E_{q,t}$ and $H_{q,t}$ over every number field, proving all nine target results from the paper (culminating in Theorem 4.2 and Theorem 1.2) without `sorry`.

## Toolchain & Dependencies

- **Lean**: `leanprover/lean4:v4.36.0` (see `lean-toolchain`)
- **Library dependency**: [TauCeti](https://github.com/TauCetiProject/TauCeti) (`v4.36.0`), which provides Mathlib together with arithmetic geometry infrastructure for elliptic curves (Weierstrass models, Tate curves, Tate's algorithm, isogenies, and Selmer groups).

## Building & Verification

```bash
lake build
```

`lake build` builds both `Challenge` (the theorem statements with `sorry`) and `Solution` (the complete proofs). Only `Challenge.lean` produces the nine expected `declaration uses 'sorry'` warnings; `SelmerCompanions/*` and `Solution.lean` compile with zero warnings and no `sorry`. To build only the verified solution without `Challenge.lean`, run:

```bash
lake build Solution
```

To check the axioms used by all nine theorems:

```bash
cat > /tmp/Axioms.lean <<'EOF'
import Solution
#print axioms SelmerCompanions.lem_mult
#print axioms SelmerCompanions.prop_tors_isom
#print axioms SelmerCompanions.prop_canon
#print axioms SelmerCompanions.prop_3Comps
#print axioms SelmerCompanions.lem_kodaira_check
#print axioms SelmerCompanions.thm_main
#print axioms SelmerCompanions.lem_Q_isog
#print axioms SelmerCompanions.prop_isog
#print axioms SelmerCompanions.thm_intro
EOF
lake env lean /tmp/Axioms.lean
```

`comparator.json` lists the nine target theorem names and permitted axioms for automated comparison between `Challenge.lean` and `Solution.lean`.

## Formalised Results

All theorems live in the `SelmerCompanions` namespace (`Challenge.lean` / `Solution.lean`).

| Declaration | Paper Result | Additional Axioms (beyond `propext`, `Classical.choice`, `Quot.sound`) |
|---|---|---|
| `lem_mult` | Lemma 3.3 | None |
| `prop_tors_isom` | Proposition 3.6 | None |
| `prop_canon` | Proposition 3.7 | None |
| `prop_3Comps` | Proposition 3.8 | `mazurRubin_three_selmer_companions` |
| `lem_kodaira_check` | Lemma 4.1 | None |
| `thm_main` | Theorem 4.2 | `mazurRubin_three_selmer_companions` |
| `lem_Q_isog` | Lemma 4.6 | None |
| `prop_isog` | Proposition 4.5 | `mazurKenku_cyclic_isogeny_degree`, `no_even_cyclic_isogeny_E_qt_H_qt` |
| `thm_intro` | Theorem 1.2 | All three axioms below |

## Axioms

Three external / computational results are stated as axioms in `SelmerCompanions/Defs.lean`:

1. **`SelmerCompanions.mazurRubin_three_selmer_companions`** *(Theorem 2.3)*: Mazur–Rubin's local–global sufficient conditions for two elliptic curves over a number field to be $3$-Selmer companions over every finite extension (Mazur–Rubin, *Selmer companion curves*, Theorem 3.1 & Remark 3.3).
2. **`SelmerCompanions.mazurKenku_cyclic_isogeny_degree`** *(Theorem 4.4)*: The Mazur–Kenku classification of possible degrees of cyclic $\mathbb{Q}$-isogenies between elliptic curves over $\mathbb{Q}$ (Kenku, Theorem 1).
3. **`SelmerCompanions.no_even_cyclic_isogeny_E_qt_H_qt`**: The finite modular-polynomial verification that for $q \in \text{Table1Q}$ and $t \in \mathbb{Z}$ outside the six exceptional pairs of Proposition 4.5, no quadratic twist of $H_{q,t}$ admits a cyclic $\mathbb{Q}$-isogeny from $E_{q,t}$ of even degree in $\{2, 4, 6, 8, 10, 12, 14, 16, 18\}$.

## Repository Layout

- `Challenge.lean` — Target theorem statements matching the paper.
- `Solution.lean` — Top-level `sorry`-free proofs of all nine target results.
- `comparator.json` — Specification of target theorems and permitted axioms.
- `SelmerCompanions/`
  - `Defs.lean` — Shared definitions (`hessian`, `E_qt`, `H_qt`, `Table1Condition`, `AreSelmerCompanions`, `InCanonicalSubgroup`, `IsHessianTorsionMap`, `IsCyclicIsogeny`) and the three axioms.
  - `Hessian.lean` — Invariance of the Hessian curve and the Galois-equivariant $3$-torsion isomorphism (`prop_tors_isom`).
  - `Kodaira.lean` — Ellipticity and Kodaira reduction symbols of $E_{q,t}$ and $H_{q,t}$ at $2$ (`lem_kodaira_check`) and odd primes dividing $q$.
  - `Prop3Comps.lean` — Local–global $3$-Selmer companion criterion (`prop_3Comps`).
  - `Tate/` — Local field helpers (`LocalFieldHelpers.lean`), variable-change torsion transport (`VariableChangeTorsion.lean`), Tate uniformisation (`Uniformization.lean`), canonical subgroup (`CanonicalSubgroup.lean`, `PropCanon.lean`), multiplicative reduction preservation (`LemMult.lean`), and Kodaira types outside potential good reduction (`KodairaNonGood.lean`).
  - `Isogeny.lean` & `Isogeny/` — Tate-curve non-CM criterion (`TateNoCM.lean`), Galois descent of geometric isogenies to quadratic twists (`QuadraticTwistDescent.lean`), cyclic factorisation and odd-degree $2$-torsion obstruction (`CyclicTwoTorsion.lean`), and `prop_isog`.
  - `MainSelmer.lean` — Assembly of `thm_main` (Theorem 4.2) and `thm_intro` (Theorem 1.2).
