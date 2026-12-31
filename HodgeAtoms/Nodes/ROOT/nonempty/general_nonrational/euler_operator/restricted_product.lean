module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value_public.restrictedProductValue

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

/-- The restricted quantum product `⋆_x` on `H^*(Y;C) ⊗_C Ĉ_Y`.

The restricted correlator `c_x(α, β, γ) = Σ_d Q^d p_d(α, β, γ)` is the
`Ĉ_Y`-valued series whose coefficient at an effective numerical class `d` and
at a restricted monomial `x^n` (the unit coordinate `u` and the coordinates
`t_i` for `i > m` only) is `⟨α, β, γ, 1, …, 1, φ_{m+1}, …, φ_s⟩_{0,3+|n|,d} / n!`,
the invariants being `numericalPrimaryCorrelator` and the bulk insertions being
the complexified rational Hodge basis classes `φ_i` of `A_Y`
(`(hodgeClassSpaces Y).1.1`), transported into complex singular cohomology by
`toX`. The coefficient is divided by the product of the coordinate-wise
factorials `n_0! Π_{i>m} n_i!`. Its finite support in each bounded energy range
is `boundedDegreeFiniteness`. The coefficient map fed to the product is this
series on the chosen complex basis inputs `e a, e b, e c`, extended
`ℂ`-trilinearly by `Module.Basis.constr`. The product is the finite
dual-basis construction `restrictedFiniteDualProduct` for this trilinear
coefficient map, the chosen complex basis `e` and the canonical Poincaré
pairing `B` from `canonicalPoincarePairing`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_operator.restricted_product"]
noncomputable def restrictedProduct
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) :=
  restrictedProductValue Y A hA s m φ L e (canonicalPoincarePairing Y)

end HodgeAtoms
