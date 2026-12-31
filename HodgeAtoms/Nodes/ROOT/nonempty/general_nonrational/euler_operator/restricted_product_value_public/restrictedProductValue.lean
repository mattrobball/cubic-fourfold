module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.restricted_finite_dual_product
public import Other.AlgebraicTopology.Singular.CohomologyZero
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/- The coefficient used by both the restricted correlator series and the
   fixed-class polynomiality statement. -/



/-- The value of the restricted quantum product `⋆_x` on `H^*(Y;C) ⊗_C Ĉ_Y`,
factored out of `restrictedProduct` so that each definition elaborates within
its own heartbeat budget.

The restricted correlator `c_x(α, β, γ) = Σ_d Q^d p_d(α, β, γ)` is the
`Ĉ_Y`-valued series whose coefficient at an effective numerical class `d` and
restricted multi-index `n = (n₀, (nᵢ)_{i>m})` is the numerical genus-zero
primary correlator of `α, β, γ`, followed by exactly `n₀` copies of the unit
and, for every `i > m`, exactly `nᵢ` copies of `φᵢ`. Its arity is
`3 + |n|`, where `|n| = n₀ + Σ_{i>m} nᵢ`, and its coefficient is divided by
`n₀! Π_{i>m} nᵢ!`. The bulk insertions are the complexified rational Hodge
basis classes `φ_i` of `A_Y` (`(hodgeClassSpaces Y).1.1`), transported into
complex singular cohomology by `toX`. This value is specialized to `ℂ`
because the parent restricted product is the complex quantum product, with
complexified Hodge classes, complex singular cohomology, and complex
coefficients. The coefficient series has finite support in each bounded
energy range by `boundedDegreeFiniteness`. The coefficient map fed to the
product is this series on the chosen complex basis inputs `e a, e b, e c`,
extended `ℂ`-trilinearly by `Module.Basis.constr`. The product is the finite
dual-basis construction `restrictedFiniteDualProduct` for this trilinear
coefficient map, the chosen complex basis `e`, and the nondegenerate
bilinear form supplied by `PB`. -/
@[blueprint "HodgeAtoms.restrictedProductValue"]
noncomputable def restrictedProductValue
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (PB : Σ' B : LinearMap.BilinForm ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n),
      B.Nondegenerate) :=
  restrictedFiniteDualProduct e PB.1 PB.2
    (e.constr ℂ (fun a => e.constr ℂ (fun b =>
      e.constr ℂ (fun c => restrictedCorrelatorSeries Y A hA s m φ (e a) (e b) (e c)))))

end HodgeAtoms
