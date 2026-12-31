module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology

/-!
# API for `integralToComplexHomology`

The change of coefficients `H_n(X;ℤ) → H_n(X;ℂ)` commutes with push-forward along continuous maps.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The change of coefficients from `ℤ` to `ℂ` on singular homology is natural: it commutes with
push-forward along a continuous map. -/
@[blueprint "HodgeAtoms.integralToComplexHomology_naturality"]
theorem integralToComplexHomology_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (σ : ↑(Homology ℤ X n)) :
    integralToComplexHomology Y n
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map f).hom σ) =
      (((singularHomologyFunctor (ModuleCat.{0} ℂ) n).obj (ModuleCat.of ℂ ℂ)).map f).hom
        (integralToComplexHomology X n σ) :=
  (generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)).2.2.2.2.2.2.2.2.2.2.2.2.1 X Y f n σ

/-- The integral-to-complex homology map is the `ℤ → ℂ` case of `generalChainCoefficientChange`. -/
@[blueprint "HodgeAtoms.integralToComplexHomology_eq"]
theorem integralToComplexHomology_eq (X : Type) [TopologicalSpace X] (n : ℕ) :
    integralToComplexHomology X n =
      (generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 (TopCat.of X) n := by
  rfl

end HodgeAtoms
