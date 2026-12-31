module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Triangulated.Functor

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonoidalCategory

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Both analytic comparisons are marked on representatives of the free orbit.
The action on the associated factor is the one used in the balanced product. -/
@[blueprint "borel_associated_bundle_chart"]
def BorelAssociatedBundleChart (s : ℕ) (U X B : Over S) [MulAction ℂˣ (ComplexPoint X)]
    (Y : Over B.left) (π : U ⟶ B)
    (cover : U ⊗ X ⟶ (Over.map B.hom).obj Y)
    (coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)))
    (eB : ComplexPoint B ≃ₜ borelApproximation PUnit s)
    (eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X) s) : Prop :=
  cover ≫ (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) =
    CartesianMonoidalCategory.fst U X ≫ π ∧
  ∀ u : ComplexPoint U,
    eB (Point.map π u) = TauCeti.BalancedProduct.mk ℂˣ (coordinates u) PUnit.unit ∧
    ∀ x : ComplexPoint X,
      eY (Point.map cover (lift u x)) = TauCeti.BalancedProduct.mk ℂˣ (coordinates u) x

end HodgeAtoms
