module
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms

/-- Agreement on an embedded normalization gives agreement on the
germ of a reduced source at every point interior to its image. -/
theorem bigJFixed_normal_germ {X Y Z : Scheme.{0}} [IsReduced X] (ν : Z ⟶ X)
    [IsClosedImmersion ν] {x : X} (hx : x ∈ interior (Set.range ν))
    (f g : X ⟶ Y) (h : ν ≫ f = ν ≫ g) :
    X.fromSpecStalk x ≫ f = X.fromSpecStalk x ≫ g := by
  let U : X.Opens := ⟨interior (Set.range ν),isOpen_interior⟩
  have sub : Set.range U.ι ⊆ Set.range ν := by
    rw [U.range_ι]
    exact interior_subset
  have ker := Stacks.AlgebraicGeometry.IsClosedImmersion.ker_le_ker_of_range_subset ν U.ι sub
  have eq : U.ι ≫ f = U.ι ≫ g := by
    rw [← IsClosedImmersion.lift_fac ν U.ι ker,Category.assoc,h,Category.assoc]
  rw [← U.fromSpecStalkOfMem_ι x hx,Category.assoc,eq,Category.assoc]
end HodgeAtoms
