module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_on_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_public.stackScaling
public import Mathlib.CategoryTheory.Subobject.Lattice

@[expose] public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CartesianMonoidalCategory MonoidalCategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

attribute [local instance] CategoryTheory.uliftCategory

open RepresentedCone

/-- The scalar section of the action domain supplies its prescribed scalar to scaling. -/
@[blueprint "cone_scalar_section_scale_point"]
theorem scalarSectionScalePoint {S U T : Scheme.{u}} (sU : U ⟶ S) (C : Over U)
    (γ : (AffineSpace PUnit.{u + 1} U).asOver U ⊗ C ⟶ C)
    (s : Γ(T, ⊤)) (z : (schemeStack C.left).toSchPseudofunctor.obj ⟨op T⟩) :
    ((scalarSectionOnTest (HodgeAtoms.schemeStackMap C.hom) (HodgeAtoms.schemeStackMap sU) T s ⋙
      ((stackScaling sU C γ).app ⟨op T⟩).toFunctor).obj z).down.as =
      scalePoint C γ T s z.down.as := by
  change scalePoint C γ T
    ((AffineSpace.homOfVector ((z.down.as ≫ C.hom) ≫ sU)
      (fun _ : PUnit.{u + 1} => s)).appTop (AffineSpace.coord S PUnit.unit)) z.down.as = _
  rw [AffineSpace.homOfVector_appTop_coord]

end HodgeAtoms.Cones
