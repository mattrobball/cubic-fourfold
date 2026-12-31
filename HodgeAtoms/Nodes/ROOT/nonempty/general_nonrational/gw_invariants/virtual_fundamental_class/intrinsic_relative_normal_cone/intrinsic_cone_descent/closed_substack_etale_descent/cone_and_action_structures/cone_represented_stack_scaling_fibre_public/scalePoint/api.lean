module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_domain
public import Mathlib.CategoryTheory.Discrete.SumsProducts
import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.AffineSpace.Ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.scalePoint
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.scalePoint

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false

namespace RepresentedCone

attribute [local instance] CategoryTheory.uliftCategory



variable {S U : Scheme.{u}} (sU : U ⟶ S) (C : Over U)
set_option hygiene false in
local notation "L" => (AffineSpace PUnit.{u + 1} U).asOver U
set_option hygiene false in
local notation "D" => actionDomain (schemeStack U) (schemeStack C.left)
  (HodgeAtoms.schemeStackMap C.hom) (HodgeAtoms.schemeStackMap sU)


set_option backward.isDefEq.respectTransparency false in
theorem scalePoint_comp (γ : L ⊗ C ⟶ C) {T T' : Scheme.{u}}
    (f : T' ⟶ T) (s : Γ(T, ⊤)) (x : T ⟶ C.left) :
    scalePoint C γ T' (f.appTop s) (f ≫ x) = f ≫ scalePoint C γ T s x := by
  let fU : Over.mk ((f ≫ x) ≫ C.hom) ⟶ Over.mk (x ≫ C.hom) :=
    Over.homMk f (Category.assoc _ _ _).symm
  let a := (AffineSpace.homAsOverEquiv (n := PUnit.{u + 1}) (Over.mk (x ≫ C.hom))).symm
    (fun _ => s)
  have ha : fU ≫ a =
      (AffineSpace.homAsOverEquiv (Over.mk ((f ≫ x) ≫ C.hom))).symm (fun _ => f.appTop s) := by
    apply (AffineSpace.homAsOverEquiv _).injective
    funext j
    rw [AffineSpace.homAsOverEquiv_comp]
    change _ = _
    simp only [a, Equiv.apply_symm_apply]
    rfl
  have hx : fU ≫ (Over.homMk x rfl : Over.mk (x ≫ C.hom) ⟶ C) = Over.homMk (f ≫ x) rfl :=
    Over.OverMorphism.ext rfl
  change (lift _ _ ≫ γ).left = (fU ≫ lift a (Over.homMk x rfl) ≫ γ).left
  rw [comp_lift_assoc, ha, hx]






end RepresentedCone

end HodgeAtoms.Cones
