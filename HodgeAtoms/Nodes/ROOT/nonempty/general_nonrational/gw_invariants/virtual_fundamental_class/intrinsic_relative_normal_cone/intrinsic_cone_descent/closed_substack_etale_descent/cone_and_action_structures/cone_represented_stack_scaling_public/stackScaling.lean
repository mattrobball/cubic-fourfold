module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling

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


set_option maxHeartbeats 500000 in
def stackScaling (γ : L ⊗ C ⟶ C) : D ⟶ (schemeStack C.left).toSchPseudofunctor where
  app T := (scaleApp sU C γ T.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (schemePointNatIso
    (fun x => scaleApp_restrict sU C γ f.as.unop x))
  naturality_naturality := by
    intros
    apply Cat.Hom₂.ext
    ext1
    funext x
    exact Discrete.hom_eq
  naturality_id := by
    intros
    apply Cat.Hom₂.ext
    ext1
    funext x
    exact Discrete.hom_eq
  naturality_comp := by
    intros
    apply Cat.Hom₂.ext
    ext1
    funext x
    exact Discrete.hom_eq

end RepresentedCone


end HodgeAtoms.Cones
