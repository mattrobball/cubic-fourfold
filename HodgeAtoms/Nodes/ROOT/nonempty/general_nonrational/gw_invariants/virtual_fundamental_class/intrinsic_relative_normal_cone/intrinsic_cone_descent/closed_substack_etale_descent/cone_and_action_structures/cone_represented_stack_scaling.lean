module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_domain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.pointIso
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false

namespace RepresentedCone

attribute [local instance] CategoryTheory.uliftCategory

local notation "fibre(" W ", " T ")" => (schemeStack W).toSchPseudofunctor.obj ⟨op T⟩

variable {S U : Scheme.{u}} (sU : U ⟶ S) (C : Over U)
set_option hygiene false in
local notation "L" => (AffineSpace PUnit.{u + 1} U).asOver U
set_option hygiene false in
local notation "D" => actionDomain (schemeStack U) (schemeStack C.left)
  (HodgeAtoms.schemeStackMap C.hom) (HodgeAtoms.schemeStackMap sU)

/-- Pointwise isomorphisms in a represented scheme fibre assemble uniquely. -/
@[blueprint "HodgeAtoms.Cones.RepresentedCone.schemePointNatIso"]
def schemePointNatIso {K : Type*} [Category K] {W T : Scheme.{u}}
    {F G : K ⥤ fibre(W, T)} (h : ∀ x, (F.obj x).down.as = (G.obj x).down.as) : F ≅ G :=
  NatIso.ofComponents (fun x => pointIso (h x)) (fun _ => Discrete.hom_eq)


end RepresentedCone


end HodgeAtoms.Cones
