module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
public import Mathlib.CategoryTheory.Endomorphism
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.stage_loops
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.labelled_fixed_object
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.isogeny_stage.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.global_labels.api

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u v r w z
theorem seidelStageIdentity {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,z}}
    (A : CoherentGroupPresheafAction G F) {U V : C} (i : V ⟶ U)
    (h : V = U) (hi : i = eqToHom h) (x : F.obj ⟨op U⟩) :
    ∃ x' : F.obj ⟨op U⟩, (actionFiberInclusion A V).obj
      ((F.map i.op.toLoc).toFunctor.obj x) = (actionFiberInclusion A U).obj x' ∧
      Nonempty (x' ≅ x) := by
  subst V
  subst i
  exact ⟨_,rfl,⟨(Cat.Hom.toNatIso (F.mapId ⟨op U⟩)).app x⟩⟩
end HodgeAtoms
