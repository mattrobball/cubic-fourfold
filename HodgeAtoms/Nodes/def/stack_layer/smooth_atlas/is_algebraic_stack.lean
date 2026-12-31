module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.etale_local_atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.space_rep_of_atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_etale_descent

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A stack in groupoids with a smooth atlas is an algebraic stack (Stacks Project, Tag 05UL):
every map from the stack of a scheme is representable by algebraic spaces, and the given atlas
witnesses the smooth-atlas clause. -/
@[blueprint "def.stack_layer.smooth_atlas.is_algebraic_stack"]
theorem SmoothAtlas.isAlgebraicStack (F : StackInGroupoids.{u})
    (V : SmoothAtlas F.toSchPseudofunctor) : IsAlgebraicStack F := by
  refine ⟨fun A a => ?_, ⟨V⟩⟩
  refine ⟨(schemeStack A).isGroupoid, F.isGroupoid, fun T t => ?_⟩
  obtain ⟨W, q, s, hq_etale, hq_joint, hlift⟩ := V.etaleLocalAtlasLift F t
  have hlocal : ∀ x, Nonempty (SpaceRep a ((q x).vcomp t)) := fun x =>
    V.spaceRep_of_atlasLift F a (s x) _ (hlift x)
  obtain ⟨R⟩ := spaceRep_descends_etale_local a t W q hq_etale
    (fun x => ⟨x, hq_joint x⟩) hlocal
  exact ⟨R, trivial⟩

end HodgeAtoms.Stack
