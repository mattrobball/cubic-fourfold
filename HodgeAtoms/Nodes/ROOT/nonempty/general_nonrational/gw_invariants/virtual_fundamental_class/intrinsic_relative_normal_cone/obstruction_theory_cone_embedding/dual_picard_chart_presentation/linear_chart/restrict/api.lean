module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».picard_stack_scalar_compatible_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.reindex
import TauCeti.CategoryTheory.Sites.Descent.Over

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe v u v' u' w

set_option backward.isDefEq.respectTransparency false

/-- Restriction to the site over an object preserves a linear Picard
equivalence together with its scalar compatibilities. -/
theorem chartPicardRestrictedLinear_scalarCompatibility
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{w}}
    {P Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
    (U : C)
    (LP : StructureSheafLinearPicardStack J O P)
    (LQ : StructureSheafLinearPicardStack J O Q)
    (F : PicardStackMorphism P Q
      (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
      (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
    (hF : ∀ c : C, (F.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence)
    (H : PicardStackScalarCompatibility LP LQ F) :
    let A := chartPicardRestrictedLinear U P LP
    let B := chartPicardRestrictedLinear U Q LQ
    ∃ G : PicardStackMorphism (P.over U) (Q.over U)
      (fun c => A.monoidal c.as.unop) (fun c => B.monoidal c.as.unop)
      (fun c => A.symmetric c.as.unop) (fun c => B.symmetric c.as.unop)
      (fun f => A.restrictionMonoidal f) (fun f => B.restrictionMonoidal f),
      (∀ c : Over U, (G.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence) ∧
      Nonempty (PicardStackScalarCompatibility A B G) := by
  intro A B
  exact ⟨F.reindex (Over.forget U).op, fun c => hF c.left, ⟨{
    scalarIso := fun c s => H.scalarIso c.left s
    restriction := fun f s p => H.restriction f.left s p
    one := fun c p => H.one c.left p
    zero := fun c p => H.zero c.left p
    mul := fun c s t p => H.mul c.left s t p
    scalarOnUnit := fun c s => H.scalarOnUnit c.left s }⟩⟩

end HodgeAtoms.Stack
