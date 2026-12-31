module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_projection_etale
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.def.stack_layer.representable_with

/-! # Base change of a composite with a representable étale map -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Given an étale algebraic-space representation of the base change of the second map,
and a representable étale first map, the base change of the composite admits an étale
algebraic-space representation. -/
@[blueprint "def.stack_layer.users.dm_stacks.base_change_etale"]
lemma compositionRepresentableEtale_baseChange {A B C : SchPseudofunctor.{u}}
    (f : A.StrongTrans B) (g : B.StrongTrans C)
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans C)
    (R : SpaceRep g t)
    (hR : HoldsViaSome @Etale R.toBase) :
    ∃ Q : SpaceRep (f.vcomp g) t, HoldsViaSome @Etale Q.toBase := by
  obtain ⟨Q⟩ := compositeRepresentation f g hf T t R
  exact ⟨Q, compositeProjectionEtale f g hf T t R hR Q⟩

end HodgeAtoms.Stack
