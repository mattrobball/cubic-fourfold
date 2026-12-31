module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_etale
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.def.stack_layer.representable_with

/-! # Composites of representable étale morphisms of stacks -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The composite of two morphisms of pseudofunctors on schemes that are representable by
algebraic spaces with étale projections is again representable by algebraic spaces with étale
projections. -/
@[blueprint "def.stack_layer.users.dm_stacks.composition_representable_etale"]
lemma compositionRepresentableEtale {A B C : SchPseudofunctor.{u}}
    (f : A.StrongTrans B) (g : B.StrongTrans C)
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g) :
    IsRepresentableWith (HoldsViaSome @Etale) (f.vcomp g) := by
  refine ⟨hf.1, hg.2.1, ?_⟩
  intro T t
  obtain ⟨R, hR⟩ := hg.2.2 T t
  exact compositionRepresentableEtale_baseChange f g hf T t R hR

end HodgeAtoms.Stack
