module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section

open CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Strong transformations into an algebraic space related by a modification are equal. -/
@[blueprint "strongTrans_eq_of_modification_ofAlgSpace"]
theorem strongTrans_eq_of_modification_ofAlgSpace {F : SchPseudofunctor.{u}} {M : AlgSpace.{u}}
    {η θ : F.StrongTrans (ofAlgSpace M).toSchPseudofunctor}
    (h : Nonempty (Pseudofunctor.StrongTrans.Modification η θ)) : η = θ := by
  obtain ⟨Γ⟩ := h
  apply strongTrans_eq_of_pt
  intro T x
  exact hom_eq M.obj ((Γ.app ⟨op T⟩).toNatTrans.app x)

end HodgeAtoms.Stack
