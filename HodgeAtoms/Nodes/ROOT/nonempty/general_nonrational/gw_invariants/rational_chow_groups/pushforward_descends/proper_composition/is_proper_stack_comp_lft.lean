module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_lft.composition_representable_lft

/-! # Local finite type of the composite of proper stack morphisms -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For two proper morphisms of pseudofunctors on schemes, the pullback of their composite to
each test scheme `T` is represented by an algebraic space `X` with an étale presentation
`U ⟶ X` for which `U ⟶ T` is locally of finite type. -/
@[blueprint "is_proper_stack_comp_lft"]
theorem isProperStack_comp_lft {A B C : SchPseudofunctor.{u}}
    (f : A.StrongTrans B) (g : B.StrongTrans C)
    (hf : IsProperStack f) (hg : IsProperStack g) :
    IsRepresentableWith (HoldsViaSome @LocallyOfFiniteType) (f.vcomp g) := by
  have hfLft : IsRepresentableWith (HoldsViaSome @LocallyOfFiniteType) f := by
    refine ⟨hf.1, hf.2.1, ?_⟩
    intro T t
    obtain ⟨R, hR⟩ := hf.2.2 T t
    rcases hR with ⟨_, ⟨_, hLft⟩, _⟩
    exact ⟨R, hLft⟩
  have hgLft : IsRepresentableWith (HoldsViaSome @LocallyOfFiniteType) g := by
    refine ⟨hg.1, hg.2.1, ?_⟩
    intro T t
    obtain ⟨R, hR⟩ := hg.2.2 T t
    rcases hR with ⟨_, ⟨_, hLft⟩, _⟩
    exact ⟨R, hLft⟩
  exact compositionRepresentableLocallyOfFiniteType f g hfLft hgLft

end HodgeAtoms.Stack
