module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_uc.composite_representation_of_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_uc.proper_composite_projection_universally_closed

/-! # Universal closedness of the composite of proper stack morphisms -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The composite of two proper morphisms of pseudofunctors on schemes has universally closed
projections: it is representable by algebraic spaces with universally closed projections. -/
@[blueprint "is_proper_stack_comp_uc"]
theorem isProperStack_comp_uc {A B C : SchPseudofunctor.{u}}
    (f : A.StrongTrans B) (g : B.StrongTrans C)
    (hf : IsProperStack f) (hg : IsProperStack g) :
    IsRepresentableWith IsUniversallyClosedHom (f.vcomp g) := by
  have hf' : IsRepresentableWith IsProperHom f := hf
  have hg' : IsRepresentableWith IsProperHom g := hg
  refine ⟨hf'.1, hg'.2.1, ?_⟩
  intro T t
  obtain ⟨R, hR⟩ := hg'.2.2 T t
  have hfRep : IsRepresentableWith (fun _ _ _ => True) f := by
    refine ⟨hf'.1, hf'.2.1, ?_⟩
    intro T' t'
    obtain ⟨R', _⟩ := hf'.2.2 T' t'
    exact ⟨R', trivial⟩
  obtain ⟨Rcomp⟩ := compositeRepresentation_of_representable f g hfRep T t R
  refine ⟨Rcomp, ?_⟩
  exact properCompositeProjection_universallyClosed f g hf' hg' T t Rcomp

end HodgeAtoms.Stack
