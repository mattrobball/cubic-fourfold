module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom.api.uc_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.universally_closed_comp_of_pullbacks

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For two strong transformations representable with the property of being proper, the projection
from any algebraic space representing the base change of their composite is universally closed. -/
@[blueprint "proper_composite_projection_universally_closed"]
theorem properCompositeProjection_universallyClosed {A B C : SchPseudofunctor.{u}}
    (f : A.StrongTrans B) (g : B.StrongTrans C)
    (hf : IsRepresentableWith (P := IsProperHom) f)
    (hg : IsRepresentableWith (P := IsProperHom) g)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans C)
    (R : SpaceRep (f.vcomp g) t) :
    IsUniversallyClosedHom R.toBase := by
  -- both f and g are representable with universally closed projections
  have hfUC : IsRepresentableWith (P := IsUniversallyClosedHom) f :=
    ⟨hf.1, hf.2.1, fun T' t' => by
      obtain ⟨S, hS⟩ := hf.2.2 T' t'
      exact ⟨S, hS.2.2⟩⟩
  have hgUC : IsRepresentableWith (P := IsUniversallyClosedHom) g :=
    ⟨hg.1, hg.2.1, fun T' t' => by
      obtain ⟨S, hS⟩ := hg.2.2 T' t'
      exact ⟨S, hS.2.2⟩⟩
  -- a representation Y of B ×_C h_T with universally closed projection
  obtain ⟨Y, hY⟩ := hgUC.2.2 T t
  -- the composite representation Q factoring through Y
  obtain ⟨Q, φ, hfac, hφ⟩ := spaceRep_vcomp_of_representable f g t hfUC Y
  have hQ : IsUniversallyClosedHom Q.toBase := by
    rw [hfac]
    exact isUniversallyClosedHom_comp_of_pullbacks φ Y.toBase hY hφ
  -- transport from Q to the given representation R along the isomorphism over the base
  obtain ⟨e, he⟩ := space_representation_iso_over_base R Q
  rw [← he]
  exact (isUniversallyClosedHom_comp_iso e Q.toBase).2 hQ

end HodgeAtoms.Stack
