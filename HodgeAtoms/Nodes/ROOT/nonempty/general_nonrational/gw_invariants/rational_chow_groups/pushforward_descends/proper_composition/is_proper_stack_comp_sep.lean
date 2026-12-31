module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.separated_comp

/-! # Separatedness of the composite of proper stack morphisms -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The composite of two proper morphisms of pseudofunctors on schemes has separated
projections: it is representable by algebraic spaces with separated projections. -/
@[blueprint "is_proper_stack_comp_sep"]
theorem isProperStack_comp_sep {A B C : SchPseudofunctor.{u}}
    (f : A.StrongTrans B) (g : B.StrongTrans C)
    (hf : IsProperStack f) (hg : IsProperStack g) :
    IsRepresentableWith IsSeparatedHom (f.vcomp g) := by
  refine ⟨hf.1, hg.2.1, ?_⟩
  intro T t
  obtain ⟨R, hR⟩ := hg.2.2 T t
  obtain ⟨Q, φ, hfac, hpb⟩ := spaceRep_vcomp_of_representable f g t hf R
  refine ⟨Q, ?_⟩
  rw [hfac]
  exact isSeparatedHom_comp_of_pullbacks φ R.toBase (fun Z z => by
    obtain ⟨W, k, q, h, hq⟩ := hpb Z z
    exact ⟨W, k, q, h, hq.1⟩) hR.1

end HodgeAtoms.Stack
