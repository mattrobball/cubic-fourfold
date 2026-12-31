module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_lft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_uc
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition

/-! # Composites of representable proper morphisms of stacks are proper -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The composite of two proper morphisms of pseudofunctors on schemes (representable by
algebraic spaces with proper projections to test schemes) is proper. -/
@[blueprint "is_proper_stack_comp"]
theorem isProperStack_comp {A B C : SchPseudofunctor.{u}}
    (f : A.StrongTrans B) (g : B.StrongTrans C)
    (hf : IsProperStack f) (hg : IsProperStack g) :
    IsProperStack (f.vcomp g) := by
  have hf' : IsRepresentableWith IsProperHom f := hf
  have hg' : IsRepresentableWith IsProperHom g := hg
  have hsepRep : IsRepresentableWith IsSeparatedHom (f.vcomp g) :=
    isProperStack_comp_sep f g hf hg
  have hqcRep : IsRepresentableWith IsQuasiCompactHom (f.vcomp g) :=
    isProperStack_comp_qc f g hf hg
  have hlftRep : IsRepresentableWith (HoldsViaSome @LocallyOfFiniteType) (f.vcomp g) :=
    isProperStack_comp_lft f g hf hg
  have hucRep : IsRepresentableWith IsUniversallyClosedHom (f.vcomp g) :=
    isProperStack_comp_uc f g hf hg
  refine ⟨hf'.1, hg'.2.1, ?_⟩
  intro T t
  obtain ⟨Rsep, hsep⟩ := hsepRep.2.2 T t
  obtain ⟨Rqc, hqc⟩ := hqcRep.2.2 T t
  obtain ⟨Rlft, hlft⟩ := hlftRep.2.2 T t
  obtain ⟨Ruc, huc⟩ := hucRep.2.2 T t
  -- Transfer the three extra properties to Rsep via representation invariance.
  have hqc' : IsQuasiCompactHom Rsep.toBase :=
    (representation_invariance (P := IsQuasiCompactHom)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) Rsep Rqc).2 hqc
  have hlft' : HoldsViaSome @LocallyOfFiniteType Rsep.toBase :=
    (representation_invariance (P := HoldsViaSome @LocallyOfFiniteType)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) Rsep Rlft).2 hlft
  have huc' : IsUniversallyClosedHom Rsep.toBase :=
    (representation_invariance (P := IsUniversallyClosedHom)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) Rsep Ruc).2 huc
  have hproper : IsProperHom Rsep.toBase := ⟨hsep, ⟨hqc', hlft'⟩, huc'⟩
  exact ⟨Rsep, hproper⟩

end HodgeAtoms.Stack
