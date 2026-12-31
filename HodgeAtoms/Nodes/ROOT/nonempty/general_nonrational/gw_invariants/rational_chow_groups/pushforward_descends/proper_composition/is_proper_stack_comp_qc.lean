module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.proper_stack_quasi_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.quasi_comp_of_pullbacks

/-! # Quasi-compactness of the composite of proper stack morphisms -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The composite of two proper morphisms of pseudofunctors on schemes has quasi-compact
projections: it is representable by algebraic spaces with quasi-compact projections. -/
@[blueprint "is_proper_stack_comp_qc"]
theorem isProperStack_comp_qc {A B C : SchPseudofunctor.{u}}
    (f : A.StrongTrans B) (g : B.StrongTrans C)
    (hf : IsProperStack f) (hg : IsProperStack g) :
    IsRepresentableWith IsQuasiCompactHom (f.vcomp g) := by
  have hfqc := properStack_quasiCompact f hf
  have hgqc := properStack_quasiCompact g hg
  refine ⟨hfqc.1, hgqc.2.1, ?_⟩
  intro T t
  obtain ⟨R, hR⟩ := hgqc.2.2 T t
  obtain ⟨Q, φ, hfac, hpb⟩ := spaceRep_vcomp_of_representable f g t hfqc R
  refine ⟨Q, ?_⟩
  rw [hfac]
  exact isQuasiCompactHom_comp_of_pullbacks φ R.toBase Q.isAlgebraicSpace
    R.isAlgebraicSpace hR hpb

end HodgeAtoms.Stack
