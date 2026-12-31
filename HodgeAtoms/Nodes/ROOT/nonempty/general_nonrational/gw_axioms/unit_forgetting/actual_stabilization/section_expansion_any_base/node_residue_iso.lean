module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_ideal_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_section_sheaf_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.ideal_residue_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.ideal_residue_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_dual_residue

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Limits TauCeti

/-- For the section of the standard node the quotient of the dual ideal is
isomorphic to the structure sheaf of the section. -/
theorem nodeSectionResidue_iso (A : Type u) [CommRing A] (a b : A) :
    let X := Spec (.of (NodeAlgebra A (a * b)))
    let I := (nodeAlgebraSectionSpec A a b).ker
    Nonempty (cokernel (C := X.Modules) (idealDualSection I) ≅
      cokernel (C := X.Modules) I.sheafι) := by
  intro X I
  have hI : I.sheaf.IsFinitePresentation := nodeSectionIdeal_isFinitePresentation A a b
  apply idealResidue_iso_of_affine I
  let R := CommRingCat.of (NodeAlgebra A (a * b))
  let e : R ≃+* Γ(X, ⊤) := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  let _ := RingHomInvPair.of_ringEquiv e
  let _ := RingHomInvPair.of_ringEquiv_symm e
  apply idealResidue_equiv_of_comap (e : R →+* Γ(X, ⊤)) (I.sections ⊤)
  apply nodeSectionDual_residueEquiv A a b
  change (I.sections ⊤).comap (Scheme.ΓSpecIso R).inv.hom = _
  unfold I
  rw [nodeAlgebraSectionSpec_eq, expansionIdeal_specMap]
  rfl

end HodgeAtoms.Stack
