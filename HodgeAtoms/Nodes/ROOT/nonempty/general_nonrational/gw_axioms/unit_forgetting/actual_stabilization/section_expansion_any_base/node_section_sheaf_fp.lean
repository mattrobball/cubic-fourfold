module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.ker_spec_map_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_algebra_section_ideal_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_section_kernel

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The ideal sheaf of the standard nodal section is finitely presented. -/
theorem nodeSectionIdeal_isFinitePresentation (A : Type u) [CommRing A] (a b : A) :
    (nodeAlgebraSectionSpec A a b).ker.sheaf.IsFinitePresentation := by
  rw [nodeAlgebraSectionSpec_eq]
  apply kerSpecMap_isFinitePresentation
  change Module.FinitePresentation (TauCeti.NodeAlgebra A (a * b))
    ↥(RingHom.ker (TauCeti.NodeAlgebra.lift (a * b) a b (by simp)).toRingHom)
  rw [nodeAlgebra_ker_section]
  exact nodeAlgebra_sectionIdeal_finitePresentation A a b

end HodgeAtoms.Stack
