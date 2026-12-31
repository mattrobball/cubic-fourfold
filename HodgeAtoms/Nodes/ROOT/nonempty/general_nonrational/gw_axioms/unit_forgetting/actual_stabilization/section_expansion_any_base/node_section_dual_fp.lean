module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_section_sheaf_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.ideal_dual_spec_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_module_finite_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_ideal_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_section_kernel

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open MonoidalCategory MonoidalClosed TauCeti

/-- The dual of the ideal sheaf of the standard nodal section is finitely presented. -/
theorem nodeSectionDual_isFinitePresentation (A : Type u) [CommRing A] (a b : A) :
    ((ihom (nodeAlgebraSectionSpec A a b).ker.sheaf).obj
      (𝟙_ (Spec (.of (NodeAlgebra A (a * b)))).Modules)).IsFinitePresentation := by
  have hσ := nodeSectionIdeal_isFinitePresentation A a b
  apply idealDualSpec_isFinitePresentation
  rw [nodeAlgebraSectionSpec_eq, expansionIdeal_specMap]
  let R := NodeAlgebra A (a * b)
  change Module.FinitePresentation R
    (↥(RingHom.ker (NodeAlgebra.lift (a * b) a b (by simp)).toRingHom) →ₗ[R] R)
  rw [nodeAlgebra_ker_section]
  exact (expansionModule_top_equiv R _).finitePresentation_iff.mp
    (nodeExpansionModule_finitePresentation A a b)

end HodgeAtoms.Stack
