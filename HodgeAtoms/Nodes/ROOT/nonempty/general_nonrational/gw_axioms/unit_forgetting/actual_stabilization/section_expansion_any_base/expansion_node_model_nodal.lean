module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_node_nodal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_ideal_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_section_kernel

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

/-- Nodality of the expansion of the model with its actual section ideal. -/
theorem expansion_nodeModel_atWorstNodal (A : Type u) [CommRing A] (a b : A)
    [(nodeAlgebraSectionSpec A a b).ker.sheaf.IsFinitePresentation]
    [(⊤ : (Spec (.of (NodeAlgebra A (a * b)))).IdealSheafData).sheaf.IsFinitePresentation] :
    AtWorstNodalOfRelativeDimensionOne
      (projectiveBundle.projection _ (expansionSheaf _ (nodeAlgebraSectionSpec A a b).ker ⊤) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (NodeAlgebra A (a * b))))) := by
  apply expansionSheaf_node_atWorstNodal A a b
  · rw [nodeAlgebraSectionSpec_eq, expansionIdeal_specMap]
    exact nodeAlgebra_ker_section A a b
  · let X := Spec (.of (NodeAlgebra A (a * b)))
    have ht : (⊤ : X.IdealSheafData).sections ⊤ = ⊤ := by
      rw [Ideal.eq_top_iff_one, Scheme.IdealSheafData.one_mem_sections_iff_le_support_compl,
        Scheme.IdealSheafData.support_top]
      intro x _ hx
      exact hx
    rw [ht, Ideal.comap_top]

end HodgeAtoms.Stack
