module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts
public import StacksFrontier.AlgebraicGeometry.Smooth.SmoothAtSpec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_ideal_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_section_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_model_mark_smooth

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

open TauCeti Stacks.InfinitesimalLifting

/-- In the expansion of the node model at its section and the unit ideal, a point where the
tautological quotient vanishes on the second summand is smooth over the base. -/
theorem expansionSheaf_nodeModel_section_smooth (A : Type u) [CommRing A] (a b : A)
    [(nodeAlgebraSectionSpec A a b).ker.sheaf.IsFinitePresentation]
    [(⊤ : (Spec (.of (NodeAlgebra A (a * b)))).IdealSheafData).sheaf.IsFinitePresentation]
    {T : Scheme.{u}}
    (z : T ⟶ projectiveBundle _ (expansionSheaf _ (nodeAlgebraSectionSpec A a b).ker ⊤))
    (hz : (Scheme.Modules.pullback (z)).map ((Scheme.Modules.pullback
          (projectiveBundle.projection _ (expansionSheaf _ (nodeAlgebraSectionSpec A a b).ker ⊤))).map
        (biprod.inr ≫ cokernel.π (expansionSheafMap _ (nodeAlgebraSectionSpec A a b).ker ⊤) ≫
          eqToHom (expansionSheaf_def _ (nodeAlgebraSectionSpec A a b).ker ⊤).symm) ≫
        projectiveBundle.universalQuotient _ (expansionSheaf _ (nodeAlgebraSectionSpec A a b).ker ⊤)) = 0) (x : T) :
    SmoothAt (projectiveBundle.projection _
        (expansionSheaf _ (nodeAlgebraSectionSpec A a b).ker ⊤) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (NodeAlgebra A (a * b))))) (z x) := by
  refine expansionSheaf_nodeModel_mark_smooth A a b (nodeAlgebraSectionSpec A a b).ker ⊤ ?_ ?_ z hz x
  · rw [nodeAlgebraSectionSpec_eq, expansionIdeal_specMap, CommRingCat.hom_ofHom,
      nodeAlgebra_ker_section]
  · have ht : (⊤ : (Spec (.of (NodeAlgebra A (a * b)))).IdealSheafData).sections ⊤ = ⊤ := by
      rw [Ideal.eq_top_iff_one, Scheme.IdealSheafData.one_mem_sections_iff_le_support_compl,
        Scheme.IdealSheafData.support_top]
      intro z _ hz
      exact hz
    rw [ht, Ideal.comap_top]

end HodgeAtoms.Stack
