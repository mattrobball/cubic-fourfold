module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.RingTheory.Node.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.nodal_two_affines
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_node_charts

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- The expansion in the node model is a nodal relative curve. -/
theorem expansionSheaf_node_atWorstNodal (A : Type u) [CommRing A] (a b : A)
    (I J : (Spec (CommRingCat.of (NodeAlgebra A (a * b)))).IdealSheafData)
    [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (hI : (I.sections ⊤).comap (Scheme.ΓSpecIso (CommRingCat.of (NodeAlgebra A (a * b)))).inv.hom =
      Ideal.span {NodeAlgebra.coord (a * b) 0 - algebraMap A (NodeAlgebra A (a * b)) a,
        NodeAlgebra.coord (a * b) 1 - algebraMap A (NodeAlgebra A (a * b)) b})
    (hJ : (J.sections ⊤).comap (Scheme.ΓSpecIso (CommRingCat.of (NodeAlgebra A (a * b)))).inv.hom =
      ⊤) :
    let X := Spec (CommRingCat.of (NodeAlgebra A (a * b)))
    AtWorstNodalOfRelativeDimensionOne
      (projectiveBundle.projection X (expansionSheaf X I J) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (NodeAlgebra A (a * b))))) := by
  obtain ⟨i, j, g, h, hi, hj, hpi, hpj, _, _, _, _, hc⟩ :=
    expansionSheaf_nodeCharts A a b I J hI hJ
  exact atWorstNodal_of_twoAffineCharts _ i j g h hpi hpj hc
    (NodeAlgebra.atWorstNodalOfRelativeDimensionOne a)
    (NodeAlgebra.atWorstNodalOfRelativeDimensionOne b)

end HodgeAtoms.Stack
