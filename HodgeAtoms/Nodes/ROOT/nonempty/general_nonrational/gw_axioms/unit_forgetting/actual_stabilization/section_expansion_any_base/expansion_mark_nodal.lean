module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.RingTheory.Node.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
import TauCeti.AlgebraicGeometry.AffineSpace.Line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.nodal_two_affines
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_mark_charts

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- The expansion in the marking collision model is a nodal relative curve. -/
theorem expansionSheaf_mark_atWorstNodal (A : Type u) [CommRing A] (a : A)
    (I J : (Spec (CommRingCat.of (Polynomial A))).IdealSheafData)
    [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (hI : (I.sections ⊤).comap (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).inv.hom =
      Ideal.span {Polynomial.X - Polynomial.C a})
    (hJ : (J.sections ⊤).comap (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).inv.hom =
      Ideal.span {Polynomial.X}) :
    let X := Spec (CommRingCat.of (Polynomial A))
    AtWorstNodalOfRelativeDimensionOne
      (projectiveBundle.projection X (expansionSheaf X I J) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A)))) := by
  obtain ⟨i, j, g, h, hi, hj, hpi, hpj, _, _, hc⟩ :=
    expansionSheaf_markCharts A a I J hI hJ
  exact atWorstNodal_of_twoAffineCharts _ i j g h hpi hpj hc
    (NodeAlgebra.atWorstNodalOfRelativeDimensionOne a)
    (AtWorstNodalOfRelativeDimensionOne.of_smooth _)

end HodgeAtoms.Stack
