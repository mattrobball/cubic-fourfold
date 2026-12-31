module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_projection_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_section_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_projection_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.bundle_geometrically_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.proper_connected_comp
import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

/-- A nodal expansion of a prestable family along a section and a Cartier
divisor is itself a prestable family. -/
theorem expansionSheaf_prestableFamily {C S : Scheme.{u}} {f : C ⟶ S} [PrestableFamily f]
    {δ : S ⟶ C} (hδ : δ ≫ f = 𝟙 S) (J : C.IdealSheafData)
    [δ.ker.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (hJ : J.IsEffectiveCartier)
    (hn : AtWorstNodalOfRelativeDimensionOne
      (projectiveBundle.projection C (expansionSheaf C δ.ker J) ≫ f)) :
    PrestableFamily (projectiveBundle.projection C (expansionSheaf C δ.ker J) ≫ f) := by
  have hf := PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := f)
  have : IsClosedImmersion δ := δ.isClosedImmersion_of_comp_eq_id hδ
  let p := projectiveBundle.projection C (expansionSheaf C δ.ker J)
  have : IsProper p := expansionProjection_isProper hf hδ J hJ
  obtain ⟨l, hl, _⟩ := expansionSheaf_liftSection hf hδ J
  have : Surjective p := expansionProjection_surjective δ J hJ l hl
  have : GeometricallyConnected p :=
    projectiveBundle_geometricallyConnected (expansionSheaf C δ.ker J)
  have : GeometricallyConnected (p ≫ f) := geometricallyConnected_comp_of_isProper p f
  exact { atWorstNodalOfRelativeDimensionOne := hn }

end HodgeAtoms.Stack
