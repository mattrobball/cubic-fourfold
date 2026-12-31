module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UnitFinitePresentationSite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.section_dual_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.cartier_dual_fp

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open MonoidalCategory MonoidalClosed TauCeti.AlgebraicGeometry.ProjectiveBundles

/-- Properness of the expansion at a closed section relative to any Cartier divisor. -/
theorem expansionProjection_isProper {C S : Scheme.{u}} {f : C ⟶ S}
    (hf : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne f)
    {δ : S ⟶ C} (hδ : δ ≫ f = 𝟙 S) [IsClosedImmersion δ]
    (J : C.IdealSheafData) (hJ : J.IsEffectiveCartier)
    [δ.ker.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation] :
    IsProper (projectiveBundle.projection C (expansionSheaf C δ.ker J)) := by
  have h₁ := sectionDual_isFinitePresentation hf hδ
  have h₂ := cartierDual_isFinitePresentation hJ
  have hO : (Scheme.Modules.unit C).IsFinitePresentation :=
    Stacks.SheafOfModules.Site.unit_isFinitePresentation (R := C.ringCatSheaf)
  have hK : (expansionSheaf C δ.ker J).IsFinitePresentation := by
    rw [expansionSheaf_def]
    exact Scheme.Modules.isFinitePresentation_cokernel (expansionSheafMap C δ.ker J)
  exact projectiveBundle.isProper_projection (expansionSheaf C δ.ker J)

end HodgeAtoms.Stack
