module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.existsMatchingMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.existsMatchingMap

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

/-- A matching map amounts to a chart satisfying the condition and a normalized map heterogeneously equal to its conormal map. -/
theorem NormalChartTransitivityData.existsMatchingMap_iff {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{w} E] {M G : E} {d : M ⟶ G} {LU : DerivedCategory.{w} E}
    (condition : NormalChartTransitivityData d LU → Prop)
    {ChartMap : Type w} (normalize : ChartMap → Prop) :
    NormalChartTransitivityData.existsMatchingMap condition normalize ↔
    ∃ (chart : NormalChartTransitivityData d LU) (map : ChartMap),
    normalize map ∧ HEq map chart.conormalMap ∧ condition chart := Iff.rfl

end HodgeAtoms.Stack
