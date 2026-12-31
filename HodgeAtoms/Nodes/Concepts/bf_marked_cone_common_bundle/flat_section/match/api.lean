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

/-- A chosen chart with a normalized conormal map can be reused for any
condition verified on that same chart. -/
theorem markedMatchingMapIntro {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{w} E] {M G : E} {d : M ⟶ G} {LU : DerivedCategory.{w} E}
    {ChartMap : Type w} {normalize : ChartMap → Prop}
    (chart : NormalChartTransitivityData d LU) (m : ChartMap) (hn : normalize m)
    (he : HEq m chart.conormalMap) {condition : NormalChartTransitivityData d LU → Prop}
    (hc : condition chart) :
    NormalChartTransitivityData.existsMatchingMap condition normalize :=
  ⟨chart, m, hn, he, hc⟩

end HodgeAtoms.Stack
