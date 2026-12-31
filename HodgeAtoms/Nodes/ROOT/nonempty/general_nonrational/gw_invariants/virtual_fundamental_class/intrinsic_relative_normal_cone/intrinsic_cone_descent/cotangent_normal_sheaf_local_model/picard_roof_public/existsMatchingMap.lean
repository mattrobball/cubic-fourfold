module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.NormalChartTransitivityData
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w













/-- Some chart data satisfy the given condition and have the specified normalized map. -/
def NormalChartTransitivityData.existsMatchingMap {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{w} E] {M G : E} {d : M ⟶ G} {LU : DerivedCategory.{w} E}
    (condition : NormalChartTransitivityData d LU → Prop)
    {ChartMap : Type w} (normalize : ChartMap → Prop) : Prop :=
  ∃ (chart : NormalChartTransitivityData d LU) (map : ChartMap),
    normalize map ∧ HEq map chart.conormalMap ∧ condition chart


end HodgeAtoms.Stack
