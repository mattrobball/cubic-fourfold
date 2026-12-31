module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.coherent_slice_comparison_of_total

public section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- `StackOver.ofSliceMap` agrees coherently with its defining slice strong transformation on
every slice fibre inclusion and under pullbacks. -/
@[blueprint "of_slice_map_coherent_slice_comparison"]
theorem StackOver.ofSliceMap_sliceComparison {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) :
    let qLeft : sliceExtension F ⟶ sliceExtension H :=
      (StackOver.ofSliceMap hFG hHG hFS hHS α).left
    IsCoherentSliceComparison rfl rfl α qLeft := by
  exact coherentSliceComparison_of_total α
    (StackOver.ofSliceMap hFG hHG hFS hHS α).left
    (StackOver.ofSliceMapComparison hFG hHG hFS hHS α)
    (StackOver.ofSliceMapComparison_vertical hFG hHG hFS hHS α)

end HodgeAtoms.Stack
