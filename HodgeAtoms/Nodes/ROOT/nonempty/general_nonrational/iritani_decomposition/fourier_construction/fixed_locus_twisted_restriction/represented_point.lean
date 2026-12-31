module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marks.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A represented class in stable range gives a geometric point of the
stack underlying the equivariant Chow construction. -/
theorem bigJFixed_represented_point (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ∈ representedStableMapHomologyClasses Y.over d)
    (n : ℕ) (hn : β ≠ 0 ∨ 3 ≤ n)
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T) :
    Nonempty (GeometricPoint (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver.X) := by
  let S := Spec (CommRingCat.of ℂ)
  let X := (stableMapEquivariantChowStack Y T hT n β ρ).toStackOver.X
  let := degreeStableMapProperty_isClosed Y n β
  obtain ⟨x⟩ := bigJFixed_change_marks Y d β hβ n hn
  refine ⟨{ K := ℂ, point := (StackInGroupoids.yonedaEquiv S X).inverse.obj ?_ }⟩
  exact SliceExtension.mk (F := (degreeStableMapProperty Y n β).fullsubcategory) (𝟙 S) x

end HodgeAtoms
