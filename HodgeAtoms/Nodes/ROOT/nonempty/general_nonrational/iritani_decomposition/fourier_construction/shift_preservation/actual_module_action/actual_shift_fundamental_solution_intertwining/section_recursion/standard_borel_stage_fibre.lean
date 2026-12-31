module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_curves
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicGeometry.Morphisms.Projective

public noncomputable section


open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The fibre of a finite model is a closed subvariety. -/
@[blueprint "HodgeAtoms.StandardBorelStage.fibre_isClosedImmersion"]
theorem StandardBorelStage.fibre_isClosedImmersion {s : ℕ} {b : StandardBorelBase s}
    {W : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)] (V : StandardBorelStage b W)
    (w : ComplexPoint (standardBorelPair s).torsorObject.E) : AlgebraicGeometry.IsClosedImmersion (V.fibre w).left := by
  exact V.fibre_left_isClosedImmersion w

/-- A curve class of a finite model whose image in a larger finite model is a class of the fibre is
itself a class of the fibre. -/
@[blueprint "HodgeAtoms.StandardBorelStage.pushforward_unique"]
theorem StandardBorelStage.pushforward_unique {s : ℕ} {b : StandardBorelBase s}
    {F E : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X F.over] [MulAction ℂˣ (ComplexPoint F.over)]
    [ContinuousSMul ℂˣ (ComplexPoint F.over)]
    [ModObj (T₁).X E.over] [MulAction ℂˣ (ComplexPoint E.over)]
    [ContinuousSMul ℂˣ (ComplexPoint E.over)]
    (hF : IsRankOneTorusAction F) (hE : IsRankOneTorusAction E)
    (V' : StandardBorelStage b F) (V : StandardBorelStage b E)
    (j : F.over ⟶ E.over) [AlgebraicGeometry.IsClosedImmersion j.left]
    (hinj : Function.Injective (numericalInclusionPushforward (Z := F) (Y := E) j.left (Over.w j)))
    (G : V'.variety.over ⟶ V.variety.over) [AlgebraicGeometry.IsClosedImmersion G.left]
    (hG : ∀ w, V'.fibre w ≫ G = j ≫ V.fibre w) (hb : G.left ≫ V.bundle.hom = V'.bundle.hom)
    (w : ComplexPoint (standardBorelPair s).torsorObject.E)
    [AlgebraicGeometry.IsClosedImmersion (V'.fibre w).left]
    (d : effectiveNumericalCurveClasses F.structureMap)
    (δ : effectiveNumericalCurveClasses V'.variety.structureMap)
    (h : numericalInclusionPushforward (Z := V'.variety) (Y := V.variety) G.left (Over.w G) δ =
      numericalInclusionPushforward (Z := V'.variety) (Y := V.variety) G.left (Over.w G)
        (numericalInclusionPushforward (Z := F) (Y := V'.variety) (V'.fibre w).left (Over.w (V'.fibre w)) d)) :
    δ = numericalInclusionPushforward (Z := F) (Y := V'.variety) (V'.fibre w).left (Over.w (V'.fibre w)) d := by
  exact StandardBorelStage.fibre_curveClass_unique hF hE V' V j hinj G hG hb w d δ h

end HodgeAtoms
