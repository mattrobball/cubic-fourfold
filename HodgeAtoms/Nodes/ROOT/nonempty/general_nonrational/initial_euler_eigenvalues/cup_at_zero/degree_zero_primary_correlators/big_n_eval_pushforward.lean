module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.single_marking_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.degree_zero_primary_vanishing
import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
import HodgeAtoms.Blueprint.Attr
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Data.FinEnum.Option
import Mathlib.Topology.List

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped DirectSum

namespace HodgeAtoms

/-- For `n > 3` and degree zero, the evaluation pushforward of the virtual class vanishes in
every degree: the evaluation factors through the diagonal, and the pushed class lands in a Chow
group of `Y` of dimension `dim Y + n - 3 > dim Y`, hence is zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.big_n_eval_pushforward"]
theorem big_n_eval_pushforward (Y : SmoothProjectiveComplexVariety) (n : ℕ) (hn : 3 < n)
    (hA : ∀ (i j : Fin n),
      singleMarkingEvaluation Y n (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) i =
        singleMarkingEvaluation Y n (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) j) :
    let Yn := schemePower Y.over n
    let hYnProps := schemePower_projective_integral Y n
    letI : AlgebraicGeometry.IsIntegral Yn.left := hYnProps.1
    letI : IsLocallyNoetherian Yn.left := hYnProps.2.1
    letI : IsProjective Yn.hom := hYnProps.2.2.1
    letI : LocallyOfFiniteType Yn.hom := hYnProps.2.2.2.1
    letI : IsSeparated Yn.hom := hYnProps.2.2.2.2.1
    letI : QuasiCompact Yn.hom := hYnProps.2.2.2.2.2
    letI : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
    letI : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) := hYnProps.2.2.2.1
    let M := stableMapDMRealization Y n (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    let hMdata := stableMapDMRealization_properties.{0} Y n (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    let hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack M :=
      ⟨hMdata.2.2.2.1, hMdata.2.2.2.2.1, hMdata.2.2.1⟩
    let YnStack : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
    let hYn : IsDeligneMumford YnStack.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack YnStack ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack YnStack :=
      schemeStackOver_dm_ft Yn
    let ev : StackOver.Hom M YnStack := evaluationProductMorphism Y n (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    let hEvProper : IsProperMorphismDMStacks hM hYn ev :=
      properDMStack_hom_isProper hM hYn hMdata.2.2.2.2.2 ev
    ∀ k : ℤ, chowProperPushforward ℂ k hM hYn ev hEvProper (virtualFundamentalClass Y n (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) k) = 0 := by
  intro Yn hYnProps M hMdata hM YnStack hYn ev hEvProper k
  let d := Classical.choose (AlgebraicGeometry.Smooth.exists_smoothOfRelativeDimension Y.structureMap)
  letI : AlgebraicGeometry.SmoothOfRelativeDimension d Y.structureMap :=
    Classical.choose_spec (AlgebraicGeometry.Smooth.exists_smoothOfRelativeDimension Y.structureMap)
  letI : SecondCountableTopology (ComplexPoint Y.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology Y.over
  letI : IsGrothendieckProjective (Y.over.left ↘ Spec (.of ℂ)) :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  obtain ⟨L, hL⟩ := HodgeAtoms.projectiveHasAmpleInvertibleSheaf ℂ Y.over.left
  have hdegree : ((TopCat.of (ComplexPoint Y.over)).integralKronecker 2
      (((TopCat.of (ComplexPoint Y.over)).integralCohomologyEquiv 2).symm
        ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
          (HodgeAtoms.algebraicLineBundleFirstChernClass Y.over d L))))
      (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2
        (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))) = 0 := by
    simp
  have hvanish := HodgeAtoms.degree_zero_primary_vanishing Y n L hL
    (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (by omega) hdegree
  rcases hvanish with ⟨⟨hM', hP', hEvProper', hpush⟩, _⟩
  exact hpush k

end HodgeAtoms
