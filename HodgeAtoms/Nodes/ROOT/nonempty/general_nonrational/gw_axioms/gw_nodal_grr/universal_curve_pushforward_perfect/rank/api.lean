module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The rank formula of a two-term resolution, read with any relative dimension of the target. -/
theorem UniversalCurvePushforwardRank.rank_eq {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {U : StableMapUniversalCurve Y n β} {r : ℕ}
    {V₀ : FiniteLocallyFreeSheaf.FixedRank Y.scheme r}
    (hRank : UniversalCurvePushforwardRank Y n β U r V₀)
    (d : ℕ) [inst : SmoothOfRelativeDimension d Y.over.hom]
    (R : StableMapIndexResolution U (stableMapDMRealization_dm Y n β).1
      ((normalChartEtaleModule Y.scheme).obj V₀.obj.obj)) :
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      letI : Smooth Y.over.hom := SmoothOfRelativeDimension.smooth d Y.over.hom
      ComplexPoint.secondCountableTopology Y.over
    (R.rankA : ℤ) - R.rankB = (r : ℤ) +
      ((TopCat.of (ComplexPoint Y.over)).singularKronecker ℤ 2
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
          (algebraicVectorBundleFirstChernClass Y.over d r V₀))).hom
        (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2 β) := by
  have hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  have key : d = hd.choose := by
    have hm : SmoothOfRelativeDimension hd.choose Y.over.hom := hd.choose_spec
    exact Stacks.AlgebraicGeometry.smoothOfRelativeDimension_unique Y.over.hom
      (x := genericPoint Y.over.left) (U := ⊤) (V := ⊤) trivial trivial
      (IsZariskiLocalAtSource.comp inst _) (IsZariskiLocalAtSource.comp hm _)
  subst key
  exact hRank R

end HodgeAtoms.Stack
