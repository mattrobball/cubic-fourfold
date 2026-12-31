module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

set_option warn.classDefReducibility false in
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "DerEt[" X "]" => DerivedCategory.{1} (ModEt[X])
set_option quotPrecheck false in
local notation "single₀[" X "]" => DerivedCategory.singleFunctor (ModEt[X]) 0
set_option quotPrecheck false in
local notation "step₀₁" => (show (ComplexShape.up ℤ).Rel 0 1 from by decide)

/-- The rank of the index of a vector bundle of rank `r` on `Y` is `r + c₁ · β`. -/
@[blueprint "universal_curve_pushforward_rank"]
def UniversalCurvePushforwardRank (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : StableMapUniversalCurve Y n β)
    (r : ℕ) (V₀ : FiniteLocallyFreeSheaf.FixedRank Y.scheme r) : Prop :=
  let hMall := stableMapDMRealization_dm Y n β
  let hM := hMall.1
  let V : ModEt[schemeStack Y.scheme] := (normalChartEtaleModule Y.scheme).obj V₀.obj.obj
  ∀ R : StableMapIndexResolution U hM V,
        let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
        letI : SmoothOfRelativeDimension hd.choose Y.over.hom := hd.choose_spec
        letI : SecondCountableTopology (ComplexPoint Y.over) :=
          @ComplexPoint.secondCountableTopology Y.over _ _
            (SmoothOfRelativeDimension.smooth hd.choose Y.over.hom)
        let X := TopCat.of (ComplexPoint Y.over)
        let c := algebraicVectorBundleFirstChernClass Y.over hd.choose r V₀
        (R.rankA : ℤ) - R.rankB = r +
          (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom c)).hom
            (HodgeAtoms.IntegralKronecker.homologyComparison X 2 β)

end HodgeAtoms.Stack
