module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.GroupTheory.Finiteness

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

/-- The Chern character and the total Chern class of the index of a vector bundle on `Y` do not depend
on the two-term resolution. -/
@[blueprint "universal_curve_pushforward_chern"]
def UniversalCurvePushforwardChern (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : StableMapUniversalCurve Y n β)
    (V₀ : FiniteLocallyFreeSheaf Y.scheme) : Prop :=
  let M := stableMapDMRealization Y n β
  let hMall := stableMapDMRealization_dm Y n β
  let hM := hMall.1
  let V : ModEt[schemeStack Y.scheme] := (normalChartEtaleModule Y.scheme).obj V₀.obj
  ∀ R R' : StableMapIndexResolution U hM V,
        let ch (E : StackFiniteLocallyFreeModule M.X) (ρ : ℕ) (hE) :=
          (dmStackChernCharacter M hMall).1 E ρ hE
        let ct (E : StackFiniteLocallyFreeModule M.X) (ρ : ℕ) (hE) :
            PowerSeries (Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup M.X m)) :=
          PowerSeries.mk (chernOperationTotal M hMall E ρ hE)
        (∀ (k : ℕ) (m : ℤ),
          ch R.EA R.rankA R.rank_A k m - ch R.EB R.rankB R.rank_B k m =
            ch R'.EA R'.rankA R'.rank_A k m - ch R'.EB R'.rankB R'.rank_B k m) ∧
        IsUnit (ct R.EB R.rankB R.rank_B) ∧
        ct R.EA R.rankA R.rank_A * Ring.inverse (ct R.EB R.rankB R.rank_B) =
          ct R'.EA R'.rankA R'.rank_A * Ring.inverse (ct R'.EB R'.rankB R'.rank_B)

end HodgeAtoms.Stack
