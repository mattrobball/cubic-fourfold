module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_eq
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character.api
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation.api
public import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.chern_polynomial_operation_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped IsMulCommutative
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}


/-- Proper pushforward intertwines the homogeneous Chern characters. -/
theorem dmStackChernCharacter_properPushforward
    {N M : StackOver (Spec (CommRingCat.of ℂ))}
    (hN : IsSeparatedDMFiniteType N) (hM : IsSeparatedDMFiniteType M)
    (f : StackOver.Hom N M) (hf : IsProperMorphismDMStacks hN hM f)
    (E : StackFiniteLocallyFreeModule M.X) (e : ℕ)
    (he : ∀ z t, (E.pullback z).rank t = e) (k : ℕ) (m : ℤ) (x : rationalChowGroup N.X m) :
    chowProperPushforward ℂ (m - (k : ℤ)) hN hM f hf
      ((dmStackChernCharacter N hN).1 (stackFiniteLocallyFree_pullback f.left E) e
        (stackFiniteLocallyFree_pullback_rank f.left E e he) k m x) =
    (dmStackChernCharacter M hM).1 E e he k m (chowProperPushforward ℂ m hN hM f hf x) := by
  rw [(dmStackChernCharacter_def N hN).1 (stackFiniteLocallyFree_pullback f.left E) e
        (stackFiniteLocallyFree_pullback_rank f.left E e he) k m,
      (dmStackChernCharacter_def M hM).1 E e he k m]
  exact chernPolynomialOperation_properPushforward hN hM f hf E e he
    (TauCeti.chernCharacterPolynomial e k) k m x

/-- For a change in markings the index projection formula only requires
comparison of ordinary direct images of generated bundles. -/
theorem qrrFlowGRRIndexProjection {p : ℕ}
    (U : StableMapUniversalCurve Y n β) (T : StableMapUniversalCurve Y p β)
    (V : ModEt[schemeStack Y.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V)
    (R : StableMapIndexResolution U (stableMapDMRealization_dm Y n β).1 V)
    (f : StackOver.Hom (stableMapDMRealization Y p β) (stableMapDMRealization Y n β))
    (hf : IsProperMorphismDMStacks (stableMapDMRealization_dm Y p β)
      (stableMapDMRealization_dm Y n β) f)
    (bc : ∀ (D : ModEt[schemeStack Y.scheme]),
      SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) D →
      (∃ gen : D.GeneratingSections, gen.IsFiniteType) →
      ∀ E : StackFiniteLocallyFreeModule (stableMapDMRealization Y n β).X,
      Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
        (stackFiniteLocallyFree_toEtale E) ≅ U.pushPull (stableMapDMRealization_dm Y n β).1 D) →
      Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback f.left E)) ≅
          T.pushPull (stableMapDMRealization_dm Y p β).1 D))
    (k : ℕ) (m : ℤ) (x : rationalChowGroup (stableMapDMRealization Y p β).X m) :
    chowProperPushforward ℂ (m - (k : ℤ)) (stableMapDMRealization_dm Y p β)
        (stableMapDMRealization_dm Y n β) f hf (stableMapIndexChernCharacter p β V hV k m x) =
      stableMapIndexChernCharacter n β V hV k m
        (chowProperPushforward ℂ m (stableMapDMRealization_dm Y p β)
          (stableMapDMRealization_dm Y n β) f hf x) := by
  let S : StableMapIndexResolution T (stableMapDMRealization_dm Y p β).1 V :=
    ⟨R.A, R.B, R.a, R.b, R.w, R.shortExact, R.finiteLocallyFree_A, R.finiteLocallyFree_B,
      R.generated_A, R.generated_B, stackFiniteLocallyFree_pullback f.left R.EA,
      stackFiniteLocallyFree_pullback f.left R.EB,
      bc R.A R.finiteLocallyFree_A R.generated_A R.EA R.represents_A,
      bc R.B R.finiteLocallyFree_B R.generated_B R.EB R.represents_B, R.rankA, R.rankB,
      stackFiniteLocallyFree_pullback_rank f.left R.EA R.rankA R.rank_A,
      stackFiniteLocallyFree_pullback_rank f.left R.EB R.rankB R.rank_B⟩
  rw [stableMapIndexChernCharacter_eq T V hV S k m,
    stableMapIndexChernCharacter_eq U V hV R k m, S.chernCharacter_def k m,
    R.chernCharacter_def k m, LinearMap.sub_apply, LinearMap.sub_apply, map_sub]
  have proj := dmStackChernCharacter_properPushforward (stableMapDMRealization_dm Y p β)
    (stableMapDMRealization_dm Y n β) f hf
  exact congrArg₂ (· - ·) (proj R.EA R.rankA R.rank_A k m x) (proj R.EB R.rankB R.rank_B k m x)

end HodgeAtoms.Stack
