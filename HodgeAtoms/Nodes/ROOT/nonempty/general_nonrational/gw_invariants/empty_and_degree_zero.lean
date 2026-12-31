module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.primary_correlator_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.no_points_of_no_complex_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_unstable_no_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_constant_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_evaluation_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.point_unit_correlator
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Group.Pointwise.Set.Small
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Archimedean.Submonoid
public import Mathlib.Algebra.Ring.Subring.Order
public import Mathlib.Algebra.Ring.Subsemiring.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.RingTheory.GradedAlgebra.Noetherian
import Mathlib.Topology.List
public import Mathlib.Topology.Order.Separable
public import Mathlib.Topology.Order.WithTop

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "SeparatedDM(" X ")" =>
  (IsDeligneMumford (StackOver.X X) ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X)

local notation "Cell(" X "," Z ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor X) (G := StackInGroupoids.toSchPseudofunctor Z)) f g

/-- Empty genus-zero stable-map moduli have zero virtual class, evaluation cycle and primary
correlator. In degree zero with three markings the constant-map families identify the moduli
with the target. The virtual class is the ordinary class, the evaluation cycle is its small
diagonal pushforward, and the primary correlator integrates the cup product. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero"]
theorem empty_and_degree_zero
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S := Spec (CommRingCat.of ℂ)
    let M := stableMapDMRealization Y n β
    let Yn := schemePower Y.over n
    let YnStack : StackOver S := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
    let hMdata := stableMapDMRealization_properties.{0} Y n β
    let hM : SeparatedDM(M) := ⟨hMdata.2.2.2.1, hMdata.2.2.2.2.1, hMdata.2.2.1⟩
    let hYnProps := schemePower_projective_integral Y n
    letI : LocallyOfFiniteType Yn.hom := hYnProps.2.2.2.1
    letI : IsSeparated Yn.hom := hYnProps.2.2.2.2.1
    letI : QuasiCompact Yn.hom := hYnProps.2.2.2.2.2
    let hYn : SeparatedDM(YnStack) := schemeStackOver_dm_ft Yn
    let ev : StackOver.Hom M YnStack := evaluationProductMorphism Y n β
    let hev := properDMStack_hom_isProper hM hYn hMdata.2.2.2.2.2 ev
    let evaluationCycle := fun k : ℤ =>
      chowProperPushforward ℂ k hM hYn ev hev (virtualFundamentalClass Y n β k)
    let YStack : StackOver S := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let M₃ := stableMapDMRealization Y 3 0
    let Yn₃ := schemePower Y.over 3
    let Yn₃Stack : StackOver S := ⟨schemeStack Yn₃.left, schemeStackMap Yn₃.hom⟩
    let ev₃ : StackOver.Hom M₃ Yn₃Stack := evaluationProductMorphism Y 3 0
    let diagonal := schemePowerLift Y.over 3 (fun _ => 𝟙 Y.over)
    let diagonalStack : StackOver.Hom YStack Yn₃Stack :=
      StackOver.Hom.mk' (schemeStackMap diagonal.left) (fun _ _ => by
        change _ ≫ diagonal.left ≫ Yn₃.hom = _ ≫ Y.over.hom
        rw [Over.w diagonal])
    let line := ProjectiveSpace.toBase (Fin 2) S
    -- In the coordinate X₁ / X₀ these vectors give 0, 1 and ∞.
    let coordinates : Fin 3 → Fin 2 → ℂ := ![![1, 0], ![1, 1], ![0, 1]]
    let marks : Fin 3 → (S ⟶ ProjectiveSpace (Fin 2) S) := fun i =>
      ComplexProjectiveSpace.vectorToProjectiveSpace (n := 1) (coordinates i) (by
        intro h
        fin_cases i <;> first
        | simpa [coordinates] using congrFun h (0 : Fin 2)
        | simpa [coordinates] using congrFun h (1 : Fin 2))
    letI := degreeStableMapProperty_isClosed Y 3 0
    let threePointFamilies := (degreeStableMapProperty Y 3 0).fullsubcategory
    let TY := TopCat.of (ComplexPoint Y.over)
    ((IsEmpty
        ((degreeStableMapProperty Y n β).prop ⟨op (Over.mk (𝟙 S))⟩).FullSubcategory ∨
      (β = 0 ∧ n < 3)) →
      IsEmpty (StackPoints M.X) ∧
        (∀ k : ℤ, virtualFundamentalClass Y n β k = 0 ∧ evaluationCycle k = 0) ∧
        primaryCorrelator Y n β = 0) ∧
    (∃ constant : StackOver.Hom YStack M₃,
      constant.left.IsFiberwiseEquiv ∧
      Nonempty (Cell(YStack.X, Yn₃Stack.X;
        constant.left.vcomp ev₃.left, diagonalStack.left)) ∧
      ∀ (T : Over S) (y : T ⟶ Y.over),
        let yPoint : YStack.X.toSchPseudofunctor.obj ⟨op T.left⟩ := ⟨⟨y.left⟩⟩
        let image := ((constant.left.app ⟨op T.left⟩).toFunctor.obj yPoint)
        ∃ ξ : threePointFamilies.obj ⟨op (Over.mk T.hom)⟩,
          (inclFibre (F := threePointFamilies) T.left T.hom).obj ξ = image ∧
          let family := ξ.obj.of.obj
          ∃ e : family.curve.total ≅ pullback line T.hom,
            e.hom ≫ pullback.snd line T.hom = family.curve.toBase ∧
            (∀ i, family.curve.marking i ≫ e.hom ≫ pullback.fst line T.hom = T.hom ≫ marks i) ∧
            family.map ≫ pullback.fst Y.structureMap T.hom =
              e.hom ≫ pullback.snd line T.hom ≫ y.left) ∧
    (let hM₃data := stableMapDMRealization_properties.{0} Y 3 0
     let hM₃ : SeparatedDM(M₃) := ⟨hM₃data.2.2.2.1, hM₃data.2.2.2.2.1, hM₃data.2.2.1⟩
     let hYn₃Props := schemePower_projective_integral Y 3
     letI : LocallyOfFiniteType Yn₃.hom := hYn₃Props.2.2.2.1
     letI : IsSeparated Yn₃.hom := hYn₃Props.2.2.2.2.1
     letI : QuasiCompact Yn₃.hom := hYn₃Props.2.2.2.2.2
     let hYn₃ : SeparatedDM(Yn₃Stack) := schemeStackOver_dm_ft Yn₃
     let hY : SeparatedDM(YStack) := schemeStackOver_dm_ft Y.over
     let hev₃ := properDMStack_hom_isProper hM₃ hYn₃ hM₃data.2.2.2.2.2 ev₃
     let wholeM₃ := (top_isClosedSubstack M₃.X).choose
     let wholeY := (top_isClosedSubstack YStack.X).choose
     (∀ k, virtualFundamentalClass Y 3 0 k =
       closedSubstackFundamentalChowClass M₃ hM₃ wholeM₃ k) ∧
     ∃ hδ : IsProperMorphismDMStacks hY hYn₃ diagonalStack,
       ∀ (d : ℕ) [SmoothOfRelativeDimension d Y.structureMap],
         chowProperPushforward ℂ d hM₃ hYn₃ ev₃ hev₃ (virtualFundamentalClass Y 3 0 d) =
           chowProperPushforward ℂ d hY hYn₃ diagonalStack hδ
             (closedSubstackFundamentalChowClass YStack hY wholeY d)) ∧
    (∀ (d : ℕ) [SmoothOfRelativeDimension d Y.structureMap] γ,
      let fundamentalZ := Classical.choose (ExistsUnique.exists
        (analytic_manifold_orientation_fundamental_class d Y.over).2.2.2)
      let fundamentalQ :=
        (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 TY (2 * d) fundamentalZ
      let cup := externalCupProduct ℂ 3 (fun _ => 𝟙 TY) γ
      let topDegree := DirectSum.component ℂ ℕ
        (fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (2 * d)
      primaryCorrelator Y 3 0 γ =
        mixedKroneckerPairing ℂ TY (2 * d) (topDegree cup) fundamentalQ) ∧
    (IsIso Y.structureMap →
      letI := singularCohomologyGSemiring TY ℂ
      primaryCorrelator Y 3 0 (fun _ => 1) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hNoFamily : IsEmpty ((degreeStableMapProperty Y n β).prop
        ⟨op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))⟩).FullSubcategory := by
      rcases h with h | ⟨hβ, hn⟩
      · exact h
      · rw [hβ]
        exact degreeZero_unstable_no_complex_family Y n hn
    have hPoints : IsEmpty (StackPoints (stableMapDMRealization Y n β).X) :=
      stableMap_points_empty_of_no_complex_family Y n β hNoFamily
    have hVirtual : ∀ k : ℤ, virtualFundamentalClass Y n β k = 0 := fun k => by
      have := rationalChowGroup_subsingleton_of_isEmpty (stableMapDMRealization Y n β).X k
      exact Subsingleton.elim _ _
    refine ⟨hPoints, fun k => ⟨hVirtual k, ?_⟩,
      primaryCorrelator_eq_zero_of_virtualFundamentalClass_zero Y n β hVirtual⟩
    beta_reduce at hVirtual ⊢
    rw [hVirtual k, map_zero]
  · exact degreeZero_threePoint_constantFamily Y
  · exact ⟨degreeZero_threePoint_virtualClass Y, degreeZero_threePoint_evaluationCycle Y⟩
  · exact degreeZero_threePoint_correlator Y
  · exact degreeZero_point_unitCorrelator Y

end HodgeAtoms
