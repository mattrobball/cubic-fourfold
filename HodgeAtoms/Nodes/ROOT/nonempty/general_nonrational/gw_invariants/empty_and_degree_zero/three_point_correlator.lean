module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_evaluation_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.point_eval_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.integral_closed_substack_whole_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Group.Pointwise.Set.Small
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.Submodule.Order
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Algebra.Ring.Subring.Order
public import Mathlib.Algebra.Ring.Subsemiring.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
import Mathlib.CategoryTheory.Category.Cat.Terminal
import Mathlib.CategoryTheory.Enriched.Limits.HasConicalTerminal
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Dynamics.OmegaLimit
public import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.GradedAlgebra.Noetherian
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.Topology.Algebra.Order.Module
import Mathlib.Topology.Filter
public import Mathlib.Topology.Order.Separable
public import Mathlib.Topology.Order.WithTop
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.RingTheory.MvPolynomial.Finrank

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry AlgebraicTopology.Singular
open HodgeAtoms.Stack HodgeAtoms.Stack.IntegralSubstack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped DirectSum Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms

local notation "SeparatedDM(" X ")" =>
  (IsDeligneMumford (StackOver.X X) ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X)

local notation "Cell(" X "," Z ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor X) (G := StackInGroupoids.toSchPseudofunctor Z)) f g

/-- The degree-zero three-point correlator is the integral over `Y` of the triple cup product. -/
@[blueprint "degree_zero_three_point_correlator"]
theorem degreeZero_threePoint_correlator (Y : SmoothProjectiveComplexVariety) :
    let TY := TopCat.of (ComplexPoint Y.over)
    ∀ (d : ℕ) [SmoothOfRelativeDimension d Y.structureMap] γ,
      let fundamentalZ := Classical.choose (ExistsUnique.exists
        (analytic_manifold_orientation_fundamental_class d Y.over).2.2.2)
      let fundamentalQ :=
        (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 TY (2 * d) fundamentalZ
      let cup := externalCupProduct ℂ 3 (fun _ => 𝟙 TY) γ
      let topDegree := DirectSum.component ℂ ℕ
        (fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (2 * d)
      primaryCorrelator Y 3 0 γ =
        mixedKroneckerPairing ℂ TY (2 * d) (topDegree cup) fundamentalQ := by
  classical
  dsimp only
  intro d hdInst γ
  -- Step 1: Identify the internal smooth dimension with `d` via Krull dimension uniqueness.
  have hDim : (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose = d := by
    have : SmoothOfRelativeDimension (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose Y.structureMap :=
      (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose_spec
    have h1 : Order.krullDim (Y.scheme) = ((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : WithBot ℕ∞) :=
      SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := Y.structureMap)
        (d := (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose)
    have h2 : Order.krullDim (Y.scheme) = (d : WithBot ℕ∞) :=
      SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := Y.structureMap) (d := d)
    have heq : ((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : WithBot ℕ∞) = (d : WithBot ℕ∞) :=
      h1.symm.trans h2
    exact_mod_cast heq
  have : SmoothOfRelativeDimension (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose Y.structureMap :=
    (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose_spec
  have hC1 : (tangentFirstChernClass Y.over ((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose)).2.2
      (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) = 0 := by
    simp
  have hEq : ((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ) = (d : ℤ) := by
    exact_mod_cast hDim
  have hD : ((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ) +
      (tangentFirstChernClass Y.over ((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose)).2.2
        (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) +
      (3 : ℤ) - 3 = (d : ℤ) := by
    rw [hEq, hC1]
    simp
  unfold primaryCorrelator
  dsimp only
  split
  · rename_i hneg
    simp at hneg
  · rename_i hd2 heqD
    have hHd2 : hd2 = d := by
      have h1 : (hd2 : ℤ) = (d : ℤ) := by
        simpa using (heqD.symm.trans hD)
      exact_mod_cast h1
    subst hHd2
    -- Step 2: Evaluation pushforward of virtual class equals small-diagonal pushforward of `[Y]`.
    obtain ⟨hδ, hδ_spec⟩ := degreeZero_threePoint_evaluationCycle Y
    have hPush := hδ_spec hd2
    simp only [hPush]
    -- Step 3: Set up `Y`, `Y^3`, and the rational fundamental class `[Y]_ℚ`.
    let TY := TopCat.of (ComplexPoint Y.over)
    let TY3 := TopCat.of (ComplexPoint (schemePower Y.over 3))
    let diagonal : Y.over ⟶ schemePower Y.over 3 := schemePowerLift Y.over 3 (fun _ => 𝟙 Y.over)
    let diag : TY ⟶ TY3 := complexAnalytification.map diagonal
    let proj : Fin 3 → (TY3 ⟶ TY) := fun i =>
      complexAnalytification.map (Over.homMk (WidePullback.π (fun _ : Fin 3 => Y.over.hom) i)
        (WidePullback.π_arrow (fun _ : Fin 3 => Y.over.hom) i))
    let fundamentalZ := Classical.choose (ExistsUnique.exists
      (analytic_manifold_orientation_fundamental_class hd2 Y.over).2.2.2)
    let fundamentalQ :=
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 TY (2 * hd2) fundamentalZ
    let YStack : StackOver (Spec (CommRingCat.of ℂ)) :=
      ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let : Y.over.left.Over (Spec (.of ℂ)) := ⟨Y.over.hom⟩
    have : LocallyOfFiniteType (Y.over.left ↘ Spec (.of ℂ)) :=
      (inferInstance : LocallyOfFiniteType Y.over.hom)
    have : IsLocallyNoetherian Y.over.left :=
      LocallyOfFiniteType.isLocallyNoetherian Y.over.hom
    let hYnProps := schemePower_projective_integral Y 3
    have : AlgebraicGeometry.IsIntegral (schemePower Y.over 3).left := hYnProps.1
    have : IsLocallyNoetherian (schemePower Y.over 3).left := hYnProps.2.1
    have : IsProjective (schemePower Y.over 3).hom := hYnProps.2.2.1
    have : LocallyOfFiniteType (schemePower Y.over 3).hom := hYnProps.2.2.2.1
    have : IsSeparated (schemePower Y.over 3).hom := hYnProps.2.2.2.2.1
    have : QuasiCompact (schemePower Y.over 3).hom := hYnProps.2.2.2.2.2
    let : (schemePower Y.over 3).left.Over (Spec (.of ℂ)) := ⟨(schemePower Y.over 3).hom⟩
    have : LocallyOfFiniteType ((schemePower Y.over 3).left ↘ Spec (.of ℂ)) := hYnProps.2.2.2.1
    -- Step 4: The rational cycle class of `[Y]` (read from `YStack`) is `fundamentalQ`.
    have hFund :
        projectiveCycleClass Y.over (hd2 : ℤ)
            (LinearMap.lTensor ℚ
              (exists_addEquiv_chowGroup_schemeStack ℂ Y.over.left (hd2 : ℤ)).choose.toAddMonoidHom.toIntLinearMap
              (closedSubstackFundamentalChowClass YStack (schemeStackOver_dm_ft Y.over)
                (top_isClosedSubstack YStack.X).choose (hd2 : ℤ))) =
          fundamentalQ := by
      have h := pointEvalFundamentalClass_eq_rationalFundamentalClass Y hd2
      rw [rationalFundamentalClass_eq_analytic_orientation] at h
      exact h
    -- Step 5: Cycle class of diagonal pushforward is homology pushforward of `fundamentalQ`.
    have hCycle :
        projectiveCycleClass (schemePower Y.over 3) (hd2 : ℤ)
            ((LinearMap.lTensor ℚ
                (exists_addEquiv_chowGroup_schemeStack ℂ (schemePower Y.over 3).left (hd2 : ℤ)).choose.toAddMonoidHom.toIntLinearMap)
              (chowProperPushforward ℂ (hd2 : ℤ) (schemeStackOver_dm_ft Y.over)
                (schemeStackOver_dm_ft (schemePower Y.over 3))
                (StackOver.Hom.mk' (schemeStackMap diagonal.left) (fun _ _ => by
                  change _ ≫ diagonal.left ≫ (schemePower Y.over 3).hom = _ ≫ Y.over.hom
                  rw [Over.w diagonal])) hδ
                (closedSubstackFundamentalChowClass YStack (schemeStackOver_dm_ft Y.over)
                  (top_isClosedSubstack YStack.X).choose (hd2 : ℤ)))) =
          homologyMap ℚ (2 * hd2) diag fundamentalQ := by
      have : IsProper (diagonal.left ≫ (schemePower Y.over 3).hom) := by
        rw [Over.w diagonal]
        change IsProper Y.structureMap
        infer_instance
      have : IsProper diagonal.left := IsProper.of_comp diagonal.left (schemePower Y.over 3).hom
      rw [schemeStack_chowProperPushforward ℂ Y.over (schemePower Y.over 3) diagonal (hd2 : ℤ)
        (schemeStackOver_dm_ft Y.over) (schemeStackOver_dm_ft (schemePower Y.over 3)) _ rfl hδ]
      have hPushCycle := projectiveCycleClass_proper_pushforward Y.over (schemePower Y.over 3) diagonal hd2
        (LinearMap.lTensor ℚ
          (exists_addEquiv_chowGroup_schemeStack ℂ Y.over.left (hd2 : ℤ)).choose.toAddMonoidHom.toIntLinearMap
          (closedSubstackFundamentalChowClass YStack (schemeStackOver_dm_ft Y.over)
            (top_isClosedSubstack YStack.X).choose (hd2 : ℤ)))
      exact hPushCycle.trans (congrArg _ hFund)
    have hPair := congrArg (fun z => mixedKroneckerPairing ℂ TY3 (2 * hd2)
      ((DirectSum.component ℂ ℕ (fun r => ↥(TY3.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (2 * hd2))
        (externalCupProduct ℂ 3 proj γ)) z) hCycle
    refine hPair.trans ?_
    -- Step 6: Diagonal pullback of external cup product equals triple cup product on `Y`.
    have hCup : (ordinaryCohomologyPullback ℂ diag.hom (externalCupProduct ℂ 3 proj γ)) =
        externalCupProduct ℂ 3 (fun _ => 𝟙 TY) γ := by
      have hcompScheme : ∀ i : Fin 3, diagonal.left ≫
          WidePullback.π (fun _ : Fin 3 => Y.over.hom) i = 𝟙 Y.scheme := by
        intro i
        change WidePullback.lift Y.over.hom (fun _ => 𝟙 Y.scheme) _ ≫
          WidePullback.π (fun _ : Fin 3 => Y.over.hom) i = 𝟙 Y.scheme
        rw [WidePullback.lift_π]
      have hcomp : (fun i : Fin 3 => diag ≫ proj i) = fun _ => 𝟙 TY := by
        funext i
        let phi : Y.over ⟶ Y.over := 𝟙 Y.over
        let psi : schemePower Y.over 3 ⟶ Y.over :=
          Over.homMk (WidePullback.π (fun _ : Fin 3 => Y.over.hom) i)
            (WidePullback.π_arrow (fun _ : Fin 3 => Y.over.hom) i)
        have hOver : diagonal ≫ psi = phi := by
          apply Over.OverMorphism.ext
          exact hcompScheme i
        have hMap : complexAnalytification.map (diagonal ≫ psi) =
            complexAnalytification.map phi := congrArg complexAnalytification.map hOver
        simp only [complexAnalytification.map_comp] at hMap
        exact hMap
      calc
        ordinaryCohomologyPullback ℂ diag.hom (externalCupProduct ℂ 3 proj γ)
            = externalCupProduct ℂ 3 (fun i => diag ≫ proj i) γ :=
          (externalCupProduct_precomp ℂ diag 3 proj γ).symm
        _ = externalCupProduct ℂ 3 (fun _ => 𝟙 TY) γ := by
          rw [hcomp]
    -- Step 7: Naturality of the mixed Kronecker pairing completes the proof.
    rw [← mixedKroneckerPairing_naturality]
    refine congrArg (fun x => mixedKroneckerPairing ℂ TY (2 * hd2) x fundamentalQ) ?_
    rw [← hCup]
    rw [← DirectSum.apply_eq_component, ← DirectSum.apply_eq_component]
    symm
    change ((ordinaryCohomologyPullback ℂ diag.hom).toLinearMap
      (externalCupProduct ℂ 3 proj γ)) (2 * hd2) = _
    rw [ordinaryCohomologyPullback_toLinearMap]
    rfl

end HodgeAtoms
