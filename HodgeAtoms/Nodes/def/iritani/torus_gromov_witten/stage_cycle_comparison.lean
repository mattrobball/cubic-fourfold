module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_chart_comparison
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.def.chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Other.AlgebraicTopology.Singular.CoefficientBaseChange
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.coefficient_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.pushforward_eq_of_obj_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicTopology.Singular HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Let `c : P₁ ⟶ P₂` be a morphism of integral, locally Noetherian, projective schemes locally
of finite type over `ℂ` intertwining two proper evaluation morphisms `ev₁ : M → P₁` and
`ev₂ : M → P₂` on objects. Then pushforward along `c` sends the rational homology class of
`ev₁_* a` to that of `ev₂_* a`. -/
theorem homologyMap_evaluationCycle_of_map (P₁ P₂ : Over S)
    [AlgebraicGeometry.IsIntegral P₁.left] [IsLocallyNoetherian P₁.left] [IsProjective P₁.hom]
    [hft₁ : LocallyOfFiniteType (P₁.left ↘ S)]
    [AlgebraicGeometry.IsIntegral P₂.left] [IsLocallyNoetherian P₂.left] [IsProjective P₂.hom]
    [hft₂ : LocallyOfFiniteType (P₂.left ↘ S)]
    (c : P₁ ⟶ P₂) (M : StackOver S)
    (hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M) :
    let PS₁ : StackOver S := StackOver.mk (schemeStack P₁.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map P₁.hom))
    let PS₂ : StackOver S := StackOver.mk (schemeStack P₂.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map P₂.hom))
    ∀ (hP₁ : IsDeligneMumford PS₁.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack PS₁ ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack PS₁)
      (hP₂ : IsDeligneMumford PS₂.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack PS₂ ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack PS₂)
      (ev₁ : StackOver.Hom M PS₁) (proper₁ : IsProperMorphismDMStacks hM hP₁ ev₁)
      (ev₂ : StackOver.Hom M PS₂) (proper₂ : IsProperMorphismDMStacks hM hP₂ ev₂)
      (_ : ∀ (U : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op U⟩),
        ((schemeStackMap c.left).app ⟨op U⟩).toFunctor.obj
          ((ev₁.left.app ⟨op U⟩).toFunctor.obj x) = (ev₂.left.app ⟨op U⟩).toFunctor.obj x)
      (t : ℕ) (a : rationalChowGroup M.X (t : ℤ)),
      let e₁ := (exists_addEquiv_chowGroup_schemeStack ℂ P₁.left (t : ℤ)).choose
      let e₂ := (exists_addEquiv_chowGroup_schemeStack ℂ P₂.left (t : ℤ)).choose
      let z₁ : Homology ℚ (TopCat.of (ComplexPoint P₁)) (2 * t) := projectiveCycleClass P₁ (t : ℤ)
        ((e₁.toIntLinearEquiv.toLinearMap.baseChange ℚ)
          (chowProperPushforward ℂ (t : ℤ) hM hP₁ ev₁ proper₁ a))
      let z₂ : Homology ℚ (TopCat.of (ComplexPoint P₂)) (2 * t) := projectiveCycleClass P₂ (t : ℤ)
        ((e₂.toIntLinearEquiv.toLinearMap.baseChange ℚ)
          (chowProperPushforward ℂ (t : ℤ) hM hP₂ ev₂ proper₂ a))
      homologyMap ℚ (2 * t) (complexAnalytification.map c) z₁ = z₂ := by
  intro PS₁ PS₂ hP₁ hP₂ ev₁ proper₁ ev₂ proper₂ hev t a e₁ e₂ z₁ z₂
  have _ : LocallyOfFiniteType P₁.hom := hft₁
  have _ : LocallyOfFiniteType P₂.hom := hft₂
  have _ : IsProper P₁.hom := inferInstance
  have _ : IsProper P₂.hom := inferInstance
  have _ : IsProper c.left := by
    have _ : IsProper (c.left ≫ P₂.hom) := by rw [Over.w c]; infer_instance
    exact IsProper.of_comp c.left P₂.hom
  let cS : StackOver.Hom PS₁ PS₂ := StackOver.Hom.mk' (schemeStackMap c.left) (fun U y => by
    change _ ≫ c.left ≫ P₂.hom = _ ≫ P₁.hom
    rw [Over.w c])
  have cproper : IsProperMorphismDMStacks hP₁ hP₂ cS :=
    properDMStack_hom_isProper hP₁ hP₂ (schemeStackOver_isProper P₁) cS
  let pushed₁ := chowProperPushforward ℂ (t : ℤ) hM hP₁ ev₁ proper₁ a
  let pushed₂ := chowProperPushforward ℂ (t : ℤ) hM hP₂ ev₂ proper₂ a
  have hpush : chowProperPushforward ℂ (t : ℤ) hP₁ hP₂ cS cproper pushed₁ = pushed₂ := by
    have h1 := congrArg (fun m => m a) (chowProperPushforward_comp ℂ (t : ℤ) hM hP₁ hP₂ ev₁ cS
      proper₁ cproper).2
    have h2 := congrArg (fun m => m a) (chowProperPushforward_eq_of_obj_eq (t : ℤ) hM hP₂
      (show M.toOver ⟶ PS₂.toOver from ev₁ ≫ cS) ev₂
      (dmStackProperComposition hM hP₁ hP₂ ev₁ cS proper₁ cproper) proper₂ hev)
    exact h1.symm.trans h2
  have hagree := schemeStack_chowProperPushforward ℂ P₁ P₂ c (t : ℤ) hP₁ hP₂ cS rfl cproper pushed₁
  have hagree' := hagree.symm.trans
    (congrArg (LinearMap.lTensor ℚ e₂.toAddMonoidHom.toIntLinearMap) hpush)
  refine (projectiveCycleClass_proper_pushforward P₁ P₂ c t _).symm.trans ?_
  exact congrArg (projectiveCycleClass P₂ (t : ℤ)) hagree'

/-- Two labelings of `Fin d` by `ULift (Fin 1) × ULift (Fin (s + 1))` determining coordinate charts
from the same function `coord : ULift (Fin d) → α → ℂ` induce a permutation `σ` of `Fin (s + 1)`
intertwining the two coordinate charts. -/
theorem exists_perm_of_coordinate_labels {d s : ℕ} {α : Type*}
    (coord : α → ULift.{0} (Fin d) → ℂ)
    (labels₁ labels₂ : ULift.{0} (Fin d) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
    (f₁ f₂ : α → Fin (s + 1) → ℂ)
    (h₁ : ∀ u j, f₁ u j = coord u (labels₁.symm (⟨0⟩, ⟨j⟩)))
    (h₂ : ∀ u j, f₂ u j = coord u (labels₂.symm (⟨0⟩, ⟨j⟩))) :
    ∃ σ : Equiv.Perm (Fin (s + 1)), ∀ u j, f₂ u j = f₁ u (σ j) := by
  let e : Fin (s + 1) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)) :=
    { toFun := fun j => (⟨0⟩, ⟨j⟩)
      invFun := fun p => p.2.down
      left_inv := fun _ => rfl
      right_inv := fun p => by
        rcases p with ⟨⟨i⟩, ⟨j⟩⟩
        fin_cases i
        rfl }
  refine ⟨e.trans (labels₂.symm.trans (labels₁.trans e.symm)), fun u j => ?_⟩
  rw [h₂ u j, h₁ u]
  congr 1
  change labels₂.symm (e j) = labels₁.symm (e (e.symm (labels₁ (labels₂.symm (e j)))))
  rw [e.apply_symm_apply, labels₁.symm_apply_apply]

/-- End-to-end equality of the virtual Borel pushforward of an evaluation cycle across two
presentations of an associated Borel stage intertwined by `φ : Y₁ ⟶ Y₂` over `B`. -/
theorem stage_eval_virtualBorelPushforward_eq {s n t : ℕ} {U X B : Over S}
    [MulAction ℂˣ (ComplexPoint X)] [ContinuousSMul ℂˣ (ComplexPoint X)]
    {Y₁ Y₂ : Over B.left} {π : U ⟶ B}
    {cover₁ : U ⊗ X ⟶ (Over.map B.hom).obj Y₁}
    {cover₂ : U ⊗ X ⟶ (Over.map B.hom).obj Y₂}
    {coordinates₁ coordinates₂ : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))}
    {eB₁ eB₂ : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s}
    {eY₁ : ComplexPoint ((Over.map B.hom).obj Y₁) ≃ₜ borelApproximation (ComplexPoint X) s}
    {eY₂ : ComplexPoint ((Over.map B.hom).obj Y₂) ≃ₜ borelApproximation (ComplexPoint X) s}
    (h₁ : BorelAssociatedBundleChart s U X B Y₁ π cover₁ coordinates₁ eB₁ eY₁)
    (h₂ : BorelAssociatedBundleChart s U X B Y₂ π cover₂ coordinates₂ eB₂ eY₂)
    (φ : Y₁ ⟶ Y₂) (hφ : cover₁ ≫ (Over.map B.hom).map φ = cover₂)
    (σ : Equiv.Perm (Fin (s + 1)))
    (hσ : ∀ (u : ComplexPoint U) (j : Fin (s + 1)),
      (coordinates₂ u).val j = (coordinates₁ u).val (σ j))
    [T2Space (borelApproximation PUnit.{1} s)] [CompactSpace (borelApproximation PUnit.{1} s)]
    (chart₁ chart₂ : ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit.{1} s))
    (o₁ : @TauCeti.HomologicalOrientation (borelApproximation PUnit.{1} s) (Fin (2 * s) → ℝ)
      _ _ _ _ _ chart₁ (2 * s))
    (o₂ : @TauCeti.HomologicalOrientation (borelApproximation PUnit.{1} s) (Fin (2 * s) → ℝ)
      _ _ _ _ _ chart₂ (2 * s))
    (ho₁ : @BorelStageComplexOrientation s _ _ chart₁ o₁)
    (ho₂ : @BorelStageComplexOrientation s _ _ chart₂ o₂) :
    let P₁ := (Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₁)
    let P₂ := (Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₂)
    let φP : P₁ ⟶ P₂ := (Over.map B.hom).map (Limits.Pi.map fun _ : Fin n => φ)
    let PS₁ : StackOver S := StackOver.mk (schemeStack P₁.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map P₁.hom))
    let PS₂ : StackOver S := StackOver.mk (schemeStack P₂.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map P₂.hom))
    ∀ [AlgebraicGeometry.IsIntegral P₁.left] [IsLocallyNoetherian P₁.left] [IsProjective P₁.hom]
      [LocallyOfFiniteType (P₁.left ↘ S)]
      [AlgebraicGeometry.IsIntegral P₂.left] [IsLocallyNoetherian P₂.left] [IsProjective P₂.hom]
      [LocallyOfFiniteType (P₂.left ↘ S)]
      (M : StackOver S)
      (hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack M)
      (hP₁ : IsDeligneMumford PS₁.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack PS₁ ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack PS₁)
      (hP₂ : IsDeligneMumford PS₂.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack PS₂ ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack PS₂)
      (ev₁ : StackOver.Hom M PS₁) (proper₁ : IsProperMorphismDMStacks hM hP₁ ev₁)
      (ev₂ : StackOver.Hom M PS₂) (proper₂ : IsProperMorphismDMStacks hM hP₂ ev₂)
      (_ : ∀ (W : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op W⟩),
        ((schemeStackMap φP.left).app ⟨op W⟩).toFunctor.obj
          ((ev₁.left.app ⟨op W⟩).toFunctor.obj x) = (ev₂.left.app ⟨op W⟩).toFunctor.obj x)
      (a : rationalChowGroup M.X (t : ℤ))
      (gamma : Fin n → OrdinaryCohomologyRing (borelApproximation (ComplexPoint X) s) ℂ),
      let e₁ := (exists_addEquiv_chowGroup_schemeStack ℂ P₁.left (t : ℤ)).choose
      let e₂ := (exists_addEquiv_chowGroup_schemeStack ℂ P₂.left (t : ℤ)).choose
      let z₁ : Homology ℚ (TopCat.of (ComplexPoint P₁)) (2 * t) := projectiveCycleClass P₁ (t : ℤ)
        ((e₁.toIntLinearEquiv.toLinearMap.baseChange ℚ)
          (chowProperPushforward ℂ (t : ℤ) hM hP₁ ev₁ proper₁ a))
      let z₂ : Homology ℚ (TopCat.of (ComplexPoint P₂)) (2 * t) := projectiveCycleClass P₂ (t : ℤ)
        ((e₂.toIntLinearEquiv.toLinearMap.baseChange ℚ)
          (chowProperPushforward ℂ (t : ℤ) hM hP₂ ev₂ proper₂ a))
      @virtualBorelPushforward ℂ _ (TopCat.of (ComplexPoint P₂)) (borelApproximation PUnit.{1} s)
          _ _ (2 * s) (2 * t) chart₂ _ o₂
          (geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).1
          (qToCHomology (TopCat.of (ComplexPoint P₂)) (2 * t) z₂)
          ((List.ofFn fun i => ordinaryCohomologyPullback ℂ
            ((geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).2 i).hom (gamma i)).prod) =
        @virtualBorelPushforward ℂ _ (TopCat.of (ComplexPoint P₁)) (borelApproximation PUnit.{1} s)
          _ _ (2 * s) (2 * t) chart₁ _ o₁
          (geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).1
          (qToCHomology (TopCat.of (ComplexPoint P₁)) (2 * t) z₁)
          ((List.ofFn fun i => ordinaryCohomologyPullback ℂ
            ((geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).2 i).hom (gamma i)).prod) := by
  intro P₁ P₂ φP PS₁ PS₂ _ _ _ _ _ _ _ _ M hM hP₁ hP₂ ev₁ proper₁ ev₂ proper₂ hev a gamma e₁ e₂ z₁ z₂
  have hz : homologyMap ℚ (2 * t) (complexAnalytification.map φP) z₁ = z₂ :=
    homologyMap_evaluationCycle_of_map P₁ P₂ φP M hM hP₁ hP₂ ev₁ proper₁ ev₂ proper₂ hev t a
  let φPTop : TopCat.of (ComplexPoint P₁) ⟶ TopCat.of (ComplexPoint P₂) :=
    complexAnalytification.map φP
  have hzC : qToCHomology (TopCat.of (ComplexPoint P₂)) (2 * t) z₂ =
      homologyMap ℂ (2 * t) φPTop (qToCHomology (TopCat.of (ComplexPoint P₁)) (2 * t) z₁) := by
    rw [← hz]
    exact qToCHomology_homologyMap φPTop (2 * t) z₁
  rw [hzC]
  exact virtualBorelPushforward_associatedBundle_eq h₁ h₂ φ hφ σ hσ chart₁ chart₂ o₁ o₂ ho₁ ho₂
    (qToCHomology (TopCat.of (ComplexPoint P₁)) (2 * t) z₁) gamma

end HodgeAtoms
