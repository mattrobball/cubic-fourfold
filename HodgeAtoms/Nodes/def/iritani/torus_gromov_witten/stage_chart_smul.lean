module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_cycle_comparison
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import StacksFrontier.AlgebraicGeometry.GlobalSectionsOverField.Basic
import StacksFrontier.AlgebraicGeometry.CurveEulerBridge.Basic
import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections.api
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.change_of_space
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.coefficient_extension

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicTopology.Singular HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonoidalCategory

attribute [local instance high] SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul

namespace HodgeAtoms

universe u

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Fibrewise scalar multiplication `[v, x] ↦ [v, c • x]` on the finite Borel approximation
`borelApproximation Z s`. Well-defined because `ℂˣ` is commutative. -/
def borelApproximationSmul (Z : Type u) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s : ℕ) (c : ℂˣ) :
    borelApproximation Z s ⟶ borelApproximation Z s :=
  TopCat.ofHom
    ⟨Quotient.map' (Prod.map id (fun x : Z => c • x)) fun p q ⟨g, hg⟩ =>
        ⟨g, by
          cases hg
          apply Prod.ext
          · rfl
          · change g • (c • q.2) = c • (g • q.2)
            exact (smul_comm c g q.2).symm⟩,
      (continuous_id.prodMap (continuous_const_smul c)).quotient_map' _⟩

/-- Action of `borelApproximationSmul` on a representative `[v, x]`. -/
theorem borelApproximationSmul_mk (Z : Type u) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s : ℕ) (c : ℂˣ)
    (v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (x : Z) :
    borelApproximationSmul Z s c (TauCeti.BalancedProduct.mk ℂˣ v x) =
      TauCeti.BalancedProduct.mk ℂˣ v (c • x) := by
  rfl

/-- Fibrewise scalar multiplication by any `c : ℂˣ` on `borelApproximation Z s` is homotopic to
the identity map, using the exponential path `t ↦ exp (t * log c)` in `ℂˣ`. -/
theorem borelApproximationSmul_homotopic_id (Z : Type u) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s : ℕ) (c : ℂˣ) :
    ContinuousMap.Homotopic (borelApproximationSmul Z s c).hom
      (ContinuousMap.id (borelApproximation Z s)) := by
  let w : ℂ := Complex.log (c : ℂ)
  let γ : unitInterval → ℂˣ := fun t =>
    Units.mk0 (Complex.exp (((t : ℝ) : ℂ) * w)) (Complex.exp_ne_zero _)
  have hγ_cont : Continuous γ := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · change Continuous fun t : unitInterval => Complex.exp (((t : ℝ) : ℂ) * w)
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const)
    · change Continuous fun t : unitInterval => (Complex.exp (((t : ℝ) : ℂ) * w))⁻¹
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const)).inv₀
        (fun _ => Complex.exp_ne_zero _)
  let G : unitInterval → borelApproximation Z s → borelApproximation Z s := fun t =>
    Quotient.map' (Prod.map id (fun x : Z => γ t • x)) fun p q ⟨g, hg⟩ =>
      ⟨g, by
        cases hg
        apply Prod.ext
        · rfl
        · change g • (γ t • q.2) = γ t • (g • q.2)
          exact (smul_comm (γ t) g q.2).symm⟩
  have hGcont : Continuous (fun p : unitInterval × borelApproximation Z s => G p.1 p.2) := by
    let q : unitInterval × (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Z) →
        unitInterval × borelApproximation Z s :=
      Prod.map id fun p => TauCeti.BalancedProduct.mk ℂˣ p.1 p.2
    have hq : IsOpenQuotientMap q :=
      IsOpenQuotientMap.prodMap IsOpenQuotientMap.id
        (isOpenQuotientMap_balancedProductMk (G := ℂˣ)
          (E := Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (A := Z))
    refine hq.isQuotientMap.continuous_iff.mpr ?_
    show Continuous fun p : unitInterval × (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Z) =>
      TauCeti.BalancedProduct.mk ℂˣ p.2.1 (γ p.1 • p.2.2)
    exact continuous_quotient_mk'.comp
      ((continuous_fst.comp continuous_snd).prodMk
        ((hγ_cont.comp continuous_fst).smul (continuous_snd.comp continuous_snd)))
  have hhom : ContinuousMap.Homotopic (ContinuousMap.id (borelApproximation Z s))
      (borelApproximationSmul Z s c).hom :=
    ⟨{ toFun := fun p => G p.1 p.2
       continuous_toFun := hGcont
       map_zero_left := fun z => by
         induction z using TauCeti.BalancedProduct.ind with
         | h v x =>
           have h0 : γ 0 = 1 := by
             apply Units.ext
             change Complex.exp (((0 : ℝ) : ℂ) * w) = 1
             simp
           change TauCeti.BalancedProduct.mk ℂˣ v (γ 0 • x) = _
           rw [h0, one_smul]
           rfl
       map_one_left := fun z => by
         induction z using TauCeti.BalancedProduct.ind with
         | h v x =>
           have h1 : γ 1 = c := by
             apply Units.ext
             change Complex.exp (((1 : ℝ) : ℂ) * Complex.log (c : ℂ)) = (c : ℂ)
             simp [Complex.exp_log c.ne_zero]
           change TauCeti.BalancedProduct.mk ℂˣ v (γ 1 • x) =
             borelApproximationSmul Z s c (TauCeti.BalancedProduct.mk ℂˣ v x)
           rw [h1, borelApproximationSmul_mk] }⟩
  exact hhom.symm

/-- Fibrewise scalar multiplication on `borelApproximation Z s` induces the identity on the
ordinary singular cohomology ring. -/
theorem borelApproximationSmul_ordinaryCohomologyPullback (Z : Type) [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (s : ℕ) (c : ℂˣ)
    (K : Type) [CommRing K] (α : OrdinaryCohomologyRing (borelApproximation Z s) K) :
    ordinaryCohomologyPullback K (borelApproximationSmul Z s c).hom α = α := by
  refine DirectSum.induction_on α (map_zero _) (fun q x => ?_) (fun a b ha hb => by
    rw [map_add, ha, hb])
  change ordinaryCohomologyPullback K (borelApproximationSmul Z s c).hom
      (DirectSum.lof K ℕ (fun r => ↥((borelApproximation Z s).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) r)) q x) =
    DirectSum.lof K ℕ (fun r => ↥((borelApproximation Z s).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) r)) q x
  rw [HodgeAtoms.Stack.ordinaryCohomologyPullback_lof]
  have h := (borelApproximationSmul_homotopic_id Z s c).some
  have heq : TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
      (borelApproximationSmul Z s c) q = 𝟙 _ :=
    (TopCat.Homotopy.congr_singularCohomologyMap
      (f := borelApproximationSmul Z s c) (g := 𝟙 (borelApproximation Z s)) h
      (ModuleCat.of K K) K (ModuleCat.of K K) q).trans
      (TopCat.singularCohomologyMap_id (borelApproximation Z s) q)
  rw [heq]
  rfl

/-- Generalization of `virtualBorelPushforward_associatedBundle_eq` allowing a constant `ℂˣ`
fibrewise scalar twist `c` in addition to the coordinate permutation `σ`. -/
theorem virtualBorelPushforward_associatedBundle_eq_of_smul {s n v : ℕ} {U X B : Over S}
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
    (ψ : Y₁ ⟶ Y₂) (σ : Equiv.Perm (Fin (s + 1))) (c : ℂˣ)
    (hσ : ∀ (u : ComplexPoint U) (j : Fin (s + 1)),
      (coordinates₂ u).val j = (coordinates₁ u).val (σ j))
    (hψ : ∀ y : ComplexPoint ((Over.map B.hom).obj Y₁),
      eY₂ (Point.map ((Over.map B.hom).map ψ) y) =
        borelApproximationPerm (ComplexPoint X) s σ
          (borelApproximationSmul (ComplexPoint X) s c (eY₁ y)))
    [T2Space (borelApproximation PUnit.{1} s)] [CompactSpace (borelApproximation PUnit.{1} s)]
    (chart₁ chart₂ : ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit.{1} s))
    (o₁ : @TauCeti.HomologicalOrientation (borelApproximation PUnit.{1} s) (Fin (2 * s) → ℝ)
      _ _ _ _ _ chart₁ (2 * s))
    (o₂ : @TauCeti.HomologicalOrientation (borelApproximation PUnit.{1} s) (Fin (2 * s) → ℝ)
      _ _ _ _ _ chart₂ (2 * s))
    (ho₁ : @BorelStageComplexOrientation s _ _ chart₁ o₁)
    (ho₂ : @BorelStageComplexOrientation s _ _ chart₂ o₂)
    (z : Homology ℂ
      (TopCat.of (ComplexPoint ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₁)))) v)
    (gamma : Fin n → OrdinaryCohomologyRing (borelApproximation (ComplexPoint X) s) ℂ) :
    let ψP : TopCat.of (ComplexPoint ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₁))) ⟶
        TopCat.of (ComplexPoint ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₂))) :=
      complexAnalytification.map
        ((Over.map B.hom).map (Limits.Pi.map fun _ : Fin n => ψ))
    @virtualBorelPushforward ℂ _
        (TopCat.of (ComplexPoint ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₂))))
        (borelApproximation PUnit.{1} s) _ _ (2 * s) v chart₂ _ o₂
        (geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).1
        (homologyMap ℂ v ψP z)
        ((List.ofFn fun i => ordinaryCohomologyPullback ℂ
          ((geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).2 i).hom (gamma i)).prod) =
      @virtualBorelPushforward ℂ _
        (TopCat.of (ComplexPoint ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₁))))
        (borelApproximation PUnit.{1} s) _ _ (2 * s) v chart₁ _ o₁
        (geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).1
        z
        ((List.ofFn fun i => ordinaryCohomologyPullback ℂ
          ((geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).2 i).hom (gamma i)).prod) := by
  intro ψP
  let _ : ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit.{1} s) := chart₂
  rw [virtualBorelPushforward_homologyMap (2 * s) v o₂
    ψP (geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).1 z]
  have hIns : ordinaryCohomologyPullback ℂ ψP.hom
      ((List.ofFn fun i => ordinaryCohomologyPullback ℂ
        ((geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).2 i).hom (gamma i)).prod) =
      (List.ofFn fun i => ordinaryCohomologyPullback ℂ
        ((geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).2 i).hom (gamma i)).prod := by
    rw [map_list_prod, List.map_ofFn]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    change ordinaryCohomologyPullback ℂ ψP.hom
        (ordinaryCohomologyPullback ℂ
          ((geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).2 i).hom (gamma i)) = _
    have hSnd : ψP ≫ (geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).2 i =
        (geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).2 i ≫
          borelApproximationSmul (ComplexPoint X) s c ≫
          borelApproximationPerm (ComplexPoint X) s σ := by
      ext x
      let x' : ComplexPoint ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₁)) := x
      change (geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).2 i
          (Point.map ((Over.map B.hom).map (Limits.Pi.map fun _ : Fin n => ψ)) x') =
        borelApproximationPerm (ComplexPoint X) s σ
          (borelApproximationSmul (ComplexPoint X) s c
            ((geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).2 i x'))
      rw [geometricBorelEvaluationProjections_snd_apply,
        geometricBorelEvaluationProjections_snd_apply]
      have hπ : (Over.map B.hom).map (Limits.Pi.map fun _ : Fin n => ψ) ≫
          (Over.map B.hom).map (Pi.π (fun _ : Fin n => Y₂) i) =
          (Over.map B.hom).map (Pi.π (fun _ : Fin n => Y₁) i) ≫ (Over.map B.hom).map ψ := by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, Limits.Pi.map_π]
      rw [← Point.map_comp_apply, hπ, Point.map_comp_apply]
      exact hψ _
    rw [← ordinaryCohomologyPullback_comp_stage, hSnd,
      ordinaryCohomologyPullback_comp_stage, ordinaryCohomologyPullback_comp_stage,
      borelApproximationPerm_ordinaryCohomologyPullback,
      borelApproximationSmul_ordinaryCohomologyPullback]
  have hFst : ψP ≫ (geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).1 =
      (geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).1 ≫
        borelApproximationPerm PUnit.{1} s σ :=
    geometricBorelEvaluationProjections_fst_comp_perm h₁ h₂ ψ σ hσ
  rw [hIns, hFst, virtualBorelPushforward_comp_borelApproximationPerm ℂ s v o₂]
  exact (virtualBorelPushforward_borelStageComplexOrientation_eq ℂ s v chart₁ chart₂ o₁ o₂
    ho₁ ho₂ _ z _).symm

/-- Generalization of `stage_eval_virtualBorelPushforward_eq` allowing a constant `ℂˣ` fibrewise
scalar twist `c` in the comparison `ψ : Y₁ ⟶ Y₂` over `B`. -/
theorem stage_eval_virtualBorelPushforward_eq_of_smul {s n t : ℕ} {U X B : Over S}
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
    (ψ : Y₁ ⟶ Y₂) (σ : Equiv.Perm (Fin (s + 1))) (c : ℂˣ)
    (hσ : ∀ (u : ComplexPoint U) (j : Fin (s + 1)),
      (coordinates₂ u).val j = (coordinates₁ u).val (σ j))
    (hψ : ∀ y : ComplexPoint ((Over.map B.hom).obj Y₁),
      eY₂ (Point.map ((Over.map B.hom).map ψ) y) =
        borelApproximationPerm (ComplexPoint X) s σ
          (borelApproximationSmul (ComplexPoint X) s c (eY₁ y)))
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
    let ψP : P₁ ⟶ P₂ := (Over.map B.hom).map (Limits.Pi.map fun _ : Fin n => ψ)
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
        ((schemeStackMap ψP.left).app ⟨op W⟩).toFunctor.obj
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
  intro P₁ P₂ ψP PS₁ PS₂ _ _ _ _ _ _ _ _ M hM hP₁ hP₂ ev₁ proper₁ ev₂ proper₂ hev a gamma e₁ e₂ z₁ z₂
  have hz : homologyMap ℚ (2 * t) (complexAnalytification.map ψP) z₁ = z₂ :=
    homologyMap_evaluationCycle_of_map P₁ P₂ ψP M hM hP₁ hP₂ ev₁ proper₁ ev₂ proper₂ hev t a
  let ψPTop : TopCat.of (ComplexPoint P₁) ⟶ TopCat.of (ComplexPoint P₂) :=
    complexAnalytification.map ψP
  have hzC : qToCHomology (TopCat.of (ComplexPoint P₂)) (2 * t) z₂ =
      homologyMap ℂ (2 * t) ψPTop (qToCHomology (TopCat.of (ComplexPoint P₁)) (2 * t) z₁) := by
    rw [← hz]
    exact qToCHomology_homologyMap ψPTop (2 * t) z₁
  rw [hzC]
  exact virtualBorelPushforward_associatedBundle_eq_of_smul h₁ h₂ ψ σ c hσ hψ chart₁ chart₂ o₁ o₂
    ho₁ ho₂ (qToCHomology (TopCat.of (ComplexPoint P₁)) (2 * t) z₁) gamma

/-- Any morphism from an integral proper complex scheme `Y` to an affine scheme `Spec R` is
constant, i.e., factors uniquely through the structure morphism `f : Y ⟶ Spec ℂ`. -/
theorem hom_spec_factors_through_spec_complex {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (f : Y ⟶ S) [IsProper f] {R : CommRingCat.{0}} (g : Y ⟶ Spec R) :
    ∃! c : S ⟶ Spec R, f ≫ c = g := by
  have _ : Stacks.Root.SheafOfModules.IsCoherent (_root_.SheafOfModules.unit Y.ringCatSheaf) :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit ℂ f
  let M := Stacks.AlgebraicGeometry.globalSectionsOverField ℂ f
    (_root_.SheafOfModules.unit Y.ringCatSheaf)
  have _ : FiniteDimensional ℂ M :=
    Stacks.AlgebraicGeometry.finiteDimensional_globalSectionsOverField ℂ f
      (_root_.SheafOfModules.unit Y.ringCatSheaf)
  let φ : CommRingCat.of ℂ ⟶ Γ(Y, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ ⊤ (by simp)
  let _ : Algebra ℂ Γ(Y, ⊤) := φ.hom.toAlgebra
  let eM : M ≃ₗ[ℂ] Γ(Y, ⊤) :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have _ : Module.Finite ℂ Γ(Y, ⊤) := Module.Finite.equiv eM
  have _ : Algebra.IsIntegral ℂ Γ(Y, ⊤) := Algebra.IsIntegral.of_finite ℂ Γ(Y, ⊤)
  have hbijφ : Function.Bijective φ.hom :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := Γ(Y, ⊤))
  have hφ_eq : φ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appTop := by
    dsimp [φ]
    congr 1
    exact (congrArg (f.app ⊤ ≫ ·) (Y.presheaf.map_id (op ⊤))).trans (Category.comp_id _)
  have _ : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr hbijφ
  let eφ : CommRingCat.of ℂ ≅ Γ(Y, ⊤) := asIso φ
  have _ : IsIso f.appTop := by
    have hf : f.appTop = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ≫ φ := by
      rw [hφ_eq, Iso.hom_inv_id_assoc]
    rw [hf]
    infer_instance
  let ψ : R ⟶ CommRingCat.of ℂ := (Scheme.ΓSpecIso R).inv ≫ g.appTop ≫ eφ.inv
  let c : S ⟶ Spec R := Spec.map ψ
  have eq_of_appTop : ∀ {Z : Scheme.{0}} (u v : Z ⟶ Spec R), u.appTop = v.appTop → u = v := by
    intro Z u v huv
    apply (AlgebraicGeometry.ΓSpec.adjunction.homEquiv Z (op R)).symm.injective
    apply Quiver.Hom.unop_inj
    have hu : ((AlgebraicGeometry.ΓSpec.adjunction.homEquiv Z (op R)).symm u).unop =
        (Scheme.ΓSpecIso R).inv ≫ u.appTop := by
      have h1 := AlgebraicGeometry.ΓSpecIso_inv_ΓSpec_adjunction_homEquiv
        ((AlgebraicGeometry.ΓSpec.adjunction.homEquiv Z (op R)).symm u).unop
      change (Scheme.ΓSpecIso R).inv ≫
          ((AlgebraicGeometry.ΓSpec.adjunction.homEquiv Z (op R))
            ((AlgebraicGeometry.ΓSpec.adjunction.homEquiv Z (op R)).symm u)).appTop = _ at h1
      rw [Equiv.apply_symm_apply] at h1
      exact h1.symm
    have hv : ((AlgebraicGeometry.ΓSpec.adjunction.homEquiv Z (op R)).symm v).unop =
        (Scheme.ΓSpecIso R).inv ≫ v.appTop := by
      have h1 := AlgebraicGeometry.ΓSpecIso_inv_ΓSpec_adjunction_homEquiv
        ((AlgebraicGeometry.ΓSpec.adjunction.homEquiv Z (op R)).symm v).unop
      change (Scheme.ΓSpecIso R).inv ≫
          ((AlgebraicGeometry.ΓSpec.adjunction.homEquiv Z (op R))
            ((AlgebraicGeometry.ΓSpec.adjunction.homEquiv Z (op R)).symm v)).appTop = _ at h1
      rw [Equiv.apply_symm_apply] at h1
      exact h1.symm
    rw [hu, hv, huv]
  have hc : f ≫ c = g := by
    apply eq_of_appTop
    rw [Scheme.Hom.comp_appTop]
    change (Spec.map ψ).appTop ≫ f.appTop = g.appTop
    have hspec : (Spec.map ψ).appTop =
        (Scheme.ΓSpecIso R).hom ≫ ψ ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv := by
      rw [← Category.assoc, ← Scheme.ΓSpecIso_naturality ψ, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [hspec, Category.assoc, Category.assoc, ← hφ_eq]
    dsimp [ψ]
    rw [Category.assoc, Category.assoc, show eφ.inv ≫ φ = 𝟙 (Γ(Y, ⊤)) from eφ.inv_hom_id,
      Category.comp_id, Iso.hom_inv_id_assoc]
  refine ⟨c, hc, fun c' hc' => ?_⟩
  apply eq_of_appTop
  have h1 : c'.appTop ≫ f.appTop = c.appTop ≫ f.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hc', hc]
  exact (cancel_mono f.appTop).mp h1

end HodgeAtoms
