module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.Data.FinEnum.Option
import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Data.Sigma.Interval
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.Topology.List
import Mathlib.Topology.Order.WithTop

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular

open HodgeAtoms.Nodes.def.stack_layer.slice_extension

open scoped TensorProduct DirectSum

universe u

namespace HodgeAtoms

/-- The projective cycle class sends proper Chow pushforward to homology pushforward. -/
theorem projectiveCycleClass_proper_pushforward
    (X Z : Over (Spec (.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Z.left]
    [IsLocallyNoetherian X.left] [IsLocallyNoetherian Z.left]
    [IsProjective X.hom] [IsProjective Z.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (.of ℂ))]
    [LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ))]
    (p : X ⟶ Z) [IsProper p.left] (k : ℕ)
    (a : TensorProduct ℤ ℚ (Chow.ChowGroup X.left (k : ℤ))) :
    projectiveCycleClass Z (k : ℤ)
        (TensorProduct.map LinearMap.id (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap a) =
      AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (complexAnalytification.map p)
        (projectiveCycleClass X (k : ℤ) a) := by
  rw [projectiveCycleClass_ofNat, projectiveCycleClass_ofNat]
  let pushH : AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint X)) (2 * k) →ₗ[ℚ]
      AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint Z)) (2 * k) :=
    AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (complexAnalytification.map p)
  change _ = pushH _
  induction a using TensorProduct.inductionOn with
  | tmul q a =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      have hTensor : q ⊗ₜ[ℤ] a = q • ((1 : ℚ) ⊗ₜ[ℤ] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hTensor, (Classical.choose rationalEquivalenceAndProperPushforward X k).map_smul,
        pushH.map_smul]
      exact (Classical.choose_spec rationalEquivalenceAndProperPushforward X Z k p q a).1
  | add a b ha hb =>
      simp only [map_add, ha, hb]

/-- For the mixed pairing, pullback of cohomology is adjoint to rational homology pushforward. -/
theorem mixedKroneckerPairing_naturality
    (K : Type) [CommRing K] [Algebra ℚ K] {X Z : TopCat.{0}} (f : X ⟶ Z) (n : ℕ)
    (a : Z.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (z : Homology ℚ X n) :
    mixedKroneckerPairing K X n (TopCat.singularCohomologyMap f n a) z =
      mixedKroneckerPairing K Z n a (homologyMap ℚ n f z) := by
  let F := ModuleCat.restrictScalars (algebraMap ℚ K)
  let coeff : ModuleCat.of ℚ ℚ ⟶ F.obj (ModuleCat.of K K) :=
    ModuleCat.semilinearMapAddEquiv (algebraMap ℚ K) _ _
      { toFun := algebraMap ℚ K
        map_add' := (algebraMap ℚ K).map_add
        map_smul' := (algebraMap ℚ K).map_mul }
  let chainMap (T : TopCat.{0}) : SingularChainComplex ℚ T ⟶
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (SingularChainComplex K T) :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app (TopCat.toSSet.obj T) ≫
      (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of K K)).inv.app (TopCat.toSSet.obj T)
  let extend (T : TopCat.{0}) : Homology ℚ T n ⟶ F.obj (Homology K T n) :=
    HomologicalComplex.homologyMap (chainMap T) n ≫
      (((SingularChainComplex K T).sc n).mapHomologyIso F).hom
  let push (R : Type) [CommRing R] := ((singularHomologyFunctor (ModuleCat R) n).obj
    (ModuleCat.of R R)).map f
  have hExtend : push ℚ ≫ extend Z = extend X ≫ F.map (push K) := by
    let g := TopCat.toSSet.map f
    let gQ := SSet.chainComplexMap g (ModuleCat.of ℚ ℚ)
    let gK := SSet.chainComplexMap g (ModuleCat.of K K)
    let comparison := ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff) ≫
      (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of K K)).inv
    have hChain : gQ ≫ chainMap Z =
        chainMap X ≫ (F.mapHomologicalComplex (ComplexShape.down ℕ)).map gK :=
      comparison.naturality g
    have hChainHomology :
        HomologicalComplex.homologyMap gQ n ≫ HomologicalComplex.homologyMap (chainMap Z) n =
          HomologicalComplex.homologyMap (chainMap X) n ≫
            HomologicalComplex.homologyMap
              ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map gK) n := by
      exact (HomologicalComplex.homologyMap_comp gQ (chainMap Z) n).symm.trans
        ((congrArg (HomologicalComplex.homologyMap · n) hChain).trans
          (HomologicalComplex.homologyMap_comp (chainMap X) _ n))
    have hComparison := ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor _ (ComplexShape.down ℕ) n).map gK) F
    change HomologicalComplex.homologyMap gQ n ≫ extend Z =
      extend X ≫ F.map (HomologicalComplex.homologyMap gK n)
    dsimp only [extend]
    exact (Category.assoc _ _ _).symm.trans
      (((reassoc_of% hChainHomology) _).trans
        ((congrArg (HomologicalComplex.homologyMap (chainMap X) n ≫ ·) hComparison).trans
          (Category.assoc _ _ _).symm))
  change (X.singularKronecker K n (TopCat.singularCohomologyMap f n a)).hom ((extend X).hom z) =
    (Z.singularKronecker K n a).hom ((extend Z).hom ((push ℚ).hom z))
  rw [TopCat.singularKronecker_naturality]
  have h := congrArg (fun g : Homology ℚ X n ⟶ F.obj (Homology K Z n) => g.hom z) hExtend
  exact congrArg (Z.singularKronecker K n a).hom h.symm

/-- The ordered external cup product commutes with pulling back all the projections. -/
theorem externalCupProduct_precomp (K : Type) [CommRing K] {X Z W : TopCat.{0}}
    (p : W ⟶ Z) (n : ℕ) (f : Fin n → (Z ⟶ X))
    (a : Fin n → OrdinaryCohomologyRing X K) :
    externalCupProduct K n (fun i => p ≫ f i) a =
      ordinaryCohomologyPullback K p.hom (externalCupProduct K n f a) := by
  have pull_comp (g : Z ⟶ X) :
      (ordinaryCohomologyPullback K (p ≫ g).hom).toLinearMap =
        (ordinaryCohomologyPullback K p.hom).toLinearMap.comp
          (ordinaryCohomologyPullback K g.hom).toLinearMap := by
    rw [ordinaryCohomologyPullback_toLinearMap, ordinaryCohomologyPullback_toLinearMap,
      ordinaryCohomologyPullback_toLinearMap]
    let H (T : TopCat.{0}) (r : ℕ) : Type :=
      T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r
    let pull {A B : TopCat.{0}} (h : A ⟶ B) (r : ℕ) : H B r →ₗ[K] H A r :=
      (TopCat.singularCohomologyMap h r).hom
    have degreewise : pull (p ≫ g) = fun r => (pull p r).comp (pull g r) := by
      funext r
      exact congrArg ModuleCat.Hom.hom (TopCat.singularCohomologyMap_comp p g r)
    exact (congrArg (fun m => DirectSum.lmap m) degreewise).trans
      (DirectSum.lmap_comp (pull g) (pull p))
  simp only [externalCupProduct, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply]
  rw [map_list_prod, List.map_ofFn]
  congr 1
  congr 1
  funext i
  exact congrArg (fun m => m (a i)) (pull_comp (f i))


end HodgeAtoms

namespace HodgeAtoms.Stack

/-- Joint evaluation on a test family is the product of its individual evaluations. -/
theorem evaluationProductMorphism_onFamily
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ (R : Scheme.{0}) (s : R ⟶ Spec (.of ℂ))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk s)⟩),
      pt (yoneda.obj (schemePower Y.over n).left)
        (((evaluationProductMorphism Y n β).left.app ⟨op R⟩).toFunctor.obj
          ((inclFibre R s).obj η)) =
        (schemePowerLift Y.over n (fun i => degreeEvaluationOver Y n β (Over.mk s) i η)).left := by
  intro R s η
  exact Category.id_comp
    (schemePowerLift Y.over n (fun i => degreeEvaluationOver Y n β (Over.mk s) i η)).left




end HodgeAtoms.Stack
