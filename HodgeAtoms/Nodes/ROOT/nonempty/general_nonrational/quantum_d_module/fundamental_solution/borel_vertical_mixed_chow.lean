module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
public import HodgeAtoms.Nodes.def.chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.api
import HodgeAtoms.Nodes.def.chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.standard_pair_charts
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_properties
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_mixed_realization.api

public section
open Opposite
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open HodgeAtoms.Stack AlgebraicTopology.Singular


open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators Classical

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers


open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
attribute [local irreducible] actionQuotientUnderlyingTestMarking stackActionQuotientSlicePresentation stackActionQuotientForget stableMapEquivariantChowStack
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

theorem verticalPieceComparison
    (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    (s : ℕ) (_hs : 2 ≤ s) (a₀ : EdidinGrahamStablePair (K := ℂ) 1 1 0)
    (hspec : a₀ = mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s + 1) (by omega)) :
    let p₀ := a₀.pair
    letI := p₀.action
    letI := p₀.torsorObject.act
    ∀ (Yb : Over p₀.quotient.left)
      (eB : ComplexPoint p₀.quotient ≃ₜ borelApproximation PUnit.{1} s)
      (eY : ComplexPoint ((Over.map p₀.quotient.hom).obj Yb) ≃ₜ
        borelApproximation (ComplexPoint W.over) s)
      (coordinates : ComplexPoint p₀.torsorObject.E ≃ₜ
        Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (labels : ULift.{0} (Fin p₀.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (cover : p₀.torsorObject.E ⊗ W.over ⟶ (Over.map p₀.quotient.hom).obj Yb),
      (∀ (u : ComplexPoint p₀.torsorObject.E) (j : Fin (s + 1)),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ p₀.openTorsor.eps).left.appTop
            (AffineSpace.coord (Spec (CommRingCat.of ℂ)) (labels.symm (⟨0⟩, ⟨j⟩))))) →
      BorelAssociatedBundleChart s p₀.torsorObject.E W.over p₀.quotient Yb
        p₀.torsorObject.π cover coordinates eB eY →
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := p₀.torsorObject.E))
        (ModObj.smul (M := (T).X) (X := W.over))
        p₀.torsorObject.π Yb cover →
      ∀ [IsIntegral Yb.left]
        [IsProjective (Yb.hom ≫ p₀.quotient.hom)]
        [SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left + s)
          (Yb.hom ≫ p₀.quotient.hom)],
      let V : SmoothProjectiveComplexVariety :=
        { scheme := Yb.left
          structureMap := (Yb.hom ≫ p₀.quotient.hom)
          smooth := SmoothOfRelativeDimension.smooth (TopologicalSpace.dim W.over.left + s) _ }
      ∀ (n : ℕ) (_m : Fin n)
        (β : IntegralSingularHomology 2 (ComplexPoint V.over))
        (b : IntegralSingularHomology 2 (ComplexPoint W.over))
        {C : Type} (A : FiniteBorelDescendantStage C n s (2*s)
          (borelApproximation (ComplexPoint W.over) s) (borelApproximation PUnit s))
        (x : C), IsGeometricStableMapBorelStage W n b s (A.reindex (fun _ : PUnit.{1} => x)) →
        let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
        let F := stableMapEquivariantChowStack W T hT n b (𝟙 T)
        let q₀ := stackActionQuotientForget T F.stack F.action
        let N := a₀.mixed q₀
        let bm := (StackOver.twoFibreProductSnd q₀ a₀.classifying).left
        let M := stableMapDMRealization V n β
        let D := degreeStableMapProperty V n β
        letI hd : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n β
        let Q := stableMapObjectProperty V.structureMap n
        A.v x + s = gwVirtualDimension V n β →
        ∀ (hM : IsSeparatedDMFiniteType M),
        A.M x = N ∧ IsSeparatedDMFiniteType N ∧
        ∃ Φ : N.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Yb.hom n),
          Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Yb.hom n)) ≅ bm) ∧
          IsNaturalMixedStableMap W T hT (𝟙 T) n b a₀ Yb cover Φ ∧
          let α := (verticalStableMapComparison Yb.hom p₀.quotient.hom n _m).choose
          ∀ (L : ClosedSubstack M.X) (g : StackOver.Hom N (L.toStackOver M)),
            g.left.IsFiberwiseEquiv →
            Nonempty (((show N.X.toSchPseudofunctor ⟶ sliceExtension D.fullsubcategory from
              g.left.vcomp (L.inclusionOver M).left) ≫ sliceExtensionMap D.ι) ≅
              (Φ ≫ α) ≫ sliceExtensionMap Q.ι) →
          ∀ (hp : IsSeparatedDMFiniteType (L.toStackOver M))
            (hi : IsProperMorphismDMStacks hp hM (L.inclusionOver M))
            (ho : representableOpenImmersion M.X.toSchPseudofunctor
              (L.toStackOver M).X.toSchPseudofunctor (L.inclusionOver M).left),
            ∀ k : Fin n → ℕ,
            ∃ (u : StackOver.Hom (A.M x) M)
              (hu : IsProperMorphismDMStacks (A.hM x) hM u) (c : A.P ⟶ schemePower V.over n),
              (∀ (U : Scheme.{0}) (z : (A.M x).X.toSchPseudofunctor.obj ⟨op U⟩),
                ((schemeStackMap c.left).app ⟨op U⟩).toFunctor.obj
                  (((A.ev x).left.app ⟨op U⟩).toFunctor.obj z) =
                ((evaluationProductMorphism V n β).left.app ⟨op U⟩).toFunctor.obj
                  ((u.left.app ⟨op U⟩).toFunctor.obj z)) ∧
              (∀ j, ContinuousMap.Homotopic
                ((complexAnalytification.map c ≫ schemePowerProjTop V.over n j) ≫
                  TopCat.ofHom eY.toContinuousMap).hom (A.pr j).hom) ∧
              ∀ (t : ℕ) (_ : descendantCycleDim V n k β = (t : ℤ))
                (hx' : (stageCappedCycle A x k).1 = (t : ℤ)),
                chowProperPushforward ℂ (t : ℤ) (A.hM x) hM u hu (hx' ▸ (stageCappedCycle A x k).2) =
                chowProperPushforward ℂ (t : ℤ) hp hM (L.inclusionOver M) hi
                  (openChowRestriction hp hM (L.inclusionOver M) ho (t : ℤ)
                    (descendantPsiCapClass V n β k (t : ℤ))) := by
  refine fun Yb eB eY coords labels cover hc chart ha _ _ _ n m β b C A x hx hv hM => ?_
  have step := verticalPieceCap W s _hs a₀ hspec Yb cover ha n m β b A x hx hv hM
  have h := step.2.2.choose_spec
  refine ⟨step.1,step.2.1,step.2.2.choose,h.1,h.2.1,?_⟩
  refine fun L g hg hcell hp hi ho k => ?_
  have cap := h.2.2 L g hg hcell hp hi ho k
  have ev := verticalPieceEvaluation W s _hs a₀ hspec Yb eB eY coords labels cover hc chart ha
    n m β b A x hx step.1 hM step.2.2.choose h.1 h.2.1 L g hg hcell
    cap.choose cap.choose_spec.choose cap.choose_spec.choose_spec.1
  have eval := ev.choose_spec.choose_spec.choose_spec
  refine ⟨ev.choose,ev.choose_spec.choose,ev.choose_spec.choose_spec.choose,eval.1,eval.2.1,?_⟩
  intro t ht hh
  rw [eval.2.2]
  exact cap.choose_spec.choose_spec.2 t ht hh

theorem verticalPartitionSum
    (W V : SmoothProjectiveComplexVariety) [MulAction ℂˣ (ComplexPoint W.over)]
    (n s : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (eY : ComplexPoint V.over ≃ₜ borelApproximation (ComplexPoint W.over) s)
    {C I : Type} [Fintype I] (A : FiniteBorelDescendantStage C n s (2*s)
      (borelApproximation (ComplexPoint W.over) s) (borelApproximation PUnit s))
    (x : I → C) (k : Fin n → ℕ) :
    let M := stableMapDMRealization V n β
    ∀ (hM : IsSeparatedDMFiniteType M) (P : ConePresentationPartition M I),
    let hp := fun i : I => isSeparatedDMFiniteType_closedSubstack M hM (P.piece i)
    let hi := fun i : I => closedSubstack_inclusionOver_isProper hM (P.piece i) (hp i)
    (∀ i : I,
            ∃ (q : StackOver.Hom (A.M (x i)) M)
              (hq : IsProperMorphismDMStacks (A.hM (x i)) hM q)
              (c : (A.P ⟶ schemePower V.over n)),
              (∀ (U : Scheme.{0}) (w : (A.M (x i)).X.toSchPseudofunctor.obj ⟨op U⟩),
                ((schemeStackMap c.left).app ⟨op U⟩).toFunctor.obj
                  (((A.ev (x i)).left.app ⟨op U⟩).toFunctor.obj w) =
                ((evaluationProductMorphism V n β).left.app ⟨op U⟩).toFunctor.obj
                  ((q.left.app ⟨op U⟩).toFunctor.obj w)) ∧
              (∀ j, ContinuousMap.Homotopic
                ((complexAnalytification.map c ≫ schemePowerProjTop V.over n j) ≫
                  TopCat.ofHom eY.toContinuousMap).hom (A.pr j).hom) ∧
      ∀ (t : ℕ) (_ : descendantCycleDim V n k β = (t : ℤ))
        (hx' : (stageCappedCycle A (x i) k).1 = (t : ℤ)),
        chowProperPushforward ℂ (t : ℤ) (A.hM (x i)) hM q hq (hx' ▸ (stageCappedCycle A (x i) k).2) =
        chowProperPushforward ℂ (t : ℤ) (hp i) hM _ (hi i)
          (openChowRestriction (hp i) hM _ (P.isOpen i) (t : ℤ)
            (descendantPsiCapClass V n β k (t : ℤ)))) →
            ∃ (q : ∀ i, StackOver.Hom (A.M (x i)) M)
              (hq : ∀ i, IsProperMorphismDMStacks (A.hM (x i)) hM (q i))
              (c : I → (A.P ⟶ schemePower V.over n)),
              (∀ i (U : Scheme.{0}) (w : (A.M (x i)).X.toSchPseudofunctor.obj ⟨op U⟩),
                ((schemeStackMap (c i).left).app ⟨op U⟩).toFunctor.obj
                  (((A.ev (x i)).left.app ⟨op U⟩).toFunctor.obj w) =
                ((evaluationProductMorphism V n β).left.app ⟨op U⟩).toFunctor.obj
                  (((q i).left.app ⟨op U⟩).toFunctor.obj w)) ∧
              (∀ i j, ContinuousMap.Homotopic
                ((complexAnalytification.map (c i) ≫ schemePowerProjTop V.over n j) ≫
                  TopCat.ofHom eY.toContinuousMap).hom (A.pr j).hom) ∧
              (∀ (t : ℕ) (_ : descendantCycleDim V n k β = (t : ℤ))
                (hx : ∀ i, (stageCappedCycle A (x i) k).1 = (t : ℤ)),
              descendantPsiCapClass V n β k (t : ℤ) =
                ∑ i, chowProperPushforward ℂ (t : ℤ) (A.hM (x i)) hM (q i) (hq i)
                  (hx i ▸ (stageCappedCycle A (x i) k).2)) := by
  intro M hM P hp hi single
  choose u hu c hc heq huq using single
  refine ⟨u,hu,c,hc,heq,?_⟩
  intro t ht hh
  refine (rationalChow_eq_sum_partition hM P hp hi (t : ℤ) _).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact (huq i t ht (hh i)).symm

theorem verticalRealizedPartition (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)] (hT : IsSplitTorusOver T)
    {s : ℕ} {r l : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 r l)
    {Y : Over a.pair.quotient.left}
    {cover : a.pair.torsorObject.E ⊗ W.over ⟶ (Over.map a.pair.quotient.hom).obj Y}
    {actU : (T).X ⊗ a.pair.torsorObject.E ⟶ a.pair.torsorObject.E}
    {actX : (T).X ⊗ W.over ⟶ W.over}
    (ha : IsAlgebraicAssociatedBundle actU actX a.pair.torsorObject.π Y cover)
    {coordinates : ComplexPoint a.pair.torsorObject.E ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ))}
    {eB : ComplexPoint a.pair.quotient ≃ₜ borelApproximation PUnit.{1} s}
    {eY : ComplexPoint ((Over.map a.pair.quotient.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint W.over) s}
    (h : BorelAssociatedBundleChart s a.pair.torsorObject.E W.over a.pair.quotient Y
      a.pair.torsorObject.π cover coordinates eB eY)
    [IsIntegral Y.left] [IsProjective (Y.hom ≫ a.pair.quotient.hom)]
    [Smooth (Y.hom ≫ a.pair.quotient.hom)] (v : ComplexPoint a.pair.torsorObject.E)
    [IsIntegral a.pair.quotient.left] [IsProjective a.pair.quotient.hom] [Smooth a.pair.quotient.hom]
    (n : ℕ) (i : Fin n) :
    let B := a.pair.quotient
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Y.left, structureMap := Y.hom ≫ B.hom, smooth := inferInstance }
    letI : IsProper V.over.hom := inferInstanceAs (IsProper V.structureMap)
    let t : W.over ⟶ a.pair.torsorObject.E := Over.homMk (W.over.hom ≫ v.left)
      (by rw [Category.assoc,v.w]; exact Category.comp_id _)
    let f : W.over ⟶ V.over := lift t (𝟙 W.over) ≫ cover
    ∀ [IsClosedImmersion f.left]
      (inc : effectiveNumericalCurveClasses W.structureMap →+
        effectiveNumericalCurveClasses V.structureMap), Function.Injective inc →
      (∀ d : effectiveNumericalCurveClasses W.structureMap,
        properNumericalCurvePushforward f.left f.w d.val = (inc d).val) →
      ∀ (d : effectiveNumericalCurveClasses W.structureMap)
        (c : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)),
        c ∈ representedStableMapHomologyClasses V.over (inc d) →
        let p : V.over ⟶ B := Over.homMk Y.hom rfl
        IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map p) c = 0 →
        let D := degreeStableMapProperty V n c
        letI : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n c
        let Q := stableMapObjectProperty V.structureMap n
        let R := sliceExtension (stableMapSlicePseudofunctor Y.hom n)
        let I := {b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over) //
          b ∈ representedStableMapHomologyClasses W.over d ∧
          c = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) b}
        let M := fun b : I => stableMapEquivariantChowStack W T hT n b.val (𝟙 T)
        let q := fun b : I => stackActionQuotientForget T (M b).stack (M b).action
        let N := fun b : I => a.mixed (q b)
        ∀ (Φ : ∀ b : I, (N b).X.toSchPseudofunctor ⟶ R),
          (∀ b, IsSeparatedDMFiniteType (N b)) →
          (∀ b, IsNaturalMixedStableMap W T hT (𝟙 T) n b.val a Y cover (Φ b)) →
          (∀ b, Nonempty ((Φ b ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅
            (StackOver.twoFibreProductSnd (q b) a.classifying).left)) →
          let α := (verticalStableMapComparison Y.hom B.hom n i).choose
          let j := sliceExtensionMap D.ι
          let X := stableMapDMRealization V n c
            ∃ H : ConePresentationPartition X I, ∀ b : I,
              ∃ g : StackOver.Hom (N b) ((H.piece b).toStackOver X),
                g.left.IsFiberwiseEquiv ∧
                Nonempty (((show (N b).X.toSchPseudofunctor ⟶ sliceExtension D.fullsubcategory from
                  g.left.vcomp ((H.piece b).inclusionOver X).left) ≫ j) ≅ (Φ b ≫ α) ≫ sliceExtensionMap Q.ι) := by
  refine fun inc hi he d c hc hp Φ hM hΦ hb => ?_
  let cmp := verticalStableMapComparison Y.hom a.pair.quotient.hom n i
  have sub := cmp.choose_spec.2.choose_spec.2.choose_spec.2.2
  let V : SmoothProjectiveComplexVariety :=
    { scheme := Y.left, structureMap := Y.hom ≫ a.pair.quotient.hom, smooth := inferInstance }
  exact verticalMixedPartition W hT a ha h v n i inc hi he d c hc hp Φ hM hΦ hb cmp.choose
    sub.1 sub.2 cmp.choose_spec.1
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} V n c)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} V n c)
    (stableMapDMRealization_properties.{0} V n c).2.2.1

theorem verticalStagePartition
    (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    (s : ℕ) (a₀ : EdidinGrahamStablePair (K := ℂ) 1 1 0)
    [IsIntegral a₀.pair.quotient.left] [IsProjective a₀.pair.quotient.hom]
    [Smooth a₀.pair.quotient.hom] :
    let p₀ := a₀.pair
    letI := p₀.action
    letI := p₀.torsorObject.act
    ∀ (Yb : Over p₀.quotient.left)
      (eB : ComplexPoint p₀.quotient ≃ₜ borelApproximation PUnit.{1} s)
      (eY : ComplexPoint ((Over.map p₀.quotient.hom).obj Yb) ≃ₜ
        borelApproximation (ComplexPoint W.over) s)
      (coordinates : ComplexPoint p₀.torsorObject.E ≃ₜ
        Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (labels : ULift.{0} (Fin p₀.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (cover : p₀.torsorObject.E ⊗ W.over ⟶ (Over.map p₀.quotient.hom).obj Yb),
      (∀ (u : ComplexPoint p₀.torsorObject.E) (j : Fin (s + 1)),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ p₀.openTorsor.eps).left.appTop
            (AffineSpace.coord (Spec (CommRingCat.of ℂ)) (labels.symm (⟨0⟩, ⟨j⟩))))) →
      BorelAssociatedBundleChart s p₀.torsorObject.E W.over p₀.quotient Yb
        p₀.torsorObject.π cover coordinates eB eY →
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := p₀.torsorObject.E))
        (ModObj.smul (M := (T).X) (X := W.over))
        p₀.torsorObject.π Yb cover →
      ∀ [IsIntegral Yb.left]
        [IsProjective (Yb.hom ≫ p₀.quotient.hom)]
        [SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left + s)
          (Yb.hom ≫ p₀.quotient.hom)],
      let V : SmoothProjectiveComplexVariety :=
        { scheme := Yb.left
          structureMap := (Yb.hom ≫ p₀.quotient.hom)
          smooth := SmoothOfRelativeDimension.smooth (TopologicalSpace.dim W.over.left + s) _ }
      letI : IsProper V.over.hom := inferInstanceAs (IsProper V.structureMap)
      let p := fun w : ComplexPoint p₀.torsorObject.E => (Over.homMk (W.over.hom ≫ w.left) (by
        rw [Category.assoc, w.w]; exact Category.comp_id _) : W.over ⟶ p₀.torsorObject.E)
      let j : ComplexPoint p₀.torsorObject.E → (W.over ⟶ V.over) := fun w => lift (p w) (𝟙 W.over) ≫ cover
      ∀ (w : ComplexPoint p₀.torsorObject.E) [IsClosedImmersion (j w).left]
        (ι : effectiveNumericalCurveClasses W.structureMap →+
          effectiveNumericalCurveClasses V.structureMap), Function.Injective ι →
        (∀ d : effectiveNumericalCurveClasses W.structureMap,
          properNumericalCurvePushforward (j w).left (j w).w d.val = (ι d).val) →
        ∀ (d : effectiveNumericalCurveClasses W.structureMap)
          (β : IntegralSingularHomology 2 (ComplexPoint V.over)),
          β ∈ representedStableMapHomologyClasses V.over (ι d) →
          let projection : V.over ⟶ p₀.quotient := Over.homMk Yb.hom rfl
          IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map projection) β = 0 →
          let I := {u : IntegralSingularHomology 2 (ComplexPoint W.over) //
            u ∈ representedStableMapHomologyClasses W.over d ∧
            β = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (j w)) u}
          ∀ (n : ℕ) (m : Fin n),
            let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
            let F := fun i : I => stableMapEquivariantChowStack W T hT n i.val (𝟙 T)
            let q := fun i : I => stackActionQuotientForget T (F i).stack (F i).action
            let N := fun i : I => a₀.mixed (q i)
            let M := stableMapDMRealization V n β
            let D := degreeStableMapProperty V n β
            letI hd : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n β
            let Q := stableMapObjectProperty V.structureMap n
            let α := (verticalStableMapComparison Yb.hom p₀.quotient.hom n m).choose
            ∀ (Φ : ∀ i, (N i).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Yb.hom n)),
            (∀ i, IsSeparatedDMFiniteType (N i)) →
            (∀ i, IsNaturalMixedStableMap W T hT (𝟙 T) n i.val a₀ Yb cover (Φ i)) →
            (∀ i, Nonempty ((Φ i ≫ sliceToBase (stableMapSlicePseudofunctor Yb.hom n)) ≅
              (StackOver.twoFibreProductSnd (q i) a₀.classifying).left)) →
            ∃ P : ConePresentationPartition M I, ∀ i,
              ∃ g : StackOver.Hom (N i) ((P.piece i).toStackOver M),
                g.left.IsFiberwiseEquiv ∧
                Nonempty (((show (N i).X.toSchPseudofunctor ⟶ sliceExtension D.fullsubcategory from
                  g.left.vcomp ((P.piece i).inclusionOver M).left) ≫ sliceExtensionMap D.ι) ≅
                    (Φ i ≫ α) ≫ sliceExtensionMap Q.ι) := by
  refine fun Yb eB eY coordinates labels cover hcoord chart ha hInt hProj hSm
    w hcl ι hinj hnum d β hβ hz n m Φ hN hn hbΦ => ?_
  let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  have : Smooth (Yb.hom ≫ a₀.pair.quotient.hom) := hSm.smooth
  exact verticalRealizedPartition W hT a₀ ha chart w n m ι hinj hnum d β hβ hz Φ hN hn hbΦ

theorem verticalStageAssembly
    (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    (s : ℕ) (_hs : 2 ≤ s) (a₀ : EdidinGrahamStablePair (K := ℂ) 1 1 0)
    (hspec : a₀ = mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s + 1) (by omega)) :
    let p₀ := a₀.pair
    letI := p₀.action
    letI := p₀.torsorObject.act
    ∀ (Yb : Over p₀.quotient.left)
      (eB : ComplexPoint p₀.quotient ≃ₜ borelApproximation PUnit.{1} s)
      (eY : ComplexPoint ((Over.map p₀.quotient.hom).obj Yb) ≃ₜ
        borelApproximation (ComplexPoint W.over) s)
      (coordinates : ComplexPoint p₀.torsorObject.E ≃ₜ
        Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (labels : ULift.{0} (Fin p₀.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (cover : p₀.torsorObject.E ⊗ W.over ⟶ (Over.map p₀.quotient.hom).obj Yb),
      (∀ (u : ComplexPoint p₀.torsorObject.E) (j : Fin (s + 1)),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ p₀.openTorsor.eps).left.appTop
            (AffineSpace.coord (Spec (CommRingCat.of ℂ)) (labels.symm (⟨0⟩, ⟨j⟩))))) →
      BorelAssociatedBundleChart s p₀.torsorObject.E W.over p₀.quotient Yb
        p₀.torsorObject.π cover coordinates eB eY →
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := p₀.torsorObject.E))
        (ModObj.smul (M := (T).X) (X := W.over))
        p₀.torsorObject.π Yb cover →
      ∀ [IsIntegral ((Over.map p₀.quotient.hom).obj Yb).left]
        [IsProjective ((Over.map p₀.quotient.hom).obj Yb).hom]
        [SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left + s)
          ((Over.map p₀.quotient.hom).obj Yb).hom],
      let V : SmoothProjectiveComplexVariety :=
        { scheme := ((Over.map p₀.quotient.hom).obj Yb).left
          structureMap := ((Over.map p₀.quotient.hom).obj Yb).hom
          smooth := SmoothOfRelativeDimension.smooth (TopologicalSpace.dim W.over.left + s) _ }
      letI : IsProper V.over.hom := inferInstanceAs (IsProper V.structureMap)
      let p := fun w : ComplexPoint p₀.torsorObject.E => (Over.homMk (W.over.hom ≫ w.left) (by
        rw [Category.assoc, w.w]; exact Category.comp_id _) : W.over ⟶ p₀.torsorObject.E)
      let j : ComplexPoint p₀.torsorObject.E → (W.over ⟶ V.over) := fun w => lift (p w) (𝟙 W.over) ≫ cover
      ∀ (w : ComplexPoint p₀.torsorObject.E) [IsClosedImmersion (j w).left]
        (ι : effectiveNumericalCurveClasses W.structureMap →+
          effectiveNumericalCurveClasses V.structureMap), Function.Injective ι →
        (∀ d : effectiveNumericalCurveClasses W.structureMap,
          properNumericalCurvePushforward (j w).left (j w).w d.val = (ι d).val) →
        ∀ (d : effectiveNumericalCurveClasses W.structureMap)
          (β : IntegralSingularHomology 2 (ComplexPoint V.over)),
          β ∈ representedStableMapHomologyClasses V.over (ι d) →
          let projection : V.over ⟶ p₀.quotient := Over.homMk Yb.hom rfl
          IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map projection) β = 0 →
          let I := {u : IntegralSingularHomology 2 (ComplexPoint W.over) //
            u ∈ representedStableMapHomologyClasses W.over d ∧
            β = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (j w)) u}
          ∀ [Fintype I] (n : ℕ) (_ : Fin n) (k : Fin n → ℕ)
            (A : FiniteBorelDescendantStage (representedStableMapNumericalFiber W d)
              n s (2*s) (borelApproximation (ComplexPoint W.over) s) (borelApproximation PUnit s))
            (x : I → representedStableMapNumericalFiber W d),
            (∀ i, IsGeometricStableMapBorelStage W n i.val s
              (A.reindex (fun _ : PUnit.{1} => x i))) →
            (∀ i, A.v (x i) + s = gwVirtualDimension V n β) →
            let M := stableMapDMRealization V n β
            let hS := stableMapDMRealization_properties.{0} V n β
            let hM : IsSeparatedDMFiniteType M := ⟨hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.1⟩
            ∃ (q : ∀ i, StackOver.Hom (A.M (x i)) M)
              (hq : ∀ i, IsProperMorphismDMStacks (A.hM (x i)) hM (q i))
              (c : I → (A.P ⟶ schemePower V.over n)),
              (∀ i (U : Scheme.{0}) (w : (A.M (x i)).X.toSchPseudofunctor.obj ⟨op U⟩),
                ((schemeStackMap (c i).left).app ⟨op U⟩).toFunctor.obj
                  (((A.ev (x i)).left.app ⟨op U⟩).toFunctor.obj w) =
                ((evaluationProductMorphism V n β).left.app ⟨op U⟩).toFunctor.obj
                  (((q i).left.app ⟨op U⟩).toFunctor.obj w)) ∧
              (∀ i j, ContinuousMap.Homotopic
                ((complexAnalytification.map (c i) ≫ schemePowerProjTop V.over n j) ≫
                  TopCat.ofHom eY.toContinuousMap).hom (A.pr j).hom) ∧
              (∀ (t : ℕ) (_ : descendantCycleDim V n k β = (t : ℤ))
                (hx : ∀ i, (stageCappedCycle A (x i) k).1 = (t : ℤ)),
              descendantPsiCapClass V n β k (t : ℤ) =
                ∑ i, chowProperPushforward ℂ (t : ℤ) (A.hM (x i)) hM (q i) (hq i)
                  (hx i ▸ (stageCappedCycle A (x i) k).2)) := by
  intro p₀
  let := p₀.action
  let := p₀.torsorObject.act
  intro Yb eB eY coordinates labels cover hcoord chart ha hInt hProj hSm
    V p j w hcl ι hinj hnum d β hβ projection hz I hI n m k A x hx hv M hS hM
  have hbase : IsIntegral a₀.pair.quotient.left ∧ IsProjective a₀.pair.quotient.hom ∧
      Smooth a₀.pair.quotient.hom := by
    rw [hspec]
    let a₀ := mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s+1) (by omega)
    let B := a₀.pair.quotient
    have : IsIntegral B.left := mkStandardStablePair_quotient_isIntegral 1 0 (s+1) (by omega)
    have : IsProjective B.hom := mkStandardStablePair_quotient_isProjective 1 1 0 (s+1) (by omega)
    have hb : SmoothOfRelativeDimension s B.hom := by
      have h := pair_quotient_smoothOfRelativeDimension 1 (k := ℂ) a₀
      have hd : a₀.pair.dimension = s+1 := mkStandardStablePair_rankOne_dimension 1 0 s _
      rw [hd, Nat.add_sub_cancel] at h
      exact h
    have : Smooth B.hom := hb.smooth
  
    exact ⟨inferInstanceAs (IsIntegral B.left), inferInstanceAs (IsProjective B.hom),
      inferInstanceAs (Smooth B.hom)⟩
  have := hbase.1
  have := hbase.2.1
  have := hbase.2.2
  have : IsIntegral Yb.left := hInt
  have : IsProjective (Yb.hom ≫ p₀.quotient.hom) := hProj
  have : Smooth (Yb.hom ≫ p₀.quotient.hom) := hSm.smooth
  have : SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left + s)
      (Yb.hom ≫ p₀.quotient.hom) := hSm
  let V' : SmoothProjectiveComplexVariety :=
    { scheme := Yb.left, structureMap := Yb.hom ≫ p₀.quotient.hom, smooth := inferInstance }
  have hstage := fun i : I =>
    verticalPieceComparison W s _hs a₀ hspec Yb eB eY coordinates labels cover hcoord chart ha n m β i.val A (x i) (hx i) (hv i) hM
  have hN := fun i : I => (hstage i).2.1
  let Φ := fun i : I => (hstage i).2.2.choose
  have hbΦ := fun i : I => (hstage i).2.2.choose_spec.1
  have hn := fun i : I => (hstage i).2.2.choose_spec.2.1
  have hcap := fun i : I => (hstage i).2.2.choose_spec.2.2
  have partition := verticalStagePartition W s a₀ Yb eB eY coordinates labels cover hcoord chart ha w ι hinj hnum d β hβ hz n m Φ hN hn hbΦ
  let P := partition.choose
  have pieces := partition.choose_spec
  have hp := fun i : I => isSeparatedDMFiniteType_closedSubstack (stableMapDMRealization V' n β) hM (P.piece i)
  have hi := fun i : I => closedSubstack_inclusionOver_isProper hM (P.piece i) (hp i)
  have hpiece := fun i : I => hcap i (P.piece i) (pieces i).choose
    (pieces i).choose_spec.1 (pieces i).choose_spec.2 (hp i) (hi i) (P.isOpen i) k
  exact verticalPartitionSum W V' n s β eY A x k hM P hpiece

theorem verticalMixedChow
    (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    (s : ℕ) (_hs : 2 ≤ s) :
    let a₀ := mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s + 1) (by omega)
    let p₀ := a₀.pair
    letI := p₀.action
    letI := p₀.torsorObject.act
    ∀ (Yb : Over p₀.quotient.left)
      (eB : ComplexPoint p₀.quotient ≃ₜ borelApproximation PUnit.{1} s)
      (eY : ComplexPoint ((Over.map p₀.quotient.hom).obj Yb) ≃ₜ
        borelApproximation (ComplexPoint W.over) s)
      (coordinates : ComplexPoint p₀.torsorObject.E ≃ₜ
        Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (labels : ULift.{0} (Fin p₀.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (cover : p₀.torsorObject.E ⊗ W.over ⟶ (Over.map p₀.quotient.hom).obj Yb),
      (∀ (u : ComplexPoint p₀.torsorObject.E) (j : Fin (s + 1)),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ p₀.openTorsor.eps).left.appTop
            (AffineSpace.coord (Spec (CommRingCat.of ℂ)) (labels.symm (⟨0⟩, ⟨j⟩))))) →
      BorelAssociatedBundleChart s p₀.torsorObject.E W.over p₀.quotient Yb
        p₀.torsorObject.π cover coordinates eB eY →
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := p₀.torsorObject.E))
        (ModObj.smul (M := (T).X) (X := W.over))
        p₀.torsorObject.π Yb cover →
      ∀ [IsIntegral ((Over.map p₀.quotient.hom).obj Yb).left]
        [IsProjective ((Over.map p₀.quotient.hom).obj Yb).hom]
        [SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left + s)
          ((Over.map p₀.quotient.hom).obj Yb).hom],
      let V : SmoothProjectiveComplexVariety :=
        { scheme := ((Over.map p₀.quotient.hom).obj Yb).left
          structureMap := ((Over.map p₀.quotient.hom).obj Yb).hom
          smooth := SmoothOfRelativeDimension.smooth (TopologicalSpace.dim W.over.left + s) _ }
      letI : IsProper V.over.hom := inferInstanceAs (IsProper V.structureMap)
      let p := fun w : ComplexPoint p₀.torsorObject.E => (Over.homMk (W.over.hom ≫ w.left) (by
        rw [Category.assoc, w.w]; exact Category.comp_id _) : W.over ⟶ p₀.torsorObject.E)
      let j : ComplexPoint p₀.torsorObject.E → (W.over ⟶ V.over) := fun w => lift (p w) (𝟙 W.over) ≫ cover
      ∀ (w : ComplexPoint p₀.torsorObject.E) [IsClosedImmersion (j w).left]
        (ι : effectiveNumericalCurveClasses W.structureMap →+
          effectiveNumericalCurveClasses V.structureMap), Function.Injective ι →
        (∀ d : effectiveNumericalCurveClasses W.structureMap,
          properNumericalCurvePushforward (j w).left (j w).w d.val = (ι d).val) →
        ∀ (d : effectiveNumericalCurveClasses W.structureMap)
          (β : IntegralSingularHomology 2 (ComplexPoint V.over)),
          β ∈ representedStableMapHomologyClasses V.over (ι d) →
          let projection : V.over ⟶ p₀.quotient := Over.homMk Yb.hom rfl
          IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map projection) β = 0 →
          let I := {u : IntegralSingularHomology 2 (ComplexPoint W.over) //
            u ∈ representedStableMapHomologyClasses W.over d ∧
            β = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (j w)) u}
          ∀ [Fintype I] (n : ℕ) (_ : Fin n) (k : Fin n → ℕ)
            (A : FiniteBorelDescendantStage (representedStableMapNumericalFiber W d)
              n s (2*s) (borelApproximation (ComplexPoint W.over) s) (borelApproximation PUnit s))
            (x : I → representedStableMapNumericalFiber W d),
            (∀ i, IsGeometricStableMapBorelStage W n i.val s
              (A.reindex (fun _ : PUnit.{1} => x i))) →
            (∀ i, A.v (x i) + s = gwVirtualDimension V n β) →
            let M := stableMapDMRealization V n β
            let hS := stableMapDMRealization_properties.{0} V n β
            let hM : IsSeparatedDMFiniteType M := ⟨hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.1⟩
            ∃ (q : ∀ i, StackOver.Hom (A.M (x i)) M)
              (hq : ∀ i, IsProperMorphismDMStacks (A.hM (x i)) hM (q i))
              (c : I → (A.P ⟶ schemePower V.over n)),
              (∀ i (U : Scheme.{0}) (w : (A.M (x i)).X.toSchPseudofunctor.obj ⟨op U⟩),
                ((schemeStackMap (c i).left).app ⟨op U⟩).toFunctor.obj
                  (((A.ev (x i)).left.app ⟨op U⟩).toFunctor.obj w) =
                ((evaluationProductMorphism V n β).left.app ⟨op U⟩).toFunctor.obj
                  (((q i).left.app ⟨op U⟩).toFunctor.obj w)) ∧
              (∀ i j, ContinuousMap.Homotopic
                ((complexAnalytification.map (c i) ≫ schemePowerProjTop V.over n j) ≫
                  TopCat.ofHom eY.toContinuousMap).hom (A.pr j).hom) ∧
              (∀ (t : ℕ) (_ : descendantCycleDim V n k β = (t : ℤ))
                (hx : ∀ i, (stageCappedCycle A (x i) k).1 = (t : ℤ)),
              descendantPsiCapClass V n β k (t : ℤ) =
                ∑ i, chowProperPushforward ℂ (t : ℤ) (A.hM (x i)) hM (q i) (hq i)
                  (hx i ▸ (stageCappedCycle A (x i) k).2)) := by
  exact verticalStageAssembly W s _hs _ rfl

end HodgeAtoms
