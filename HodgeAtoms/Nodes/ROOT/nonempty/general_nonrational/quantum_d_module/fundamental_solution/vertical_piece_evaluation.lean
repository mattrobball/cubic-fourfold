module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_stage_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_ordinary_mark
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_twist_descent
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.chart_align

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

open CategoryTheory.Limits

theorem verticalPieceEvaluation
    (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    (s : ℕ) (_hs : 2 ≤ s) (a₀ : EdidinGrahamStablePair (K := ℂ) 1 1 0)
    (_hspec : a₀ = mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s + 1) (by omega)) :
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
        A.M x = N →
        ∀ (hM : IsSeparatedDMFiniteType M)
          (Φ : N.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Yb.hom n)),
          Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Yb.hom n)) ≅ bm) →
          IsNaturalMixedStableMap W T hT (𝟙 T) n b a₀ Yb cover Φ →
          let α := (verticalStableMapComparison Yb.hom p₀.quotient.hom n _m).choose
          ∀ (L : ClosedSubstack M.X) (g : StackOver.Hom N (L.toStackOver M)),
            g.left.IsFiberwiseEquiv →
            Nonempty (((show N.X.toSchPseudofunctor ⟶ sliceExtension D.fullsubcategory from
              g.left.vcomp (L.inclusionOver M).left) ≫ sliceExtensionMap D.ι) ≅
              (Φ ≫ α) ≫ sliceExtensionMap Q.ι) →
          ∀ (q : StackOver.Hom (A.M x) M)
            (hq : IsProperMorphismDMStacks (A.hM x) hM q),
            HEq q.left (g.left.vcomp (L.inclusionOver M).left) →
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
              ∀ t, chowProperPushforward ℂ t (A.hM x) hM u hu =
                chowProperPushforward ℂ t (A.hM x) hM q hq := by
  refine fun Yb eB eY coords labels cover hc chart ha hI hP hS n m β b {C} A x hx hm hM Φ hb hn L g hg hcell q hq hqe => ?_
  let p₀ := a₀.pair
  let V : SmoothProjectiveComplexVariety :=
    { scheme := Yb.left, structureMap := Yb.hom ≫ p₀.quotient.hom, smooth := hS.smooth }
  let M := stableMapDMRealization V n β
  let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let F := stableMapEquivariantChowStack W T hT n b (𝟙 T)
  let q₀ := stackActionQuotientForget T F.stack F.action
  let N := a₀.mixed q₀
  have : Smooth (Yb.hom ≫ p₀.quotient.hom) := hS.smooth
  have : IsIntegral ((Over.map p₀.quotient.hom).obj Yb).left := hI
  have : IsProper ((Over.map p₀.quotient.hom).obj Yb).hom := inferInstanceAs (IsProper (Yb.hom ≫ p₀.quotient.hom))
  have coords' := verticalStageCoordinates W s _hs a₀ _hspec Yb eB eY coords labels cover hc chart ha n m b A x hx hm
  let c := coords'.choose
  let yr := coords'.choose_spec.choose
  let rep := coords'.choose_spec.choose_spec.choose
  have data := coords'.choose_spec.choose_spec.choose_spec
  have hy := data.1
  have he := data.2.1
  have ht := data.2.2.1
  have heval := data.2.2.2
  let P := (Over.map p₀.quotient.hom).obj Yb
  have align := mixedEvaluationChart_alignment W T hT (𝟙 T) n b a₀ Yb cover Φ hn
    (Or.inl rfl) yr he P (𝟙 _) (𝟙 _) (Category.id_comp _) rep hy
  let τ := align.choose
  have hτ := align.choose_spec.1
  have hiso := align.choose_spec.2.1
  have heq := align.choose_spec.2.2.1
  have hmark := align.choose_spec.2.2.2
  let u := g.left.vcomp (L.inclusionOver M).left
  have hv := verticalOrdinaryMark W s a₀ Yb n m β b Φ L g hcell
  have desc := verticalTwistDescent q₀ a₀.classifying (A.hM x) hM q hq
    ((A.ev x).left.vcomp (schemeStackMap c.left)) (evaluationProductMorphism V n β).left
    hm u hqe τ hτ hiso heq
  suffices e : ∀ (U : Scheme.{0}) (z : (A.M x).X.toSchPseudofunctor.obj ⟨op U⟩)
      (w : N.X.toSchPseudofunctor.obj ⟨op U⟩),
      HEq z ((τ.left.app ⟨op U⟩).toFunctor.obj w) →
        ((schemeStackMap c.left).app ⟨op U⟩).toFunctor.obj
          (((A.ev x).left.app ⟨op U⟩).toFunctor.obj z) =
        ((evaluationProductMorphism V n β).left.app ⟨op U⟩).toFunctor.obj
          ((u.app ⟨op U⟩).toFunctor.obj w) by
    have sol := desc e
    exact ⟨sol.choose,sol.choose_spec.choose,c,sol.choose_spec.choose_spec.1,ht,
      sol.choose_spec.choose_spec.2⟩
  intro U z w hw
  apply ULift.ext
  apply Discrete.ext
  have coord := fun i => (heval U z _ hw i).trans ((hmark i U w).trans (hv U w i).symm)
  refine WidePullback.hom_ext (fun _ : Fin n => V.structureMap) _ _ coord ?_
  rw [← WidePullback.π_arrow (fun _ : Fin n => V.structureMap) m]
  exact (Category.assoc _ _ V.structureMap).symm.trans
    ((congrArg (fun a => a ≫ V.structureMap) (coord m)).trans (Category.assoc _ _ V.structureMap))

end HodgeAtoms
