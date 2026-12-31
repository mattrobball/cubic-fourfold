module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.chart_values.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.values

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with

public section


open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Compute the chart equations from the same comparison on which the
absolute target is specified, before changing the stable map presentation. -/
theorem absoluteChartEvaluationOfSlice (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S : Scheme.{0} := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let P := degreeStableMapProperty Y n β
    let M₀ := P.fullsubcategory
    let B₀ := prestableCurveStack n S
    let C := universalPrestableCurve.{0} n
    let C₀ := C.over S
    let q₀ := C.projectionOver S
    let pLarge := degreeForgetfulMorphism Y n β
    let qLarge := liftStrongTrans.{1} q₀ ≫ markedCurveStackLiftToFamilies n S
    let U₀ := tautologicalCurve Y n β
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
    let Babs : SchPseudofunctor.{0} := sliceExtension B₀
    let Cabs : SchPseudofunctor.{0} := sliceExtension C₀
    ∀ (p₀ : M₀ ⟶ B₀)
      (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ pLarge),
    ∀ (hBG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (B₀.obj ⟨T⟩))
      (hBS : B₀.IsStack (Scheme.fppfTopology.over S))
      (hCG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (C₀.obj ⟨T⟩))
      (hCS : C₀.IsStack (Scheme.fppfTopology.over S)),
    let B := (StackOver.ofSlice B₀ hBG hBS).X
    let C' := (StackOver.ofSlice C₀ hCG hCS).X
    ∀ (iM : M₀ ⟶ abs.comp Mabs)
      (iB : B₀ ⟶ abs.comp Babs)
      (iC : C₀ ⟶ abs.comp Cabs)
      (p : Mabs ⟶ Babs)
      (q : Cabs ⟶ Babs)
      (bCurve : Babs ⟶ markedCurveStack n)
      (_ib : iB ≫ abs.whiskerLeft bCurve ≅ 𝟙 B₀)
      (ip : iM ≫ abs.whiskerLeft p ≅ p₀ ≫ iB)
      (iq : iC ≫ abs.whiskerLeft q ≅ q₀ ≫ iB),
    IsSliceInclusion.{1, 0, 0, 1} M₀ iM →
    IsSliceInclusion.{1, 0, 0, 1} B₀ iB →
    IsSliceInclusion.{1, 0, 0, 1} C₀ iC →
    let U := TauCeti.Stack.twoFiberProduct p q
    let π := TauCeti.Stack.twoFiberProduct.fst p q
    let p' := TauCeti.Stack.twoFiberProduct.snd p q
    let comm := twoFibreProductComm p q
    let π₀ : U₀.1 ⟶ M₀.comp catULift.{1} := U₀.2
    let p₀' : U₀.1 ⟶ C₀.comp catULift.{1} := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge qLarge
    let U₀abs := sliceExtension U₀.1
    ∀ (iU : U₀.1 ⟶ abs.comp U₀abs)
      (eAbs : U₀abs ⟶ U.comp catULift.{1}),
      let leftπ := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} π)
      let rightπ := π₀ ≫ liftStrongTrans.{1} iM
      let leftp' := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} p')
      let rightp' := p₀' ≫ liftStrongTrans.{1} iC
      ∀ (eπ : ∀ T, leftπ.app T ≅ rightπ.app T)
        (ep' : ∀ T, leftp'.app T ≅ rightp'.app T),
    let cell :=
      ∀ (T : Over S) (x : U₀.1.obj ⟨op T⟩),
        let t := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
        let b := (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
        let y : U.obj b := (eAbs.app b).toFunctor.obj ((iU.app t).toFunctor.obj x)
        ∃ m : (p₀.app t).toFunctor.obj x.fst ≅ (q₀.app t).toFunctor.obj x.snd,
          ((markedCurveStackLiftToFamilies n S).app t).toFunctor.map (ULiftHom.up.map m.hom) =
            (mp.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom ∧
          (comm.hom.as.app b).toNatTrans.app y ≫
              (q.app b).toFunctor.map ((ep' t).hom.toNatTrans.app x).down ≫
              (iq.hom.as.app t).toNatTrans.app x.snd =
            (p.app b).toFunctor.map ((eπ t).hom.toNatTrans.app x).down ≫
              (ip.hom.as.app t).toNatTrans.app x.fst ≫ (iB.app t).toFunctor.map m.hom
    cell →
    ∀ (hG : ∀ V : (Over S)ᵒᵖ, IsGroupoid (M₀.obj ⟨V⟩))
      (hS : M₀.IsStack (Scheme.fppfTopology.over S))
      (pM : StackInGroupoids.Hom (StackOver.ofSlice M₀ hG hS).X B) (qC : StackInGroupoids.Hom C' B), HEq pM p → HEq qC q →
    ∀ (eM : U₀abs ⟶ (TauCeti.Stack.twoFiberProduct pM qC).comp catULift.{1}), HEq eM eAbs →
    ∀ (F : StackInGroupoids.Hom (twoFibreProductStack pM qC) (schemeStack Y.scheme)),
      (∀ (T : Over S) (x : U₀.1.obj ⟨op T⟩),
        ((F.app ⟨op T.left⟩).toFunctor.obj ((eM.app ⟨op T.left⟩).toFunctor.obj
          ((iU.app ⟨op T⟩).toFunctor.obj x))).down.as =
          universalTargetCodomainPoint Y ((universalTargetMorphism Y n β).app ⟨op T⟩ |>.toFunctor.obj x)) →
      AbsoluteChartEvaluation Y n β hG hS (B := B) (C := C') pM qC
        (sliceToBase B₀) (sliceToBase C₀) F := by
  refine fun p₀ mp hBG hBS hCG hCS iM iB iC p q bCurve ib ip iq hiM hiB hiC
    iU eAbs eπ ep' hCell hG hS pM qC hp hq => ?_
  obtain rfl := (eq_of_heq hp).symm
  obtain rfl := (eq_of_heq hq).symm
  intro eM he
  obtain rfl := (eq_of_heq he).symm
  intro F hv
  let := degreeStableMapProperty_isClosed Y n β
  refine (absoluteChartEvaluation_iff Y n β hG hS
    (B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
    (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
    p q _ _ F).mpr ?_
  obtain ⟨c, e, τ, hb', hc', h1, h2, h3, h4⟩ := exists_absoluteTarget_values Y n β
      (hClosed := degreeStableMapProperty_isClosed Y n β) p₀ mp hBG hiM hiB
      hiC p q bCurve ib ip iq F
      (fun {T} k x => (eAbs.app ⟨op T⟩).toFunctor.obj ((iU.app ⟨op (Over.mk k)⟩).toFunctor.obj x))
      (fun {T} k x => hv (Over.mk k) x)
      (fun {T} k x => by
        obtain ⟨m, hm, hcell⟩ := hCell (Over.mk k) x
        exact ⟨m, ULiftHom.down.mapIso ((Cat.Hom.toNatIso (eπ ⟨op (Over.mk k)⟩)).app x),
          ULiftHom.down.mapIso ((Cat.Hom.toNatIso (ep' ⟨op (Over.mk k)⟩)).app x), hm, hcell⟩)
  exact ⟨bCurve, c, e, τ, hb', hc', h1, h2, h3, h4⟩

end HodgeAtoms.Stack
