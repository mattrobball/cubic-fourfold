module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_prestable_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_stable_range_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointed_genusZero

public section
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option backward.isDefEq.respectTransparency false in
/-- The selected first-section comparison identifies each stable source
family with the inserted family over the same contracted curve. -/
theorem forgettingInsertionPoint
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let S := Spec (.of ℂ)
    let C := (universalPrestableCurve.{0} n).over S
    let M := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    ∀ (i : C ⟶ prestableCurveStack (n+1) S)
      (θ : d.2.2.1 ≫ (tautologicalCurve Y n β).2 ≅ liftStrongTrans.{1} d.1)
      (T : Over S) (η : M.obj ⟨op T⟩),
      let y := (d.2.2.1.app ⟨op T⟩).toFunctor.obj η
      let x : C.obj ⟨op T⟩ := y.snd
      let F := η.obj.of.obj
      let _G := ((d.1.app ⟨op T⟩).toFunctor.obj η).obj.of.obj
      let r := d.2.2.2 T η
      let l := ((θ.hom.as.app ⟨op T⟩).toNatTrans.app η).down.hom.iso.hom.hom.curve.hom
      let Z := (i.app ⟨op T⟩).toFunctor.obj x
      let A := familyOf x.obj
      let B := familyOf Z
      let X : Family (n+1) T.left := (ShrinkHoms.functor
        ((markedCurveFamilies (n+1)).obj ⟨op T.left⟩)).obj
          ⟨Core.mk (MarkedCurveFamily.ofPointed F.curve), MarkedCurveFamily.ofPointed_genusZero η.obj.of.property⟩
      ∀ c₀ : B.space ⟶ A.space,
        x.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom ≫ yoneda.map l =
          yoneda.map (F.curve.marking 0 ≫ r) →
        (∃ cover : Scheme.Cover.{0} Scheme.etalePrecoverage T.left, ∀ j : cover.I₀,
          let U := cover.X j
          let f := cover.f j
          ∃ (P : PointedPrestableFamily U (n + 1)) (Q : PointedPrestableFamily U n)
            (a : B.pullback f ≅ MarkedCurveFamily.ofPointed P)
            (b : A.pullback f ≅ MarkedCurveFamily.ofPointed Q)
            (c : P.total ⟶ Q.total) (hc : c ≫ Q.toBase = P.toBase)
            (δ : U ⟶ Q.total) (hδ : δ ≫ Q.toBase = 𝟙 U),
            (InducedCategory.Hom.mk
                (SplitEpi.pullback (f := A.space.hom.hom)
                  ⟨x.val.section_.hom, congrArg (·.hom) x.val.id⟩
                  (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f))).section_ :
                AlgSpace.ofScheme.obj U ⟶ (A.pullback f).space.left) ≫ b.hom.1.left =
              AlgSpace.ofScheme.map δ ∧
            a.hom.1.left.hom ≫ yoneda.map c ≫ b.inv.1.left.hom ≫
                pullback.fst A.space.hom.hom (yoneda.map f) =
              pullback.fst B.space.hom.hom (yoneda.map f) ≫ c₀.left.hom ∧
            extraMarkFiberDescription (Nat.succ_pos n)
              (PrestableMap.const (q := 𝟙 U) P (𝟙 U) (by simp))
              (PrestableMap.const (q := 𝟙 U) Q (𝟙 U) (by simp)) (Iso.refl U) c hc δ hδ ) →
        ∃! m : X ⟶ Z, (familyHom m).left.hom ≫ c₀.left.hom ≫
          y.iso.inv.hom.iso.hom.1.left.hom ≫ yoneda.map l = yoneda.map r := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro S C M d i θ T η y x F G r l Z A B X c₀ hsec hloc
  obtain ⟨cover, hc⟩ := hloc
  obtain ⟨hr, hm, hs, -, hfib⟩ := forgettingStableRangeContraction Y n β hStable T η
  let ξ := (d.1.app ⟨op T⟩).toFunctor.obj η
  let e : A ≅ MarkedCurveFamily.ofPointed G.curve :=
    y.iso.inv.hom.iso ≪≫ (((degreeForgetfulMorphism Y n β).app ⟨op T⟩).toFunctor.map
      ((θ.hom.as.app ⟨op T⟩).toNatTrans.app η)).hom.iso
  let s : SplitEpi A.space.hom.hom := ⟨x.val.section_.hom, congrArg (·.hom) x.val.id⟩
  have h := forgettingPrestableExpansionComparison F G η.obj.of.property ξ.obj.of.property
    (degreeStableMapProperty_stable η.property) (degreeStableMapProperty_stable ξ.property)
    r hr hfib hm hs (MarkedCurveFamily.ofPointed_genusZero η.obj.of.property)
    Z A e s hsec c₀.left.hom cover
  have he : e.hom.1.left.hom = y.iso.inv.hom.iso.hom.1.left.hom ≫ yoneda.map l := rfl
  rw [← he]
  apply h
  intro j
  obtain ⟨P, Q, a, b, c, hbase, δ, hδ, h0, ha, hx⟩ := hc j
  have h0' := congrArg InducedCategory.Hom.hom h0
  exact ⟨P, Q, a, b, c, hbase, δ, hδ, h0', ha, hx⟩

end HodgeAtoms.Stack
