module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.lift_modification
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api

public section
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option backward.isDefEq.respectTransparency false in
/-- The identification of the old marked family under first-mark stabilization
respects the projection to the old total scheme after base change. -/
theorem forgettingInsertionTargetPullback
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let S := Spec (.of ℂ)
    let M := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    ∀ (θ : d.2.2.1 ≫ (tautologicalCurve Y n β).2 ≅ liftStrongTrans.{1} d.1)
      {T T' : LocallyDiscrete (Over S)ᵒᵖ} (f : T ⟶ T') (a : M.obj T),
      let a' := (M.map f).toFunctor.obj a
      let x := (d.2.2.1.app T).toFunctor.obj a
      let z := (d.2.2.1.app T').toFunctor.obj a'
      let ψ := (d.2.2.1.naturality f).hom.toNatTrans.app a
      let G := ((d.1.app T).toFunctor.obj a).obj.of.obj.curve
      let l := ((θ.hom.as.app T).toNatTrans.app a).down.hom.iso.hom.hom.curve.hom
      let l' := ((θ.hom.as.app T').toNatTrans.app a').down.hom.iso.hom.hom.curve.hom
      let w := ((d.1.naturality f).hom.toNatTrans.app a).hom.iso.hom.hom.curve.hom
      (familyHom ψ.snd.down.hom).left.hom ≫
        pullback.fst (familyOf x.snd.obj).space.hom.hom (yoneda.map f.as.unop.left) ≫
        x.iso.inv.hom.iso.hom.1.left.hom ≫ yoneda.map l =
      z.iso.inv.hom.iso.hom.1.left.hom ≫ yoneda.map l' ≫
        yoneda.map (w ≫ pullback.fst G.toBase f.as.unop.left) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro S M d θ T T' f a a' x z ψ G l l' w
  let x' := ((tautologicalCurve Y n β).1.map f).toFunctor.obj x
  have hy : (familyHom ψ.snd.down.hom).left.hom ≫ x'.iso.inv.hom.iso.hom.1.left.hom =
      z.iso.inv.hom.iso.hom.1.left.hom ≫ yoneda.map ψ.fst.down.hom.iso.hom.hom.curve.hom :=
    congrArg (fun u => u.hom.iso.hom.1.left.hom) ψ.w'
  have hx : x'.iso.inv.hom.iso.hom.1.left.hom ≫
      yoneda.map (pullback.fst x.fst.obj.of.obj.curve.toBase f.as.unop.left) =
      pullback.fst (familyOf x.snd.obj).space.hom.hom (yoneda.map f.as.unop.left) ≫
        x.iso.inv.hom.iso.hom.1.left.hom := by
    let ξ := x.fst.obj.of.obj
    let q := degreeForgetfulMorphism Y n β
    let π := Pseudofunctor.StrongTrans.vcomp
      (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))))
      (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))
    let G := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)
    have hα : x'.iso.inv =
        (π.naturality f).hom.toNatTrans.app x.snd ≫ (G.map f).toFunctor.map x.iso.inv ≫
          (q.naturality f).inv.toNatTrans.app x.fst := by
      change ((TauCeti.Stack.twoFiberProduct.map q π f.as).obj x).iso.inv = _
      rfl
    have hπ : ((π.naturality f).hom.toNatTrans.app x.snd).hom.iso.hom.1.left.hom =
        𝟙 _ := by
      let S := Spec (.of ℂ)
      let C := universalPrestableCurve.{0} n
      let ρ := C.projectionOver S
      let ι := markedCurveStackLiftToFamilies n S
      have hρ : (ρ.naturality f).hom = 𝟙 _ := rfl
      have hLeft : (catULift.{1}.mapComp ((C.over S).map f) (ρ.app T')).inv = 𝟙 _ := rfl
      have hRight : (catULift.{1}.mapComp (ρ.app T)
          (((Over.forget S).op.toPseudofunctor.comp (markedCurveStack.{0} n)).map f)).hom =
          𝟙 _ := rfl
      have hLift : ((liftStrongTrans.{1} ρ).naturality f).hom = 𝟙 _ := by
        simp only [liftStrongTrans, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
          hρ, PrelaxFunctor.map₂_id, hLeft, hRight, Category.id_comp]
        exact Category.id_comp _
      change ((((liftStrongTrans.{1} ρ) ≫ ι).naturality f).hom.toNatTrans.app
        x.snd).hom.iso.hom.1.left.hom = _
      rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, hLift, Cat.Hom₂.id_app,
        (ι.app T').toFunctor.map_id, Category.id_comp]
      rfl
    have hq : ((q.naturality f).inv.toNatTrans.app x.fst).hom.iso.hom.1.left.hom ≫
        yoneda.map (pullback.fst ξ.curve.toBase f.as.unop.left) =
        pullback.fst (yoneda.map ξ.curve.toBase) (yoneda.map f.as.unop.left) :=
      ((Iso.inv_comp_eq (PreservesPullback.iso yoneda ξ.curve.toBase f.as.unop.left)).2
        (PreservesPullback.iso_hom_fst yoneda ξ.curve.toBase f.as.unop.left).symm)
    let η := MarkedCurveSections.familyOf (n := n) (T := T.as.unop.left) x.snd.obj
    have hpull : ((G.map f).toFunctor.map x.iso.inv).hom.iso.hom.1.left.hom ≫
        pullback.fst (yoneda.map ξ.curve.toBase) (yoneda.map f.as.unop.left) =
        pullback.fst η.space.hom.hom (yoneda.map f.as.unop.left) ≫
          x.iso.inv.hom.iso.hom.1.left.hom :=
      pullback.lift_fst _ _ _
    have hαUnderlying : x'.iso.inv.hom.iso.hom.1.left.hom =
        ((π.naturality f).hom.toNatTrans.app x.snd).hom.iso.hom.1.left.hom ≫
          ((G.map f).toFunctor.map x.iso.inv).hom.iso.hom.1.left.hom ≫
          ((q.naturality f).inv.toNatTrans.app x.fst).hom.iso.hom.1.left.hom := by
      rw [hα]
      rfl
    simp only [hαUnderlying, hπ, Category.id_comp, Category.assoc]
    rw [hq]
    exact hpull
  have hθ := modification_naturality_app θ.hom.as f a
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app] at hθ
  have he : ((liftStrongTrans.{1} d.1).naturality f).hom.toNatTrans.app a =
      ULift.up ((d.1.naturality f).hom.toNatTrans.app a) := by
    rw [liftStrongTrans_naturality, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_hom]
    simp only [Cat.Hom₂.comp_app, catULift_mapComp_inv_app, catULift_mapComp_hom_app,
      catULift_map₂_app, Category.comp_id]
    exact Category.id_comp _
  rw [he] at hθ
  have hl : l' ≫ w = ψ.fst.down.hom.iso.hom.hom.curve.hom ≫
      pullback.map x.fst.obj.of.obj.curve.toBase f.as.unop.left G.toBase f.as.unop.left
        l (𝟙 _) (𝟙 _) (by rw [Category.comp_id]; exact
          ((θ.hom.as.app T).toNatTrans.app a).down.hom.iso.hom.hom.curve.hom_comp_toBase.symm)
          (by simp) := by
    have h := congrArg (fun u => u.down.hom.iso.hom.hom.curve.hom) hθ
    let u := ((θ.hom.as.app T).toNatTrans.app a).down.hom.iso.hom.hom
    change l' ≫ w = (ψ.fst.down.hom.iso.hom.hom.curve.hom ≫ 𝟙 _) ≫
      (PrestableMap.pullbackMap f.as.unop.left u).curve.hom at h
    rw [Category.comp_id, PrestableMap.pullbackMap_curve,
      PointedPrestableFamily.pullbackMap_hom] at h
    exact h
  have hf := congrArg (· ≫ pullback.fst G.toBase f.as.unop.left) hl
  simp only [Category.assoc] at hf
  dsimp only [pullback.map] at hf
  rw [pullback.lift_fst] at hf
  rw [← Category.assoc (pullback.fst _ _), ← hx, ← Category.assoc, ← Category.assoc, hy]
  simp only [Category.assoc, ← yoneda.map_comp]
  rw [hf]

end HodgeAtoms.Stack
