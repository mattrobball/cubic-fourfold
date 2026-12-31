module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
public import TauCeti.CategoryTheory.Comma.Over

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

open Limits Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
/-- The forward value of a pullback object: the extra section transported through the
natural curve isomorphism from the classifying map and projected to the family curve,
as a morphism to the total curve in the slice. -/
private theorem sliceComparisonCoreVal
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift.{1}
    let point := fun {R S : B} (b : R ⟶ S) =>
      (show (h S).obj ⟨op R⟩ from ULiftHom.objUp ⟨⟨b⟩⟩)
    let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown x)
    let curve := fun {S : B} (ξ : M.obj ⟨op S⟩) => ξ.obj.of.obj.curve
    let C := fun {S : B} (ξ : M.obj ⟨op S⟩) => Over.mk ((curve ξ).toBase ≫ S.hom)
    ∀ (cl : ∀ (S : B), M.obj ⟨op S⟩ → (h S).StrongTrans M)
      (atId : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
        ((cl S ξ).app ⟨op S⟩).toFunctor.obj (point (𝟙 S)) ≅ ξ),
      let P := fun (S : B) (ξ : M.obj ⟨op S⟩) => TauCeti.Stack.twoFiberProduct.{0, 1} (cl S ξ) U.2
      let atPoint := fun {R S : B} (b : R ⟶ S) (ξ : M.obj ⟨op S⟩) =>
        (Cat.Hom.toNatIso ((cl S ξ).naturality b.op.toLoc)).app (point (𝟙 S)) ≪≫
          (M.map b.op.toLoc).toFunctor.mapIso (atId S ξ)
      ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩), ∃ t : R ⟶ C ξ,
        t.left = yoneda.preimage (x.snd.snd.val.section_.hom ≫
            x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
          (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
          pullback.fst (curve ξ).toBase (arrow x.fst).left := by
  intro B M U h point arrow curve C cl atId P atPoint
  have hsec : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩),
      yoneda.preimage (x.snd.snd.val.section_.hom ≫
          x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
        x.snd.fst.obj.of.obj.curve.toBase = 𝟙 R.left := by
    intro S R ξ x
    set extraSection : R.left ⟶ x.snd.fst.obj.of.obj.curve.total :=
      yoneda.preimage (x.snd.snd.val.section_.hom ≫
        x.snd.iso.inv.hom.iso.hom.1.left.hom) with hextra
    show extraSection ≫ x.snd.fst.obj.of.obj.curve.toBase = 𝟙 R.left
    rw [hextra]
    apply yoneda.map_injective
    simp only [yoneda.map_comp, yoneda.map_preimage]
    have hid := congrArg InducedCategory.Hom.hom x.snd.snd.val.id
    have hw := congrArg InducedCategory.Hom.hom x.snd.iso.inv.hom.iso.hom.1.w
    rw [Category.assoc]
    rw [show x.snd.iso.inv.hom.iso.hom.1.left.hom ≫
        yoneda.map x.snd.fst.obj.of.obj.curve.toBase =
        (MarkedCurveSections.familyOf x.snd.snd.obj).space.hom.hom from hw]
    exact hid
  have hcurve : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩),
      (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
        pullback.snd (curve ξ).toBase (arrow x.fst).left =
      x.snd.fst.obj.of.obj.curve.toBase := by
    intro S R ξ x
    exact (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom_comp_toBase
  have hvalBase : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩),
      (yoneda.preimage (x.snd.snd.val.section_.hom ≫
          x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
        (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
        pullback.fst (curve ξ).toBase (arrow x.fst).left) ≫ (curve ξ).toBase =
      (arrow x.fst).left := by
    intro S R ξ x
    calc (yoneda.preimage (x.snd.snd.val.section_.hom ≫
            x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
          (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
          pullback.fst (curve ξ).toBase (arrow x.fst).left) ≫ (curve ξ).toBase
        = yoneda.preimage (x.snd.snd.val.section_.hom ≫
            x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
          (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
          pullback.fst (curve ξ).toBase (arrow x.fst).left ≫ (curve ξ).toBase := by
          simp only [Category.assoc]
      _ = yoneda.preimage (x.snd.snd.val.section_.hom ≫
            x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
          (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
          pullback.snd (curve ξ).toBase (arrow x.fst).left ≫ (arrow x.fst).left := by
          rw [pullback.condition]
      _ = (yoneda.preimage (x.snd.snd.val.section_.hom ≫
            x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
          (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
          pullback.snd (curve ξ).toBase (arrow x.fst).left) ≫ (arrow x.fst).left := by
          simp only [Category.assoc]
      _ = 𝟙 R.left ≫ (arrow x.fst).left := by rw [hcurve, hsec]
      _ = (arrow x.fst).left := Category.id_comp _
  have hOver : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩),
      (yoneda.preimage (x.snd.snd.val.section_.hom ≫
          x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
        (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
        pullback.fst (curve ξ).toBase (arrow x.fst).left) ≫ (C ξ).hom = R.hom := by
    intro S R ξ x
    show (yoneda.preimage (x.snd.snd.val.section_.hom ≫
        x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
      (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
      pullback.fst (curve ξ).toBase (arrow x.fst).left) ≫
      ((curve ξ).toBase ≫ S.hom) = R.hom
    rw [← Category.assoc, hvalBase]
    exact (arrow x.fst).w
  intro S R ξ x
  exact ⟨Over.homMk _ (hOver x), rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Assembly of the forward transformation from a value function with its key properties:
the components are equivalences and the value is the prescribed composite. -/
private theorem sliceComparisonCoreAssembly
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift.{1}
    let point := fun {R S : B} (b : R ⟶ S) =>
      (show (h S).obj ⟨op R⟩ from ULiftHom.objUp ⟨⟨b⟩⟩)
    let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown x)
    let curve := fun {S : B} (ξ : M.obj ⟨op S⟩) => ξ.obj.of.obj.curve
    let C := fun {S : B} (ξ : M.obj ⟨op S⟩) => Over.mk ((curve ξ).toBase ≫ S.hom)
    ∀ (cl : ∀ (S : B), M.obj ⟨op S⟩ → (h S).StrongTrans M)
      (atId : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
        ((cl S ξ).app ⟨op S⟩).toFunctor.obj (point (𝟙 S)) ≅ ξ),
      let P := fun (S : B) (ξ : M.obj ⟨op S⟩) => TauCeti.Stack.twoFiberProduct.{0, 1} (cl S ξ) U.2
      let atPoint := fun {R S : B} (b : R ⟶ S) (ξ : M.obj ⟨op S⟩) =>
        (Cat.Hom.toNatIso ((cl S ξ).naturality b.op.toLoc)).app (point (𝟙 S)) ≪≫
          (M.map b.op.toLoc).toFunctor.mapIso (atId S ξ)
      ∀ (val : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩), R ⟶ C ξ)
        (val_left : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩),
          (val x).left = yoneda.preimage (x.snd.snd.val.section_.hom ≫
              x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
            (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
            pullback.fst (curve ξ).toBase (arrow x.fst).left)
        (arrow_point : ∀ {R S : B} (t : R ⟶ S), arrow (point t) = t)
        (point_arrow : ∀ {R S : B} (a : (h S).obj ⟨op R⟩), point (arrow a) = a)
        (valEqMap : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} {x y : (P S ξ).obj ⟨op R⟩}
          (φ : x ⟶ y), val x = val y)
        (valRestrict : ∀ {S R R' : B} {ξ : M.obj ⟨op S⟩} (g : R' ⟶ R)
          (x : (P S ξ).obj ⟨op R⟩),
          val (((P S ξ).map g.op.toLoc).toFunctor.obj x) = g ≫ val x)
        (hexistsG : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (t : R ⟶ C ξ),
          ∃ x : (P S ξ).obj ⟨op R⟩, val x = t)
        (valEqIso : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} {x y : (P S ξ).obj ⟨op R⟩},
          val x = val y → Nonempty (x ≅ y))
        (homUnique : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} {x y : (P S ξ).obj ⟨op R⟩}
          (φ ψ : x ⟶ y), φ = ψ)
        (hdisc : ∀ (S : B) (X : LocallyDiscrete Bᵒᵖ), IsDiscrete ((h S).obj X)),
        ∃ e : ∀ (S : B) (ξ : M.obj ⟨op S⟩), (P S ξ).StrongTrans (h (C ξ)),
          (∀ (S R : B) (ξ : M.obj ⟨op S⟩),
            ((e S ξ).app ⟨op R⟩).toFunctor.IsEquivalence) ∧
          (∀ (S R : B) (ξ : M.obj ⟨op S⟩) (x : (P S ξ).obj ⟨op R⟩),
            let b := arrow x.fst
            let extraSection := yoneda.preimage (x.snd.snd.val.section_.hom ≫
              x.snd.iso.inv.hom.iso.hom.1.left.hom)
            let k := (x.iso.inv ≫ (atPoint b ξ).hom).down.hom.iso.hom.hom.curve.hom
            (arrow (((e S ξ).app ⟨op R⟩).toFunctor.obj x)).left =
              extraSection ≫ k ≫ pullback.fst (curve ξ).toBase b.left) := by
  intro B M U h point arrow curve C cl atId P atPoint val val_left arrow_point
    point_arrow valEqMap valRestrict hexistsG valEqIso homUnique hdisc
  let E : ∀ (S : B) (ξ : M.obj ⟨op S⟩) (X : LocallyDiscrete Bᵒᵖ),
      (P S ξ).obj X ⥤ (h (C ξ)).obj X :=
    fun S ξ X =>
      { obj := fun x => ULiftHom.objUp ⟨⟨val x⟩⟩
        map := fun φ => eqToHom (congrArg point (valEqMap φ))
        map_id := fun x => by
          haveI := hdisc (C ξ) X
          exact Subsingleton.elim _ _
        map_comp := fun φ ψ => by
          haveI := hdisc (C ξ) X
          exact Subsingleton.elim _ _ }
  let e : ∀ (S : B) (ξ : M.obj ⟨op S⟩), (P S ξ).StrongTrans (h (C ξ)) :=
    fun S ξ =>
      { app := fun X => (E S ξ X).toCatHom
        naturality := fun {X Y} g => Cat.Hom.isoMk (NatIso.ofComponents
          (fun x => eqToIso (congrArg point (valRestrict g.as.unop x))) (fun φ => by
            haveI := hdisc (C ξ) Y
            exact Subsingleton.elim _ _))
        naturality_naturality := by
          intro a b f g η
          obtain rfl := LocallyDiscrete.eq_of_hom η
          obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
          rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
          exact Bicategory.id_whiskerRight_comp_eq_comp_whiskerLeft_id _ _ _ _ _
        naturality_id := by
          intro X
          ext x
          haveI := hdisc (C ξ) X
          exact Subsingleton.elim _ _
        naturality_comp := by
          intro X Y Z g₁ g₂
          ext x
          haveI := hdisc (C ξ) X
          exact Subsingleton.elim _ _ }
  have hequiv : ∀ (S R : B) (ξ : M.obj ⟨op S⟩),
      ((e S ξ).app ⟨op R⟩).toFunctor.IsEquivalence := by
    intro S R ξ
    haveI := hdisc (C ξ) ⟨op R⟩
    haveI hess : ((e S ξ).app ⟨op R⟩).toFunctor.EssSurj := by
      constructor
      intro tObj
      obtain ⟨x, hx⟩ := hexistsG (arrow tObj)
      exact ⟨x, ⟨eqToIso (by
        show point (val x) = tObj
        rw [hx]
        exact point_arrow tObj)⟩⟩
    haveI hfull : ((e S ξ).app ⟨op R⟩).toFunctor.Full := by
      constructor
      intro x y ψ
      have hobj : point (val x) = point (val y) := IsDiscrete.eq_of_hom ψ
      have hval : val x = val y := by
        have h1 := congrArg arrow hobj
        rwa [arrow_point, arrow_point] at h1
      obtain ⟨i⟩ := valEqIso hval
      exact ⟨i.hom, Subsingleton.elim _ _⟩
    haveI hfaith : ((e S ξ).app ⟨op R⟩).toFunctor.Faithful := by
      constructor
      intro x y φ ψ _
      exact homUnique φ ψ
    exact {}
  refine ⟨e, hequiv, ?_⟩
  intro S R ξ x
  show (val x).left = yoneda.preimage (x.snd.snd.val.section_.hom ≫
      x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
    (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
    pullback.fst (curve ξ).toBase (arrow x.fst).left
  rw [val_left]

set_option backward.isDefEq.respectTransparency false in
/-- Uniqueness of morphisms between objects of the 2-pullback of a normalized classifying
map and the tautological curve: the first projection is forced by discreteness of the
representable, the second projection by pullback compatibility through the faithful
forgetful functor of the universal curve. -/
private theorem sliceComparisonCoreHomUnique
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift.{1}
    let point := fun {R S : B} (b : R ⟶ S) =>
      (show (h S).obj ⟨op R⟩ from ULiftHom.objUp ⟨⟨b⟩⟩)
    let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown x)
    let curve := fun {S : B} (ξ : M.obj ⟨op S⟩) => ξ.obj.of.obj.curve
    let C := fun {S : B} (ξ : M.obj ⟨op S⟩) => Over.mk ((curve ξ).toBase ≫ S.hom)
    ∀ (cl : ∀ (S : B), M.obj ⟨op S⟩ → (h S).StrongTrans M)
      (atId : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
        ((cl S ξ).app ⟨op S⟩).toFunctor.obj (point (𝟙 S)) ≅ ξ),
      let P := fun (S : B) (ξ : M.obj ⟨op S⟩) => TauCeti.Stack.twoFiberProduct.{0, 1} (cl S ξ) U.2
      let atPoint := fun {R S : B} (b : R ⟶ S) (ξ : M.obj ⟨op S⟩) =>
        (Cat.Hom.toNatIso ((cl S ξ).naturality b.op.toLoc)).app (point (𝟙 S)) ≪≫
          (M.map b.op.toLoc).toFunctor.mapIso (atId S ξ)
      ∀ {S R : B} {ξ : M.obj ⟨op S⟩} {x y : (P S ξ).obj ⟨op R⟩} (φ ψ : x ⟶ y), φ = ψ := by
  intro B M U h point arrow curve C cl atId P atPoint
  have hdisc : ∀ (S : B) (X : LocallyDiscrete Bᵒᵖ), IsDiscrete ((h S).obj X) := by
    intro S X
    exact { subsingleton := fun A B => ⟨fun f g => ULift.ext (Subsingleton.elim f.down g.down)⟩
            eq_of_hom := fun f => IsDiscrete.eq_of_hom
              (C := ↑((CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).obj X)) f.down }
  intro S R ξ x y φ ψ
  haveI := hdisc S ⟨op R⟩
  have hfst : φ.fst = ψ.fst := Subsingleton.elim _ _
  have hdefU : ((U.2).app ⟨op R⟩).toFunctor.map φ.snd = φ.snd.fst := rfl
  have hdefUψ : ((U.2).app ⟨op R⟩).toFunctor.map ψ.snd = ψ.snd.fst := rfl
  have hfstsnd : φ.snd.fst = ψ.snd.fst := by
    have hwψ := ψ.w
    rw [← hfst] at hwψ
    have hmap := (cancel_epi x.iso.hom).mp (φ.w.symm.trans hwψ)
    rw [hdefU, hdefUψ] at hmap
    exact hmap
  have hpimap : ((Pseudofunctor.StrongTrans.vcomp
        (liftStrongTrans ((universalPrestableCurve n).projectionOver (Spec (.of ℂ))))
        (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))).app ⟨op R⟩).toFunctor.map
        φ.snd.snd =
      ((Pseudofunctor.StrongTrans.vcomp
        (liftStrongTrans ((universalPrestableCurve n).projectionOver (Spec (.of ℂ))))
        (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))).app ⟨op R⟩).toFunctor.map
        ψ.snd.snd := by
    have hwψ := ψ.snd.w
    rw [← hfstsnd] at hwψ
    exact (cancel_epi x.snd.iso.hom).mp (φ.snd.w.symm.trans hwψ)
  have hpiφ : ((Pseudofunctor.StrongTrans.vcomp
        (liftStrongTrans ((universalPrestableCurve n).projectionOver (Spec (.of ℂ))))
        (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))).app ⟨op R⟩).toFunctor.map
        φ.snd.snd =
      (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
        ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.obj ⟨op R⟩))).map
        φ.snd.snd.down.hom := rfl
  have hpiψ : ((Pseudofunctor.StrongTrans.vcomp
        (liftStrongTrans ((universalPrestableCurve n).projectionOver (Spec (.of ℂ))))
        (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))).app ⟨op R⟩).toFunctor.map
        ψ.snd.snd =
      (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
        ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.obj ⟨op R⟩))).map
        ψ.snd.snd.down.hom := rfl
  have hdownhom : φ.snd.snd.down.hom = ψ.snd.snd.down.hom := by
    have hpimap' : (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
          ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.obj ⟨op R⟩))).map
          φ.snd.snd.down.hom =
        (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
          ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.obj ⟨op R⟩))).map
          ψ.snd.snd.down.hom := by
      rw [← hpiφ, ← hpiψ]
      exact hpimap
    exact (ShrinkHoms.equivalence _).fullyFaithfulInverse.map_injective hpimap'
  have hdown : φ.snd.snd.down = ψ.snd.snd.down := Functor.Elements.hom_ext hdownhom
  apply CategoricalPullback.hom_ext
  · exact hfst
  · apply CategoricalPullback.hom_ext
    · exact hfstsnd
    · exact ULift.ext hdown


set_option backward.isDefEq.respectTransparency false in
/-- The forward value of a pullback object is unchanged along a morphism of pullback
objects: the first component is forced equal by discreteness, the extra section is
transported by the second component through the forgetful morphism, and the curve
component is transported through the morphism of stable-map families. -/
private theorem sliceComparisonCoreValEqMap
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift.{1}
    let point := fun {R S : B} (b : R ⟶ S) =>
      (show (h S).obj ⟨op R⟩ from ULiftHom.objUp ⟨⟨b⟩⟩)
    let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown x)
    let curve := fun {S : B} (ξ : M.obj ⟨op S⟩) => ξ.obj.of.obj.curve
    let C := fun {S : B} (ξ : M.obj ⟨op S⟩) => Over.mk ((curve ξ).toBase ≫ S.hom)
    ∀ (cl : ∀ (S : B), M.obj ⟨op S⟩ → (h S).StrongTrans M)
      (atId : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
        ((cl S ξ).app ⟨op S⟩).toFunctor.obj (point (𝟙 S)) ≅ ξ),
      let P := fun (S : B) (ξ : M.obj ⟨op S⟩) => TauCeti.Stack.twoFiberProduct.{0, 1} (cl S ξ) U.2
      let atPoint := fun {R S : B} (b : R ⟶ S) (ξ : M.obj ⟨op S⟩) =>
        (Cat.Hom.toNatIso ((cl S ξ).naturality b.op.toLoc)).app (point (𝟙 S)) ≪≫
          (M.map b.op.toLoc).toFunctor.mapIso (atId S ξ)
      ∀ (val : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩), R ⟶ C ξ)
        (val_left : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩),
          (val x).left = yoneda.preimage (x.snd.snd.val.section_.hom ≫
              x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
            (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
            pullback.fst (curve ξ).toBase (arrow x.fst).left),
        ∀ {S R : B} {ξ : M.obj ⟨op S⟩} {x y : (P S ξ).obj ⟨op R⟩} (φ : x ⟶ y),
          val x = val y := by
  intro B M U h point arrow curve C cl atId P atPoint val val_left
  intro S R ξ x y φ
  haveI : IsDiscrete ((h S).obj ⟨op R⟩) :=
    { subsingleton := fun A Bg => ⟨fun f g => ULift.ext (Subsingleton.elim f.down g.down)⟩
      eq_of_hom := fun f => IsDiscrete.eq_of_hom
        (C := ↑((CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).obj ⟨op R⟩)) f.down }
  obtain ⟨xf, xs, xiso⟩ := x
  obtain ⟨yf, ys, yiso⟩ := y
  obtain rfl : xf = yf := IsDiscrete.eq_of_hom φ.fst
  have hφfst : φ.fst = 𝟙 xf := Subsingleton.elim _ _
  have hU2map : ((U.2).app ⟨op R⟩).toFunctor.map φ.snd = φ.snd.fst := rfl
  have hφw : yiso.hom = xiso.hom ≫ φ.snd.fst := by
    have hw := φ.w
    rw [hφfst, hU2map] at hw
    simpa using hw
  have hψinv : φ.snd.fst ≫ yiso.inv = xiso.inv := by
    apply (cancel_epi xiso.hom).mp
    calc xiso.hom ≫ (φ.snd.fst ≫ yiso.inv)
        = yiso.hom ≫ yiso.inv := by rw [← Category.assoc, ← hφw]
      _ = 𝟙 _ := yiso.hom_inv_id
      _ = xiso.hom ≫ xiso.inv := xiso.hom_inv_id.symm
  have hcompcurve : ∀ {A Bg Cobj : M.obj ⟨op R⟩} (f : A ⟶ Bg) (g : Bg ⟶ Cobj),
      (f ≫ g).down.hom.iso.hom.hom.curve.hom =
        f.down.hom.iso.hom.hom.curve.hom ≫ g.down.hom.iso.hom.hom.curve.hom :=
    fun f g => rfl
  have hk : (xiso.inv ≫ (atPoint (arrow xf) ξ).hom).down.hom.iso.hom.hom.curve.hom =
      φ.snd.fst.down.hom.iso.hom.hom.curve.hom ≫
        (yiso.inv ≫ (atPoint (arrow xf) ξ).hom).down.hom.iso.hom.hom.curve.hom := by
    rw [← hcompcurve φ.snd.fst (yiso.inv ≫ (atPoint (arrow xf) ξ).hom),
      ← Category.assoc, hψinv]
  have hψcurve : (((degreeForgetfulMorphism Y n β).app ⟨op R⟩).toFunctor.map
        φ.snd.fst).hom.iso.hom.1.left.hom =
      yoneda.map φ.snd.fst.down.hom.iso.hom.hom.curve.hom := rfl
  have hwcurve := congrArg (fun f => f.hom.iso.hom.1.left.hom) φ.snd.w
  have hwcurve' : (((degreeForgetfulMorphism Y n β).app ⟨op R⟩).toFunctor.map
        φ.snd.fst).hom.iso.hom.1.left.hom ≫
        ys.iso.hom.hom.iso.hom.1.left.hom =
      xs.iso.hom.hom.iso.hom.1.left.hom ≫
        (MarkedCurveSections.familyHom φ.snd.snd.down.hom).left.hom := hwcurve
  have hJy' : ys.iso.hom.hom.iso.hom.1.left.hom ≫
        ys.iso.inv.hom.iso.hom.1.left.hom = 𝟙 _ :=
    congrArg (fun f => f.hom.iso.hom.1.left.hom) ys.iso.hom_inv_id
  have hJx' : xs.iso.inv.hom.iso.hom.1.left.hom ≫
        xs.iso.hom.hom.iso.hom.1.left.hom = 𝟙 _ :=
    congrArg (fun f => f.hom.iso.hom.1.left.hom) xs.iso.inv_hom_id
  have hsy : xs.snd.val.section_.hom ≫
        (MarkedCurveSections.familyHom φ.snd.snd.down.hom).left.hom =
      ys.snd.val.section_.hom :=
    congrArg (fun s => s.section_.hom) φ.snd.snd.down.map_val
  have hkey : xs.iso.inv.hom.iso.hom.1.left.hom ≫
        (((degreeForgetfulMorphism Y n β).app ⟨op R⟩).toFunctor.map
          φ.snd.fst).hom.iso.hom.1.left.hom =
      (MarkedCurveSections.familyHom φ.snd.snd.down.hom).left.hom ≫
        ys.iso.inv.hom.iso.hom.1.left.hom := by
    calc xs.iso.inv.hom.iso.hom.1.left.hom ≫
          (((degreeForgetfulMorphism Y n β).app ⟨op R⟩).toFunctor.map
            φ.snd.fst).hom.iso.hom.1.left.hom
        = xs.iso.inv.hom.iso.hom.1.left.hom ≫
            ((((degreeForgetfulMorphism Y n β).app ⟨op R⟩).toFunctor.map
              φ.snd.fst).hom.iso.hom.1.left.hom ≫
              ys.iso.hom.hom.iso.hom.1.left.hom) ≫
            ys.iso.inv.hom.iso.hom.1.left.hom := by
          rw [Category.assoc, hJy', Category.comp_id]
      _ = xs.iso.inv.hom.iso.hom.1.left.hom ≫
            (xs.iso.hom.hom.iso.hom.1.left.hom ≫
              (MarkedCurveSections.familyHom φ.snd.snd.down.hom).left.hom) ≫
            ys.iso.inv.hom.iso.hom.1.left.hom := by rw [hwcurve']
      _ = (MarkedCurveSections.familyHom φ.snd.snd.down.hom).left.hom ≫
            ys.iso.inv.hom.iso.hom.1.left.hom := by
          simp only [Category.assoc]
          rw [← Category.assoc, hJx', Category.id_comp]
  have hextra : ys.snd.val.section_.hom ≫ ys.iso.inv.hom.iso.hom.1.left.hom =
      (xs.snd.val.section_.hom ≫ xs.iso.inv.hom.iso.hom.1.left.hom) ≫
        yoneda.map φ.snd.fst.down.hom.iso.hom.hom.curve.hom := by
    rw [← hsy, Category.assoc, ← hkey, ← Category.assoc, hψcurve]
  have hextra' : yoneda.preimage (ys.snd.val.section_.hom ≫
        ys.iso.inv.hom.iso.hom.1.left.hom) =
      yoneda.preimage (xs.snd.val.section_.hom ≫
        xs.iso.inv.hom.iso.hom.1.left.hom) ≫
        φ.snd.fst.down.hom.iso.hom.hom.curve.hom := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, yoneda.map_preimage]
    exact hextra
  apply Over.OverMorphism.ext
  rw [val_left, val_left]
  show (yoneda.preimage (xs.snd.val.section_.hom ≫
        xs.iso.inv.hom.iso.hom.1.left.hom) ≫
        (xiso.inv ≫ (atPoint (arrow xf) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
        pullback.fst (curve ξ).toBase (arrow xf).left) =
      (yoneda.preimage (ys.snd.val.section_.hom ≫
        ys.iso.inv.hom.iso.hom.1.left.hom) ≫
        (yiso.inv ≫ (atPoint (arrow xf) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
        pullback.fst (curve ξ).toBase (arrow xf).left)
  rw [hextra', hk]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Lifting a point of the family curve to the 2-pullback: every morphism from a test scheme
to the total curve of `ξ` is the value of some pullback object, built from the family pulled
back along the classifying morphism determined by the point and the section given by the
point itself. -/
private theorem sliceComparisonCoreExistsG
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift.{1}
    let point := fun {R S : B} (b : R ⟶ S) =>
      (show (h S).obj ⟨op R⟩ from ULiftHom.objUp ⟨⟨b⟩⟩)
    let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown x)
    let curve := fun {S : B} (ξ : M.obj ⟨op S⟩) => ξ.obj.of.obj.curve
    let C := fun {S : B} (ξ : M.obj ⟨op S⟩) => Over.mk ((curve ξ).toBase ≫ S.hom)
    ∀ (cl : ∀ (S : B), M.obj ⟨op S⟩ → (h S).StrongTrans M)
      (atId : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
        ((cl S ξ).app ⟨op S⟩).toFunctor.obj (point (𝟙 S)) ≅ ξ),
      let P := fun (S : B) (ξ : M.obj ⟨op S⟩) => TauCeti.Stack.twoFiberProduct.{0, 1} (cl S ξ) U.2
      let atPoint := fun {R S : B} (b : R ⟶ S) (ξ : M.obj ⟨op S⟩) =>
        (Cat.Hom.toNatIso ((cl S ξ).naturality b.op.toLoc)).app (point (𝟙 S)) ≪≫
          (M.map b.op.toLoc).toFunctor.mapIso (atId S ξ)
      ∀ (val : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩), R ⟶ C ξ)
        (val_left : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩),
          (val x).left = yoneda.preimage (x.snd.snd.val.section_.hom ≫
              x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
            (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
            pullback.fst (curve ξ).toBase (arrow x.fst).left),
        ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (t : R ⟶ C ξ),
          ∃ x : (P S ξ).obj ⟨op R⟩, val x = t := by
  intro B M U h point arrow curve C cl atId P atPoint val val_left
  intro S R ξ t
  let b : R ⟶ S := Over.homMk (t.left ≫ (curve ξ).toBase) (by
    show (t.left ≫ (curve ξ).toBase) ≫ S.hom = R.hom
    rw [Category.assoc]
    show t.left ≫ ((curve ξ).toBase ≫ S.hom) = R.hom
    exact t.w)
  have hbleft : b.left = t.left ≫ (curve ξ).toBase := rfl
  let ξb : M.obj ⟨op R⟩ := (M.map b.op.toLoc).toFunctor.obj ξ
  let secScheme : R.left ⟶ pullback (curve ξ).toBase b.left :=
    pullback.lift t.left (𝟙 R.left) (by rw [hbleft, Category.id_comp])
  have hsecsnd : secScheme ≫ pullback.snd (curve ξ).toBase b.left = 𝟙 R.left :=
    pullback.lift_snd _ _ _
  let qT := ((degreeForgetfulMorphism Y n β).app ⟨op R⟩).toFunctor
  let shr := ShrinkHoms.functor.{0}
    ((markedCurveFamilies.{0} n).obj ⟨op R.left⟩)
  let Xsmall : MarkedCurveSections.Family n R.left := shr.obj (qT.obj ξb)
  have hfamHom : (MarkedCurveSections.familyOf Xsmall).space.hom =
      AlgSpace.ofScheme.map (pullback.snd (curve ξ).toBase b.left) := rfl
  let sec : (MarkedCurveSections.sections n R.left).obj Xsmall :=
    { section_ := AlgSpace.ofScheme.map secScheme
      id := by
        rw [hfamHom, ← AlgSpace.ofScheme.map_comp, hsecsnd,
          AlgSpace.ofScheme.map_id] }
  let piElem : MarkedCurveSections.Curve n R.left :=
    Functor.elementsMk _ Xsmall sec
  let y : (U.1).obj ⟨op R⟩ :=
    ⟨ξb, ULiftHom.up.{1, 1, 1}.obj piElem, Iso.refl _⟩
  let x : (P S ξ).obj ⟨op R⟩ := ⟨point b, y, atPoint b ξ⟩
  have hk : (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom =
      𝟙 (pullback (curve ξ).toBase b.left) := by
    show ((atPoint b ξ).inv ≫ (atPoint b ξ).hom).down.hom.iso.hom.hom.curve.hom = _
    rw [Iso.inv_hom_id]
    rfl
  have hextra : yoneda.preimage (x.snd.snd.val.section_.hom ≫
        x.snd.iso.inv.hom.iso.hom.1.left.hom) = secScheme := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, yoneda.map_preimage]
    show (AlgSpace.ofScheme.map secScheme).hom ≫ 𝟙 _ = yoneda.map secScheme
    rw [AlgSpace.ofScheme_map_hom, Category.comp_id]
  refine ⟨x, ?_⟩
  apply Over.OverMorphism.ext
  rw [val_left, hextra, hk]
  show secScheme ≫ 𝟙 (pullback (curve ξ).toBase b.left) ≫
      pullback.fst (curve ξ).toBase b.left = t.left
  rw [Category.id_comp]
  exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the forward value along a morphism of test schemes: the value at the
restricted pullback object is the composite of the test morphism with the original value.
On underlying scheme morphisms this separates the extra section, whose first projection
from the pulled-back family curve is the original extra section precomposed with the test
morphism, from the curve comparison, whose first projection is transported along the
restriction by the naturality of the classifying map. -/
private theorem sliceComparisonCoreValRestrict
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift.{1}
    let point := fun {R S : B} (b : R ⟶ S) =>
      (show (h S).obj ⟨op R⟩ from ULiftHom.objUp ⟨⟨b⟩⟩)
    let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown x)
    let curve := fun {S : B} (ξ : M.obj ⟨op S⟩) => ξ.obj.of.obj.curve
    let C := fun {S : B} (ξ : M.obj ⟨op S⟩) => Over.mk ((curve ξ).toBase ≫ S.hom)
    ∀ (cl : ∀ (S : B), M.obj ⟨op S⟩ → (h S).StrongTrans M)
      (atId : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
        ((cl S ξ).app ⟨op S⟩).toFunctor.obj (point (𝟙 S)) ≅ ξ),
      let P := fun (S : B) (ξ : M.obj ⟨op S⟩) => TauCeti.Stack.twoFiberProduct.{0, 1} (cl S ξ) U.2
      let atPoint := fun {R S : B} (b : R ⟶ S) (ξ : M.obj ⟨op S⟩) =>
        (Cat.Hom.toNatIso ((cl S ξ).naturality b.op.toLoc)).app (point (𝟙 S)) ≪≫
          (M.map b.op.toLoc).toFunctor.mapIso (atId S ξ)
      ∀ (val : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩), R ⟶ C ξ)
        (val_left : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩),
          (val x).left = yoneda.preimage (x.snd.snd.val.section_.hom ≫
              x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
            (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
            pullback.fst (curve ξ).toBase (arrow x.fst).left),
        ∀ {S R R' : B} {ξ : M.obj ⟨op S⟩} (g : R' ⟶ R) (x : (P S ξ).obj ⟨op R⟩),
          val (((P S ξ).map g.op.toLoc).toFunctor.obj x) = g ≫ val x := by
  intro B M U h point arrow curve C cl atId P atPoint val val_left
  intro S R R' ξ g x
  set x' := ((P S ξ).map g.op.toLoc).toFunctor.obj x with hx'def
  have p_fst : x'.fst = ((h S).map g.op.toLoc).toFunctor.obj x.fst := rfl
  have p_sndfst : x'.snd.fst = ((M.map g.op.toLoc).toFunctor.obj x.snd.fst) := rfl
  have p_snd : x'.snd = ((U.1).map g.op.toLoc).toFunctor.obj x.snd := by
    exact TauCeti.Stack.twoFiberProduct.map_obj_snd' _ _ _ _
  have p_iso : x'.iso = TauCeti.Stack.twoFiberProduct.mapIso.{0, 1} (cl S ξ) U.2 g.op x := by
    exact TauCeti.Stack.twoFiberProduct.map_obj_iso' _ _ _ _
  have p_sndiso : x'.snd.iso = TauCeti.Stack.twoFiberProduct.mapIso.{0, 1}
      (degreeForgetfulMorphism Y n β)
      (Pseudofunctor.StrongTrans.vcomp
        (liftStrongTrans ((universalPrestableCurve n).projectionOver (Spec (.of ℂ))))
        (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))) g.op x.snd := by
    have hshow : (((U.1).map g.op.toLoc).toFunctor.obj x.snd).iso =
        TauCeti.Stack.twoFiberProduct.mapIso.{0, 1} (degreeForgetfulMorphism Y n β)
          (Pseudofunctor.StrongTrans.vcomp
            (liftStrongTrans ((universalPrestableCurve n).projectionOver (Spec (.of ℂ))))
            (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))) g.op x.snd :=
      TauCeti.Stack.twoFiberProduct.map_obj_iso' _ _ _ _
    exact hshow
  have p_arrow : arrow x'.fst = g ≫ arrow x.fst := by
    rw [p_fst]
    first
      | (apply Over.OverMorphism.ext; rfl)
      | rfl
  have p_U2nat : (Cat.Hom.toNatIso (U.2.naturality g.op.toLoc)).app x.snd = Iso.refl _ := rfl
  have point_arrow : ∀ {R S : B} (a : (h S).obj ⟨op R⟩), point (arrow a) = a := by
    intro R S a
    obtain ⟨⟨a'⟩⟩ := a
    rfl
  have arrow_point : ∀ {R S : B} (t : R ⟶ S), arrow (point t) = t := by
    intro R S t
    first
      | rfl
      | exact ULiftHom.objDown_objUp _
      | simp [pt]
  have harrow0 : arrow (((h S).map (arrow x.fst).op.toLoc).toFunctor.obj (point (𝟙 S))) =
      arrow x.fst := by
    apply Over.OverMorphism.ext
    first
      | rfl
      | simp [arrow_point]
  have hpt : ((h S).map (arrow x.fst).op.toLoc).toFunctor.obj (point (𝟙 S)) = x.fst := by
    rw [← point_arrow (((h S).map (arrow x.fst).op.toLoc).toFunctor.obj (point (𝟙 S))),
      harrow0, point_arrow]
  have hfg : (arrow x.fst).op.toLoc ≫ g.op.toLoc = (arrow x'.fst).op.toLoc :=
    congrArg (fun t => t.op.toLoc) p_arrow.symm
  have hatPoint : ∀ {R S : B} (t : R ⟶ S) (ξ : M.obj ⟨op S⟩), (atPoint t ξ).hom =
      ((Cat.Hom.toNatIso ((cl S ξ).naturality t.op.toLoc)).app (point (𝟙 S))).hom ≫
        ((M.map t.op.toLoc).toFunctor.map (atId S ξ).hom) :=
    fun t ξ => rfl
  have p_phi : (x'.iso.inv ≫ (atPoint (arrow x'.fst) ξ).hom) =
      ((M.map g.op.toLoc).toFunctor.map (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom)) ≫
        ((Cat.Hom.toNatIso (M.mapComp (arrow x.fst).op.toLoc g.op.toLoc)).symm.app ξ).hom := by
    rw [p_iso]
    simp only [hatPoint, TauCeti.Stack.twoFiberProduct.mapIso, Iso.trans_inv, Iso.symm_inv,
      Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_inv,
      Functor.mapIso_hom, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, p_U2nat, Iso.refl_hom,
      Category.id_comp, CategoryTheory.Functor.map_comp, Category.assoc,
      Pseudofunctor.StrongTrans.naturality_comp'_hom_app (cl S ξ) (arrow x.fst).op.toLoc
        g.op.toLoc (arrow x'.fst).op.toLoc hfg,
      Pseudofunctor.StrongTrans.naturality_comp'_inv_app (cl S ξ) (arrow x.fst).op.toLoc
        g.op.toLoc (arrow x'.fst).op.toLoc hfg,
      Pseudofunctor.mapComp'_eq_mapComp]
    have h1x : ((cl S ξ).naturality g.op.toLoc).inv.toNatTrans.app x.fst ≫
        ((cl S ξ).naturality g.op.toLoc).hom.toNatTrans.app x.fst = 𝟙 _ :=
      (Cat.Hom.toNatIso ((cl S ξ).naturality g.op.toLoc)).inv_hom_id_app x.fst
    have hmid : ((cl S ξ).naturality g.op.toLoc).inv.toNatTrans.app x.fst ≫
        ((cl S ξ).naturality g.op.toLoc).hom.toNatTrans.app
          (((h S).map (arrow x.fst).op.toLoc).toFunctor.obj (point (𝟙 S))) = 𝟙 _ :=
      h1x
    have hm : ((cl S ξ).app ⟨op R'⟩).toFunctor.map
        (((h S).mapComp' (arrow x.fst).op.toLoc g.op.toLoc (arrow x'.fst).op.toLoc
          hfg).hom.toNatTrans.app (point (𝟙 S))) = 𝟙 _ := by
      have hm1 : (((h S).mapComp' (arrow x.fst).op.toLoc g.op.toLoc (arrow x'.fst).op.toLoc
          hfg).hom.toNatTrans.app (point (𝟙 S))) = 𝟙 _ := by
        first
          | exact Subsingleton.elim _ _
          | rfl
          | simp
      rw [hm1]
      exact CategoryTheory.Functor.map_id _ _
    have hhom_inv : (M.mapComp' (arrow x.fst).op.toLoc g.op.toLoc (arrow x'.fst).op.toLoc
          hfg).hom.toNatTrans.app ξ ≫
        (M.mapComp (arrow x.fst).op.toLoc g.op.toLoc).inv.toNatTrans.app ξ = 𝟙 _ :=
      (Cat.Hom.toNatIso (M.mapComp (arrow x.fst).op.toLoc g.op.toLoc)).hom_inv_id_app ξ
    have htail : (M.mapComp' (arrow x.fst).op.toLoc g.op.toLoc (arrow x'.fst).op.toLoc
          hfg).inv.toNatTrans.app (((cl S ξ).app ⟨op S⟩).toFunctor.obj (point (𝟙 S))) ≫
        ((M.map (arrow x'.fst).op.toLoc).toFunctor.map (atId S ξ).hom) =
      ((M.map g.op.toLoc).toFunctor.map
          ((M.map (arrow x.fst).op.toLoc).toFunctor.map (atId S ξ).hom)) ≫
        (M.mapComp (arrow x.fst).op.toLoc g.op.toLoc).inv.toNatTrans.app ξ := by
      calc (M.mapComp' (arrow x.fst).op.toLoc g.op.toLoc (arrow x'.fst).op.toLoc
              hfg).inv.toNatTrans.app (((cl S ξ).app ⟨op S⟩).toFunctor.obj (point (𝟙 S))) ≫
            ((M.map (arrow x'.fst).op.toLoc).toFunctor.map (atId S ξ).hom)
          = (M.mapComp' (arrow x.fst).op.toLoc g.op.toLoc (arrow x'.fst).op.toLoc
              hfg).inv.toNatTrans.app (((cl S ξ).app ⟨op S⟩).toFunctor.obj (point (𝟙 S))) ≫
              ((M.map ((arrow x.fst).op.toLoc ≫ g.op.toLoc)).toFunctor.map (atId S ξ).hom) :=
            rfl
        _ = (M.mapComp' (arrow x.fst).op.toLoc g.op.toLoc (arrow x'.fst).op.toLoc
              hfg).inv.toNatTrans.app (((cl S ξ).app ⟨op S⟩).toFunctor.obj (point (𝟙 S))) ≫
              ((M.map ((arrow x.fst).op.toLoc ≫ g.op.toLoc)).toFunctor.map (atId S ξ).hom) ≫
              (M.mapComp' (arrow x.fst).op.toLoc g.op.toLoc (arrow x'.fst).op.toLoc
                hfg).hom.toNatTrans.app ξ ≫
              (M.mapComp (arrow x.fst).op.toLoc g.op.toLoc).inv.toNatTrans.app ξ := by
            rw [← Category.assoc, hhom_inv]
            exact (Category.comp_id _).symm
        _ = ((M.map g.op.toLoc).toFunctor.map
              ((M.map (arrow x.fst).op.toLoc).toFunctor.map (atId S ξ).hom)) ≫
              (M.mapComp (arrow x.fst).op.toLoc g.op.toLoc).inv.toNatTrans.app ξ :=
            Pseudofunctor.mapComp'_naturality_1_assoc M (arrow x.fst).op.toLoc g.op.toLoc
              (arrow x'.fst).op.toLoc hfg (atId S ξ).hom
              ((M.mapComp (arrow x.fst).op.toLoc g.op.toLoc).inv.toNatTrans.app ξ)
    rw [hm, htail]
    simp only [← Category.assoc]
    erw [Category.id_comp, Category.comp_id]
    rw [Category.assoc ((M.map g.op.toLoc).toFunctor.map x.iso.inv)
      (((cl S ξ).naturality g.op.toLoc).inv.toNatTrans.app x.fst)
      (((cl S ξ).naturality g.op.toLoc).hom.toNatTrans.app
        (((h S).map (arrow x.fst).op.toLoc).toFunctor.obj (point (𝟙 S))))]
    rw [hmid]
    erw [Category.comp_id]
  have hb'left : (arrow x'.fst).left = g.left ≫ (arrow x.fst).left :=
    congrArg Over.Hom.left p_arrow
  have hkeyA : yoneda.preimage (x'.snd.snd.val.section_.hom ≫
          x'.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
        pullback.fst x.snd.fst.obj.of.obj.curve.toBase g.left =
      g.left ≫ yoneda.preimage (x.snd.snd.val.section_.hom ≫
          x.snd.iso.inv.hom.iso.hom.1.left.hom) := by
    have hB1 : x'.snd.iso.inv.hom.iso.hom.1.left.hom ≫
          yoneda.map (pullback.fst x.snd.fst.obj.of.obj.curve.toBase g.left) =
        pullback.fst (MarkedCurveSections.familyOf x.snd.snd.obj).space.hom.hom
          (yoneda.map g.left) ≫ x.snd.iso.inv.hom.iso.hom.1.left.hom := by
      have p_leftcomp : ∀ {A Bg Cobj : ↑((markedCurveFamilies.{0} n).obj ⟨op R'.left⟩)}
          (f : A ⟶ Bg) (g : Bg ⟶ Cobj),
          ((f ≫ g).hom.iso.hom.1).left.hom =
            f.hom.iso.hom.1.left.hom ≫ g.hom.iso.hom.1.left.hom :=
        fun f g => rfl
      rw [p_sndiso]
      simp only [TauCeti.Stack.twoFiberProduct.mapIso, Iso.symm_inv, Iso.trans_inv,
        Iso.symm_hom, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom,
        Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom, Iso.app_inv, Iso.app_hom,
        CategoryTheory.Functor.map_comp, yoneda.map_comp, Category.assoc, p_leftcomp]
      have hB : ((((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
              (markedCurveFamilies n)).map g.op.toLoc).toFunctor.map
            x.snd.iso.inv).hom.iso.hom.1.left.hom =
          pullback.map (MarkedCurveSections.familyOf x.snd.snd.obj).space.hom.hom
            (yoneda.map g.left) (yoneda.map x.snd.fst.obj.of.obj.curve.toBase)
            (yoneda.map g.left)
            x.snd.iso.inv.hom.iso.hom.1.left.hom (𝟙 _) (𝟙 _)
            (by rw [Category.comp_id]
                exact (congrArg InducedCategory.Hom.hom
                  x.snd.iso.inv.hom.iso.hom.1.w).symm)
            (by simp) := by rfl
      have hC : (((degreeForgetfulMorphism Y n β).naturality
              g.op.toLoc).inv.toNatTrans.app x.snd.fst).hom.iso.hom.1.left.hom ≫
            yoneda.map (pullback.fst x.snd.fst.obj.of.obj.curve.toBase g.left) =
          pullback.fst (yoneda.map x.snd.fst.obj.of.obj.curve.toBase) (yoneda.map g.left) := by
        have hC0 : (((degreeForgetfulMorphism Y n β).naturality
              g.op.toLoc).inv.toNatTrans.app x.snd.fst).hom.iso.hom.1.left.hom =
            (PreservesPullback.iso yoneda x.snd.fst.obj.of.obj.curve.toBase
              g.left).inv := by
          first
            | rfl
            | simp only [degreeForgetfulMorphism, forgetfulMorphismOn,
                MarkedCurveFamily.ofPointedPullbackIso, NatIso.ofComponents_inv_app,
                Iso.symm_hom, ObjectProperty.isoMk_inv, PrestableMap.isoMk_inv_curve]
        rw [hC0, ← PreservesPullback.iso_hom_fst, ← Category.assoc, Iso.inv_hom_id,
          Category.id_comp]
      have hA : (((Pseudofunctor.StrongTrans.vcomp
              (liftStrongTrans ((universalPrestableCurve n).projectionOver (Spec (.of ℂ))))
              (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))).naturality
            g.op.toLoc).hom.toNatTrans.app x.snd.snd).hom.iso.hom.1.left.hom ≫
            pullback.fst (MarkedCurveSections.familyOf x.snd.snd.obj).space.hom.hom
              (yoneda.map g.left) =
          pullback.fst (MarkedCurveSections.familyOf x.snd.snd.obj).space.hom.hom
            (yoneda.map g.left) := by
        have hA0 : (((Pseudofunctor.StrongTrans.vcomp
                (liftStrongTrans ((universalPrestableCurve n).projectionOver (Spec (.of ℂ))))
                (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))).naturality
              g.op.toLoc).hom.toNatTrans.app x.snd.snd) = 𝟙 _ := by
          have hproj : ∀ y, (((universalPrestableCurve.{0} n).data.projection).naturality
                ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.map g.op.toLoc)).hom.toNatTrans.app y = 𝟙 _ :=
            fun y => by rfl
          show (((Oplax.StrongTrans.vcomp
                (liftStrongTrans ((universalPrestableCurve n).projectionOver (Spec (.of ℂ)))).toOplax
                (markedCurveStackLiftToFamilies n (Spec (.of ℂ))).toOplax).naturality
              g.op.toLoc).hom.toNatTrans.app x.snd.snd) = 𝟙 _
          simp only [Oplax.StrongTrans.vcomp_naturality_hom, Cat.whiskerRight_app,
            Cat.whiskerLeft_app, Cat.associator_hom, Cat.associator_inv, Cat.Hom₂.comp_app,
            Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
            NatTrans.comp_app, eqToHom_refl, Category.id_comp, Category.comp_id,
            Functor.comp_map,
            liftStrongTrans, Iso.app_hom, Iso.app_inv, Iso.trans_hom, Iso.symm_hom,
            catULift_mapComp_hom_app, catULift_mapComp_inv_app, catULift_map₂_app,
            PrelaxFunctor.map₂Iso_hom,
            markedCurveStackLiftToFamiliesNaturality, markedCurveStackLiftToFamiliesApp,
            NatIso.ofComponents_hom_app, Iso.refl_hom, Functor.map_id,
            UniversalPrestableCurve.projectionOver, UniversalPrestableCurve.restrictMorphism,
            Pseudofunctor.whiskerLeft, shrinkHoms_inverse_map_functor_map, hproj]
          simp [hproj]
          simp only [catULift_mapComp_hom_app, catULift_mapComp_inv_app, catULift_map₂_app,
            PrelaxFunctor.map₂Iso_hom, hproj, CategoryTheory.Functor.map_id, Category.id_comp,
            Category.comp_id, markedCurveStackLiftToFamiliesNaturality,
            NatIso.ofComponents_hom_app, Iso.refl_hom]
          simp only [markedCurveStackLiftToFamilies, markedCurveStackLiftToFamiliesNaturality,
            Cat.Hom.isoMk_hom, NatIso.ofComponents_hom_app, Iso.refl_hom,
            CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
            markedCurveStackLiftToFamiliesApp, Functor.comp_map]
          simp
          erw [Category.id_comp, CategoryTheory.Functor.map_id]
          exact Category.id_comp _
        rw [hA0]
        show (𝟙 _) ≫ pullback.fst (MarkedCurveSections.familyOf x.snd.snd.obj).space.hom.hom
            (yoneda.map g.left) =
          pullback.fst (MarkedCurveSections.familyOf x.snd.snd.obj).space.hom.hom
            (yoneda.map g.left)
        rw [Category.id_comp]
      rw [hC, hB]
      simp only [pullback.map, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc]
      rw [← Category.assoc, hA]
    have hB2 : x'.snd.snd.val.section_.hom ≫
          pullback.fst (MarkedCurveSections.familyOf x.snd.snd.obj).space.hom.hom
            (yoneda.map g.left) =
        yoneda.map g.left ≫ x.snd.snd.val.section_.hom :=
      CategoryTheory.SplitEpi.pullback_section_fst
        (⟨x.snd.snd.val.section_.hom,
          congrArg InducedCategory.Hom.hom x.snd.snd.val.id⟩ :
          CategoryTheory.SplitEpi
            (MarkedCurveSections.familyOf x.snd.snd.obj).space.hom.hom)
        (yoneda.map g.left)
    apply yoneda.map_injective
    simp only [yoneda.map_comp, yoneda.map_preimage]
    rw [Category.assoc, hB1, ← Category.assoc, hB2, Category.assoc]
  have hpullmap : ((M.map g.op.toLoc).toFunctor.map
        (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom)).down.hom.iso.hom.hom.curve.hom =
      pullback.map x.snd.fst.obj.of.obj.curve.toBase g.left
        (pullback.snd (curve ξ).toBase (arrow x.fst).left) g.left
        ((x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom)
        (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id]
            exact ((x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom_comp_toBase).symm)
        (by simp) :=
    MarkedMapPrestack.pull_map_curve g
      (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom
  have hpullcomp : (((Cat.Hom.toNatIso (M.mapComp (arrow x.fst).op.toLoc
          g.op.toLoc)).symm.app ξ).hom.down.hom.iso.hom.hom.curve.hom) =
      (pullbackLeftPullbackSndIso (curve ξ).toBase (arrow x.fst).left g.left).hom :=
    MarkedMapPrestack.pullComp_inv_curve (arrow x.fst) g ξ.obj
  apply Over.OverMorphism.ext
  show (val x').left = g.left ≫ (val x).left
  rw [val_left, val_left]
  have hcrv : (((M.map g.op.toLoc).toFunctor.map
        (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom)) ≫
      (((Cat.Hom.toNatIso (M.mapComp (arrow x.fst).op.toLoc g.op.toLoc)).symm.app ξ).hom)).down.hom.iso.hom.hom.curve.hom =
    ((M.map g.op.toLoc).toFunctor.map
        (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom)).down.hom.iso.hom.hom.curve.hom ≫
      (((Cat.Hom.toNatIso (M.mapComp (arrow x.fst).op.toLoc g.op.toLoc)).symm.app ξ).hom.down.hom.iso.hom.hom.curve.hom) :=
    MarkedMapPrestack.crv_comp _ _
  have hk' : (x'.iso.inv ≫ (atPoint (arrow x'.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom =
      pullback.map x.snd.fst.obj.of.obj.curve.toBase g.left
        (pullback.snd (curve ξ).toBase (arrow x.fst).left) g.left
        ((x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom)
        (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id]
            exact ((x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom_comp_toBase).symm)
        (by simp) ≫
        (pullbackLeftPullbackSndIso (curve ξ).toBase (arrow x.fst).left g.left).hom := by
    have hcong := congrArg (fun φ'' => φ''.down.hom.iso.hom.hom.curve.hom) p_phi
    rw [hcong, hcrv, hpullmap, hpullcomp]
  rw [hk']
  simp only [Category.assoc]
  erw [pullbackLeftPullbackSndIso_hom_fst]
  simp only [pullback.map, pullback.lift_fst_assoc, Category.assoc]
  simp only [← Category.assoc]
  rw [hkeyA]

set_option backward.isDefEq.respectTransparency false in
/-- Equal forward values give an isomorphism of pullback objects: the classifying
morphisms agree since both are recovered from the value composed with the family curve
projection, the extra sections transported to the common pulled-back curve agree by
pullback extensionality, and the comparisons at the two points then differ by the
isomorphism built from the two structure isomorphisms and the transported section. -/
private theorem sliceComparisonCoreValEqIso
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift.{1}
    let point := fun {R S : B} (b : R ⟶ S) =>
      (show (h S).obj ⟨op R⟩ from ULiftHom.objUp ⟨⟨b⟩⟩)
    let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown x)
    let curve := fun {S : B} (ξ : M.obj ⟨op S⟩) => ξ.obj.of.obj.curve
    let C := fun {S : B} (ξ : M.obj ⟨op S⟩) => Over.mk ((curve ξ).toBase ≫ S.hom)
    ∀ (cl : ∀ (S : B), M.obj ⟨op S⟩ → (h S).StrongTrans M)
      (atId : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
        ((cl S ξ).app ⟨op S⟩).toFunctor.obj (point (𝟙 S)) ≅ ξ),
      let P := fun (S : B) (ξ : M.obj ⟨op S⟩) => TauCeti.Stack.twoFiberProduct.{0, 1} (cl S ξ) U.2
      let atPoint := fun {R S : B} (b : R ⟶ S) (ξ : M.obj ⟨op S⟩) =>
        (Cat.Hom.toNatIso ((cl S ξ).naturality b.op.toLoc)).app (point (𝟙 S)) ≪≫
          (M.map b.op.toLoc).toFunctor.mapIso (atId S ξ)
      ∀ (val : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩), R ⟶ C ξ)
        (val_left : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩),
          (val x).left = yoneda.preimage (x.snd.snd.val.section_.hom ≫
              x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
            (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
            pullback.fst (curve ξ).toBase (arrow x.fst).left),
        ∀ {S R : B} {ξ : M.obj ⟨op S⟩} {x y : (P S ξ).obj ⟨op R⟩},
          val x = val y → Nonempty (x ≅ y) := by
  intro B M U h point arrow curve C cl atId P atPoint val val_left
  intro S R ξ x y hvalxy
  have hsec : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (z : (P S ξ).obj ⟨op R⟩),
      yoneda.preimage (z.snd.snd.val.section_.hom ≫
          z.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
        z.snd.fst.obj.of.obj.curve.toBase = 𝟙 R.left := by
    intro S R ξ z
    set extraSection : R.left ⟶ z.snd.fst.obj.of.obj.curve.total :=
      yoneda.preimage (z.snd.snd.val.section_.hom ≫
        z.snd.iso.inv.hom.iso.hom.1.left.hom) with hextra
    show extraSection ≫ z.snd.fst.obj.of.obj.curve.toBase = 𝟙 R.left
    rw [hextra]
    apply yoneda.map_injective
    simp only [yoneda.map_comp, yoneda.map_preimage]
    have hid := congrArg InducedCategory.Hom.hom z.snd.snd.val.id
    have hw := congrArg InducedCategory.Hom.hom z.snd.iso.inv.hom.iso.hom.1.w
    rw [Category.assoc]
    rw [show z.snd.iso.inv.hom.iso.hom.1.left.hom ≫
        yoneda.map z.snd.fst.obj.of.obj.curve.toBase =
        (MarkedCurveSections.familyOf z.snd.snd.obj).space.hom.hom from hw]
    exact hid
  have hcurve : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (z : (P S ξ).obj ⟨op R⟩),
      (z.iso.inv ≫ (atPoint (arrow z.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
        pullback.snd (curve ξ).toBase (arrow z.fst).left =
      z.snd.fst.obj.of.obj.curve.toBase := by
    intro S R ξ z
    exact (z.iso.inv ≫ (atPoint (arrow z.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom_comp_toBase
  have hvalBase : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (z : (P S ξ).obj ⟨op R⟩),
      (yoneda.preimage (z.snd.snd.val.section_.hom ≫
          z.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
        (z.iso.inv ≫ (atPoint (arrow z.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
        pullback.fst (curve ξ).toBase (arrow z.fst).left) ≫ (curve ξ).toBase =
      (arrow z.fst).left := by
    intro S R ξ z
    calc (yoneda.preimage (z.snd.snd.val.section_.hom ≫
            z.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
          (z.iso.inv ≫ (atPoint (arrow z.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
          pullback.fst (curve ξ).toBase (arrow z.fst).left) ≫ (curve ξ).toBase
        = yoneda.preimage (z.snd.snd.val.section_.hom ≫
            z.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
          (z.iso.inv ≫ (atPoint (arrow z.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
          pullback.fst (curve ξ).toBase (arrow z.fst).left ≫ (curve ξ).toBase := by
          simp only [Category.assoc]
      _ = yoneda.preimage (z.snd.snd.val.section_.hom ≫
            z.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
          (z.iso.inv ≫ (atPoint (arrow z.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
          pullback.snd (curve ξ).toBase (arrow z.fst).left ≫ (arrow z.fst).left := by
          rw [pullback.condition]
      _ = (yoneda.preimage (z.snd.snd.val.section_.hom ≫
            z.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
          (z.iso.inv ≫ (atPoint (arrow z.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
          pullback.snd (curve ξ).toBase (arrow z.fst).left) ≫ (arrow z.fst).left := by
          simp only [Category.assoc]
      _ = 𝟙 R.left ≫ (arrow z.fst).left := by rw [hcurve, hsec]
      _ = (arrow z.fst).left := Category.id_comp _
  have point_arrow : ∀ {R S : B} (a : (h S).obj ⟨op R⟩), point (arrow a) = a := by
    intro R S a
    obtain ⟨⟨a'⟩⟩ := a
    rfl
  have hb : arrow x.fst = arrow y.fst := by
    apply Over.OverMorphism.ext
    calc (arrow x.fst).left = (val x).left ≫ (curve ξ).toBase := by
          rw [val_left]; exact (hvalBase x).symm
      _ = (val y).left ≫ (curve ξ).toBase := by rw [hvalxy]
      _ = (arrow y.fst).left := by rw [val_left]; exact hvalBase y
  have hfst : x.fst = y.fst := by rw [← point_arrow x.fst, ← point_arrow y.fst, hb]
  obtain ⟨xf, xs, xiso⟩ := x
  obtain ⟨yf, ys, yiso⟩ := y
  have hfst' : xf = yf := hfst
  obtain rfl : xf = yf := hfst'
  let p_j : xs.fst ≅ ys.fst := xiso.symm ≪≫ yiso
  let qT := ((degreeForgetfulMorphism Y n β).app ⟨op R⟩).toFunctor
  let piT := ((Pseudofunctor.StrongTrans.vcomp
    (liftStrongTrans ((universalPrestableCurve n).projectionOver (Spec (.of ℂ))))
    (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))).app ⟨op R⟩).toFunctor
  let p_big : piT.obj xs.snd ≅ piT.obj ys.snd :=
    xs.iso.symm ≪≫ qT.mapIso p_j ≪≫ ys.iso
  have hsecEq : yoneda.preimage (xs.snd.val.section_.hom ≫
        xs.iso.inv.hom.iso.hom.1.left.hom) ≫
      (xiso.inv ≫ (atPoint (arrow xf) ξ).hom).down.hom.iso.hom.hom.curve.hom =
    yoneda.preimage (ys.snd.val.section_.hom ≫
        ys.iso.inv.hom.iso.hom.1.left.hom) ≫
      (yiso.inv ≫ (atPoint (arrow xf) ξ).hom).down.hom.iso.hom.hom.curve.hom := by
    apply pullback.hom_ext
    · show (yoneda.preimage (xs.snd.val.section_.hom ≫
          xs.iso.inv.hom.iso.hom.1.left.hom) ≫
          (xiso.inv ≫ (atPoint (arrow xf) ξ).hom).down.hom.iso.hom.hom.curve.hom) ≫
          pullback.fst (curve ξ).toBase (arrow xf).left =
        (yoneda.preimage (ys.snd.val.section_.hom ≫
          ys.iso.inv.hom.iso.hom.1.left.hom) ≫
          (yiso.inv ≫ (atPoint (arrow xf) ξ).hom).down.hom.iso.hom.hom.curve.hom) ≫
          pullback.fst (curve ξ).toBase (arrow xf).left
      rw [Category.assoc, Category.assoc]
      have hv := congrArg Over.Hom.left hvalxy
      rw [val_left, val_left] at hv
      exact hv
    · show (yoneda.preimage (xs.snd.val.section_.hom ≫
          xs.iso.inv.hom.iso.hom.1.left.hom) ≫
          (xiso.inv ≫ (atPoint (arrow xf) ξ).hom).down.hom.iso.hom.hom.curve.hom) ≫
          pullback.snd (curve ξ).toBase (arrow xf).left =
        (yoneda.preimage (ys.snd.val.section_.hom ≫
          ys.iso.inv.hom.iso.hom.1.left.hom) ≫
          (yiso.inv ≫ (atPoint (arrow xf) ξ).hom).down.hom.iso.hom.hom.curve.hom) ≫
          pullback.snd (curve ξ).toBase (arrow xf).left
      simp only [Category.assoc,
        hcurve (⟨xf, xs, xiso⟩ : (P S ξ).obj ⟨op R⟩),
        hcurve (⟨xf, ys, yiso⟩ : (P S ξ).obj ⟨op R⟩),
        hsec (⟨xf, xs, xiso⟩ : (P S ξ).obj ⟨op R⟩),
        hsec (⟨xf, ys, yiso⟩ : (P S ξ).obj ⟨op R⟩)]
  have hkcomp : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (z : (P S ξ).obj ⟨op R⟩),
      (z.iso.inv ≫ (atPoint (arrow z.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom =
        z.iso.inv.down.hom.iso.hom.hom.curve.hom ≫
          (atPoint (arrow z.fst) ξ).hom.down.hom.iso.hom.hom.curve.hom := by
    intro S R ξ z
    exact MarkedMapPrestack.crv_comp _ _
  have hE : (atPoint (arrow xf) ξ).hom.down.hom.iso.hom.hom.curve.hom ≫
      (atPoint (arrow xf) ξ).inv.down.hom.iso.hom.hom.curve.hom = 𝟙 _ := by
    have h1 := congrArg (fun φ => φ.down.hom.iso.hom.hom.curve.hom)
      (atPoint (arrow xf) ξ).hom_inv_id
    have h2 := MarkedMapPrestack.crv_comp (atPoint (arrow xf) ξ).hom.down.hom
      (atPoint (arrow xf) ξ).inv.down.hom
    exact h2.symm.trans h1
  have hsecEq2 : yoneda.preimage (xs.snd.val.section_.hom ≫
        xs.iso.inv.hom.iso.hom.1.left.hom) ≫
      xiso.inv.down.hom.iso.hom.hom.curve.hom =
    yoneda.preimage (ys.snd.val.section_.hom ≫
        ys.iso.inv.hom.iso.hom.1.left.hom) ≫
      yiso.inv.down.hom.iso.hom.hom.curve.hom := by
    calc yoneda.preimage (xs.snd.val.section_.hom ≫
          xs.iso.inv.hom.iso.hom.1.left.hom) ≫
        xiso.inv.down.hom.iso.hom.hom.curve.hom
        = (yoneda.preimage (xs.snd.val.section_.hom ≫
            xs.iso.inv.hom.iso.hom.1.left.hom) ≫
          (xiso.inv ≫ (atPoint (arrow xf) ξ).hom).down.hom.iso.hom.hom.curve.hom) ≫
          (atPoint (arrow xf) ξ).inv.down.hom.iso.hom.hom.curve.hom := by
          have hk := hkcomp (⟨xf, xs, xiso⟩ : (P S ξ).obj ⟨op R⟩)
          rw [hk, Category.assoc,
            Category.assoc _ (atPoint (arrow xf) ξ).hom.down.hom.iso.hom.hom.curve.hom
              (atPoint (arrow xf) ξ).inv.down.hom.iso.hom.hom.curve.hom, hE,
            Category.comp_id]
      _ = (yoneda.preimage (ys.snd.val.section_.hom ≫
            ys.iso.inv.hom.iso.hom.1.left.hom) ≫
          (yiso.inv ≫ (atPoint (arrow xf) ξ).hom).down.hom.iso.hom.hom.curve.hom) ≫
          (atPoint (arrow xf) ξ).inv.down.hom.iso.hom.hom.curve.hom := by
          rw [hsecEq]
      _ = yoneda.preimage (ys.snd.val.section_.hom ≫
            ys.iso.inv.hom.iso.hom.1.left.hom) ≫
          yiso.inv.down.hom.iso.hom.hom.curve.hom := by
          have hk := hkcomp (⟨xf, ys, yiso⟩ : (P S ξ).obj ⟨op R⟩)
          rw [hk, Category.assoc,
            Category.assoc _ (atPoint (arrow xf) ξ).hom.down.hom.iso.hom.hom.curve.hom
              (atPoint (arrow xf) ξ).inv.down.hom.iso.hom.hom.curve.hom, hE,
            Category.comp_id]
  have hsecEq2Y : xs.snd.val.section_.hom ≫ xs.iso.inv.hom.iso.hom.1.left.hom ≫
        yoneda.map xiso.inv.down.hom.iso.hom.hom.curve.hom =
      ys.snd.val.section_.hom ≫ ys.iso.inv.hom.iso.hom.1.left.hom ≫
        yoneda.map yiso.inv.down.hom.iso.hom.hom.curve.hom := by
    have htmp := congrArg yoneda.map hsecEq2
    simpa only [yoneda.map_comp, yoneda.map_preimage, Category.assoc] using htmp
  have hyiso_curve_id : yiso.inv.down.hom.iso.hom.hom.curve.hom ≫
      yiso.hom.down.hom.iso.hom.hom.curve.hom = 𝟙 _ := by
    have h1 := congrArg (fun φ => φ.down.hom.iso.hom.hom.curve.hom) yiso.inv_hom_id
    have h2 := MarkedMapPrestack.crv_comp yiso.inv.down.hom yiso.hom.down.hom
    exact h2.symm.trans h1
  have hmapid : yoneda.map (yiso.inv.down.hom.iso.hom.hom.curve.hom ≫
      yiso.hom.down.hom.iso.hom.hom.curve.hom) = 𝟙 _ := by
    rw [hyiso_curve_id]
    first
      | exact CategoryTheory.Functor.map_id _ _
      | rfl
      | simp
  have p_leftcomp : ∀ {A B C : ↑((markedCurveFamilies.{0} n).obj ⟨op R.left⟩)}
      (f : A ⟶ B) (g : B ⟶ C),
      ((f ≫ g).hom.iso.hom.1).left.hom =
        f.hom.iso.hom.1.left.hom ≫ g.hom.iso.hom.1.left.hom :=
    fun f g => rfl
  have hyiso_left_id : ys.iso.inv.hom.iso.hom.1.left.hom ≫
      ys.iso.hom.hom.iso.hom.1.left.hom = 𝟙 _ := by
    have h1 := congrArg (fun f => f.hom.iso.hom.1.left.hom) ys.iso.inv_hom_id
    rw [p_leftcomp] at h1
    exact h1
  have p_qmap : ((qT.map p_j.hom).hom.iso.hom.1).left.hom =
      yoneda.map p_j.hom.down.hom.iso.hom.hom.curve.hom := rfl
  let shr := ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj ⟨op R.left⟩)
  have he : (MarkedCurveSections.sections n R.left).map (shr.map p_big.hom) xs.snd.val =
      ys.snd.val := by
    apply SplitEpi.ext
    apply InducedCategory.hom_ext
    show xs.snd.val.section_.hom ≫ (MarkedCurveSections.familyHom (shr.map p_big.hom)).left.hom =
      ys.snd.val.section_.hom
    have hfam : (MarkedCurveSections.familyHom (shr.map p_big.hom)).left.hom =
        xs.iso.inv.hom.iso.hom.1.left.hom ≫
          yoneda.map (xiso.inv.down.hom.iso.hom.hom.curve.hom ≫
            yiso.hom.down.hom.iso.hom.hom.curve.hom) ≫
          ys.iso.hom.hom.iso.hom.1.left.hom := by
      show (((ShrinkHoms.inverse _).map (shr.map p_big.hom)).hom.iso.hom.1).left.hom = _
      rw [shrinkHoms_inverse_map_functor_map]
      show ((xs.iso.symm ≪≫ qT.mapIso p_j ≪≫ ys.iso).hom.hom.iso.hom.1).left.hom = _
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      rw [p_leftcomp, p_leftcomp, p_qmap]
      try congr 2
      try show (xiso.symm ≪≫ yiso).hom.down.hom.iso.hom.hom.curve.hom = _
      try simp only [Iso.trans_hom, Iso.symm_hom]
      try exact MarkedMapPrestack.crv_comp _ _
    rw [hfam]
    calc xs.snd.val.section_.hom ≫ (xs.iso.inv.hom.iso.hom.1.left.hom ≫
          yoneda.map (xiso.inv.down.hom.iso.hom.hom.curve.hom ≫
            yiso.hom.down.hom.iso.hom.hom.curve.hom) ≫
          ys.iso.hom.hom.iso.hom.1.left.hom)
        = (xs.snd.val.section_.hom ≫ xs.iso.inv.hom.iso.hom.1.left.hom ≫
            yoneda.map xiso.inv.down.hom.iso.hom.hom.curve.hom) ≫
            yoneda.map yiso.hom.down.hom.iso.hom.hom.curve.hom ≫
            ys.iso.hom.hom.iso.hom.1.left.hom := by
          simp only [Category.assoc, yoneda.map_comp]
      _ = (ys.snd.val.section_.hom ≫ ys.iso.inv.hom.iso.hom.1.left.hom ≫
            yoneda.map yiso.inv.down.hom.iso.hom.hom.curve.hom) ≫
            yoneda.map yiso.hom.down.hom.iso.hom.hom.curve.hom ≫
            ys.iso.hom.hom.iso.hom.1.left.hom := by
          rw [hsecEq2Y]
      _ = ys.snd.val.section_.hom ≫ ys.iso.inv.hom.iso.hom.1.left.hom ≫
            (yoneda.map yiso.inv.down.hom.iso.hom.hom.curve.hom ≫
              yoneda.map yiso.hom.down.hom.iso.hom.hom.curve.hom) ≫
            ys.iso.hom.hom.iso.hom.1.left.hom := by
          simp only [Category.assoc]
      _ = ys.snd.val.section_.hom := by
          calc ys.snd.val.section_.hom ≫ ys.iso.inv.hom.iso.hom.1.left.hom ≫
                (yoneda.map yiso.inv.down.hom.iso.hom.hom.curve.hom ≫
                  yoneda.map yiso.hom.down.hom.iso.hom.hom.curve.hom) ≫
                ys.iso.hom.hom.iso.hom.1.left.hom
              = ys.snd.val.section_.hom ≫ ys.iso.inv.hom.iso.hom.1.left.hom ≫
                  ys.iso.hom.hom.iso.hom.1.left.hom := by
                rw [← yoneda.map_comp, hmapid]
                exact congrArg (fun f => ys.snd.val.section_.hom ≫
                  ys.iso.inv.hom.iso.hom.1.left.hom ≫ f) (Category.id_comp _)
            _ = ys.snd.val.section_.hom := by
                rw [hyiso_left_id]
                exact Category.comp_id _
  let p_inner : xs ≅ ys := CategoricalPullback.mkIso p_j
    (ULiftHom.up.mapIso (Functor.Elements.isoMk (shr.mapIso p_big) he)) (by
      change qT.map p_j.hom ≫ ys.iso.hom =
        xs.iso.hom ≫ (ShrinkHoms.inverse
          (↑((markedCurveFamilies.{0} n).obj ⟨op R.left⟩))).map (shr.map p_big.hom)
      rw [shrinkHoms_inverse_map_functor_map]
      show qT.map p_j.hom ≫ ys.iso.hom =
        xs.iso.hom ≫ (xs.iso.symm ≪≫ qT.mapIso p_j ≪≫ ys.iso).hom
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, ← Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp])
  have p_outer : (⟨xf, xs, xiso⟩ : (P S ξ).obj ⟨op R⟩) ≅ ⟨xf, ys, yiso⟩ :=
    CategoricalPullback.mkIso (Iso.refl _) p_inner (by
      change ((cl S ξ).app ⟨op R⟩).toFunctor.map (𝟙 xf) ≫ yiso.hom =
        xiso.hom ≫ p_j.hom
      simp only [CategoryTheory.Functor.map_id, Category.id_comp]
      show yiso.hom = xiso.hom ≫ (xiso.symm ≪≫ yiso).hom
      simp only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Category.id_comp])
  exact ⟨p_outer⟩

/-- The core of the slice comparison: the pullback of any classifying map normalized at the
identity is equivalent, component by component, to the relative representable of the family curve. -/
@[blueprint "slice_comparison_core_equivalence"]
theorem sliceComparisonCoreEquivalence
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift.{1}
    let point := fun {R S : B} (b : R ⟶ S) =>
      (show (h S).obj ⟨op R⟩ from ULiftHom.objUp ⟨⟨b⟩⟩)
    let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown x)
    let curve := fun {S : B} (ξ : M.obj ⟨op S⟩) => ξ.obj.of.obj.curve
    let C := fun {S : B} (ξ : M.obj ⟨op S⟩) => Over.mk ((curve ξ).toBase ≫ S.hom)
    ∀ (cl : ∀ (S : B), M.obj ⟨op S⟩ → (h S).StrongTrans M)
      (atId : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
        ((cl S ξ).app ⟨op S⟩).toFunctor.obj (point (𝟙 S)) ≅ ξ),
      let P := fun (S : B) (ξ : M.obj ⟨op S⟩) => TauCeti.Stack.twoFiberProduct.{0, 1} (cl S ξ) U.2
      let atPoint := fun {R S : B} (b : R ⟶ S) (ξ : M.obj ⟨op S⟩) =>
        (Cat.Hom.toNatIso ((cl S ξ).naturality b.op.toLoc)).app (point (𝟙 S)) ≪≫
          (M.map b.op.toLoc).toFunctor.mapIso (atId S ξ)
      ∃ e : ∀ (S : B) (ξ : M.obj ⟨op S⟩), (P S ξ).StrongTrans (h (C ξ)),
        let value := fun {R S : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩) =>
          arrow (((e S ξ).app ⟨op R⟩).toFunctor.obj x)
        (∀ (S R : B) (ξ : M.obj ⟨op S⟩),
          ((e S ξ).app ⟨op R⟩).toFunctor.IsEquivalence) ∧
        (∀ (S R : B) (ξ : M.obj ⟨op S⟩) (x : (P S ξ).obj ⟨op R⟩),
          let b := arrow x.fst
          let extraSection := yoneda.preimage (x.snd.snd.val.section_.hom ≫
            x.snd.iso.inv.hom.iso.hom.1.left.hom)
          let k := (x.iso.inv ≫ (atPoint b ξ).hom).down.hom.iso.hom.hom.curve.hom
          (value x).left = extraSection ≫ k ≫ pullback.fst (curve ξ).toBase b.left) := by
  intro B M U h point arrow curve C cl atId P atPoint
  let val : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩), R ⟶ C ξ :=
    fun x => Classical.choose (sliceComparisonCoreVal.{0, 0} Y n β cl atId x)
  have hval : ∀ {S R : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩),
      (val x).left = yoneda.preimage (x.snd.snd.val.section_.hom ≫
          x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
        (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
        pullback.fst (curve ξ).toBase (arrow x.fst).left :=
    fun x => Classical.choose_spec (sliceComparisonCoreVal.{0, 0} Y n β cl atId x)
  have arrow_point : ∀ {R S : B} (t : R ⟶ S), arrow (point t) = t := by
    intro R S t
    first
      | rfl
      | exact ULiftHom.objDown_objUp _
      | simp [pt]
  have point_arrow : ∀ {R S : B} (a : (h S).obj ⟨op R⟩), point (arrow a) = a := by
    intro R S a
    obtain ⟨⟨a'⟩⟩ := a
    rfl
  have hdisc : ∀ (S : B) (X : LocallyDiscrete Bᵒᵖ), IsDiscrete ((h S).obj X) := by
    intro S X
    exact { subsingleton := fun A B => ⟨fun f g => ULift.ext (Subsingleton.elim f.down g.down)⟩
            eq_of_hom := fun f => IsDiscrete.eq_of_hom
              (C := ↑((CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).obj X)) f.down }
  exact sliceComparisonCoreAssembly.{0, 0} Y n β cl atId val hval arrow_point point_arrow
    (sliceComparisonCoreValEqMap.{0, 0} Y n β cl atId val hval)
    (sliceComparisonCoreValRestrict.{0, 0} Y n β cl atId val hval)
    (sliceComparisonCoreExistsG.{0, 0} Y n β cl atId val hval)
    (sliceComparisonCoreValEqIso.{0, 0} Y n β cl atId val hval)
    (sliceComparisonCoreHomUnique.{0, 0} Y n β cl atId)
    hdisc

end HodgeAtoms.Stack
