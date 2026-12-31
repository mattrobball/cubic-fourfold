module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_lift
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
public section

open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)

set_option quotPrecheck false
local notation "obj(" X "," T ")" => (StackOver.X X).toSchPseudofunctor.obj ⟨op T⟩
local notation "app(" f "," T ")" => (Pseudofunctor.StrongTrans.app (Over.Hom.left f) ⟨op T⟩).toFunctor

/-- A pair of stable maps with matching values at the attaching sections comes from an object of the cut stack. -/
theorem qrrCutObject {F : SmoothProjectiveComplexVariety}
    {n : ℕ} {β : H₂(F)} {I : Finset (Fin n)}
    {x₁ x₂ : H₂(F)} {e : OneNodeMarks (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) ≃ Fin (n+1)}
    (C : OneNodeCut F x₁ x₂ β (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) e)
    (T : Scheme.{0}) (x : obj(M(F,I.card+1,x₁),T)) (y : obj(M(F,Iᶜ.card+2,x₂),T))
    (h : Nonempty (((ev(F,I.card+1,x₁,Fin.last I.card)).app ⟨op T⟩).toFunctor.obj x ≅
      ((ev(F,Iᶜ.card+2,x₂,0)).app ⟨op T⟩).toFunctor.obj y)) :
    ∃ z : obj(C.stack,T), Nonempty (app(C.first,T).obj z ≅ x) ∧
      Nonempty (app(C.second,T).obj z ≅ y) := by
  obtain ⟨hiso⟩ := h
  have hev : ((ev(F,I.card+1,x₁,Fin.last I.card)).app ⟨op T⟩).toFunctor.obj x =
      ((ev(F,Iᶜ.card+2,x₂,0)).app ⟨op T⟩).toFunctor.obj y :=
    eq_of_hom_schemeFibre hiso.hom
  have objEq : ∀ {S : Scheme.{0}} {p q : (schemeStack S).toSchPseudofunctor.obj ⟨op T⟩},
      pt (yoneda.obj S) p = pt (yoneda.obj S) q → p = q := by
    intro S p q hpq
    apply ULift.ext
    apply Discrete.ext
    exact hpq
  have hstr : ∀ {X Y : StackOver B₀} (f : StackOver.Hom X Y) {T' : Scheme.{0}}
      (w : X.X.toSchPseudofunctor.obj ⟨op T'⟩),
      Y.str ((f.left.app ⟨op T'⟩).toFunctor.obj w) = X.str w := by
    intro X Y f T' w
    have hw : ((Y.toBase.app ⟨op T'⟩).toFunctor.obj ((f.left.app ⟨op T'⟩).toFunctor.obj w)) =
        ((X.toBase.app ⟨op T'⟩).toFunctor.obj w) :=
      congrArg (fun η : X.X.toSchPseudofunctor ⟶ (schemeStack B₀).toSchPseudofunctor =>
        ((η.app ⟨op T'⟩).toFunctor.obj w)) (Over.w f)
    exact congrArg (pt (yoneda.obj B₀)) hw
  have hevalstr : ∀ (m : ℕ) (δ : H₂(F)) (i : Fin m) (T' : Scheme.{0})
      (w : obj(M(F,m,δ),T')),
      pt (yoneda.obj F.over.left) (((ev(F,m,δ,i)).app ⟨op T'⟩).toFunctor.obj w) ≫ F.over.hom =
        (M(F,m,δ)).str w := by
    intro m δ i T' w
    have h1 := hstr (evaluationProductMorphism F m δ) w
    have h2 : pt (yoneda.obj F.over.left) (((ev(F,m,δ,i)).app ⟨op T'⟩).toFunctor.obj w) =
        pt (yoneda.obj (schemePower F.over m).left)
          (((evaluationProductMorphism F m δ).left.app ⟨op T'⟩).toFunctor.obj w) ≫
          WidePullback.π (fun _ : Fin m => F.over.hom) i :=
      pt_schemeStackMap_apply _ _
    have h3 : (⟨schemeStack (schemePower F.over m).left,
        schemeStackMap (schemePower F.over m).hom⟩ : StackOver B₀).str
        (((evaluationProductMorphism F m δ).left.app ⟨op T'⟩).toFunctor.obj w) =
        pt (yoneda.obj (schemePower F.over m).left)
          (((evaluationProductMorphism F m δ).left.app ⟨op T'⟩).toFunctor.obj w) ≫
          (schemePower F.over m).hom :=
      pt_schemeStackMap_apply _ _
    rw [h2, Category.assoc, WidePullback.π_arrow]
    exact h3.symm.trans h1
  have hstrxy : (M(F,I.card+1,x₁)).str x = (M(F,Iᶜ.card+2,x₂)).str y := by
    rw [← hevalstr _ _ _ _ x, ← hevalstr _ _ _ _ y, hev]
  have hbase : ((M(F,I.card+1,x₁)).toBase.app ⟨op T⟩).toFunctor.obj x =
      ((M(F,Iᶜ.card+2,x₂)).toBase.app ⟨op T⟩).toFunctor.obj y :=
    objEq (S := B₀) hstrxy
  obtain ⟨a, ⟨hx⟩, ⟨hy⟩⟩ := C.product.exists_obj_of_iso x y (eqToIso hbase)
  have e1 := eq_of_hom_schemeFibre
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp C.value_left ⟨op T⟩)).app a).hom
  have e2 := eq_of_hom_schemeFibre
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp C.value_right ⟨op T⟩)).app a).hom
  have hpt1 : pt (yoneda.obj F.over.left)
        (((ev(F,I.card+1,x₁,Fin.last I.card)).app ⟨op T⟩).toFunctor.obj x) =
      pt (yoneda.obj (pullback (schemePower F.over (I.card+1)).hom
          (schemePower F.over (Iᶜ.card+2)).hom))
        (((C.test.left.app ⟨op T⟩).toFunctor).obj a) ≫
        pullback.fst (schemePower F.over (I.card+1)).hom
          (schemePower F.over (Iᶜ.card+2)).hom ≫
        WidePullback.π (fun _ : Fin (I.card+1) => F.over.hom) (Fin.last I.card) := by
    have h1 : pt (yoneda.obj F.over.left)
          (((ev(F,I.card+1,x₁,Fin.last I.card)).app ⟨op T⟩).toFunctor.obj x) =
        pt (yoneda.obj F.over.left)
          (((ev(F,I.card+1,x₁,Fin.last I.card)).app ⟨op T⟩).toFunctor.obj
            (((C.x.left.app ⟨op T⟩).toFunctor).obj a)) :=
      congrArg _ (eq_of_hom_schemeFibre
        ((((ev(F,I.card+1,x₁,Fin.last I.card)).app ⟨op T⟩).toFunctor).mapIso hx).hom).symm
    have h2 : pt (yoneda.obj F.over.left)
          (((ev(F,I.card+1,x₁,Fin.last I.card)).app ⟨op T⟩).toFunctor.obj
            (((C.x.left.app ⟨op T⟩).toFunctor).obj a)) =
        pt (yoneda.obj (schemePower F.over (I.card+1)).left)
          ((((evaluationProductMorphism F (I.card+1) x₁).left.app ⟨op T⟩).toFunctor).obj
            (((C.x.left.app ⟨op T⟩).toFunctor).obj a)) ≫
          WidePullback.π (fun _ : Fin (I.card+1) => F.over.hom) (Fin.last I.card) :=
      pt_schemeStackMap_apply _ _
    have h3 : pt (yoneda.obj (schemePower F.over (I.card+1)).left)
          ((((C.x.left ≫ (evaluationProductMorphism F (I.card+1) x₁).left).app ⟨op T⟩).toFunctor).obj a) =
        pt (yoneda.obj (pullback (schemePower F.over (I.card+1)).hom
            (schemePower F.over (Iᶜ.card+2)).hom))
          (((C.test.left.app ⟨op T⟩).toFunctor).obj a) ≫
          pullback.fst (schemePower F.over (I.card+1)).hom
            (schemePower F.over (Iᶜ.card+2)).hom :=
      ((pt_schemeStackMap_apply _ _).trans
        (congrArg (pt (yoneda.obj (schemePower F.over (I.card+1)).left)) e1)).symm
    rw [h1, h2, ← Category.assoc]
    exact congrArg (· ≫ WidePullback.π (fun _ : Fin (I.card+1) => F.over.hom)
      (Fin.last I.card)) h3
  have hpt2 : pt (yoneda.obj F.over.left)
        (((ev(F,Iᶜ.card+2,x₂,0)).app ⟨op T⟩).toFunctor.obj y) =
      pt (yoneda.obj (pullback (schemePower F.over (I.card+1)).hom
          (schemePower F.over (Iᶜ.card+2)).hom))
        (((C.test.left.app ⟨op T⟩).toFunctor).obj a) ≫
        pullback.snd (schemePower F.over (I.card+1)).hom
          (schemePower F.over (Iᶜ.card+2)).hom ≫
        WidePullback.π (fun _ : Fin (Iᶜ.card+2) => F.over.hom) 0 := by
    have h1 : pt (yoneda.obj F.over.left)
          (((ev(F,Iᶜ.card+2,x₂,0)).app ⟨op T⟩).toFunctor.obj y) =
        pt (yoneda.obj F.over.left)
          (((ev(F,Iᶜ.card+2,x₂,0)).app ⟨op T⟩).toFunctor.obj
            (((C.y.left.app ⟨op T⟩).toFunctor).obj a)) :=
      congrArg _ (eq_of_hom_schemeFibre
        ((((ev(F,Iᶜ.card+2,x₂,0)).app ⟨op T⟩).toFunctor).mapIso hy).hom).symm
    have h2 : pt (yoneda.obj F.over.left)
          (((ev(F,Iᶜ.card+2,x₂,0)).app ⟨op T⟩).toFunctor.obj
            (((C.y.left.app ⟨op T⟩).toFunctor).obj a)) =
        pt (yoneda.obj (schemePower F.over (Iᶜ.card+2)).left)
          ((((evaluationProductMorphism F (Iᶜ.card+2) x₂).left.app ⟨op T⟩).toFunctor).obj
            (((C.y.left.app ⟨op T⟩).toFunctor).obj a)) ≫
          WidePullback.π (fun _ : Fin (Iᶜ.card+2) => F.over.hom) 0 :=
      pt_schemeStackMap_apply _ _
    have h3 : pt (yoneda.obj (schemePower F.over (Iᶜ.card+2)).left)
          ((((C.y.left ≫ (evaluationProductMorphism F (Iᶜ.card+2) x₂).left).app ⟨op T⟩).toFunctor).obj a) =
        pt (yoneda.obj (pullback (schemePower F.over (I.card+1)).hom
            (schemePower F.over (Iᶜ.card+2)).hom))
          (((C.test.left.app ⟨op T⟩).toFunctor).obj a) ≫
          pullback.snd (schemePower F.over (I.card+1)).hom
            (schemePower F.over (Iᶜ.card+2)).hom :=
      ((pt_schemeStackMap_apply _ _).trans
        (congrArg (pt (yoneda.obj (schemePower F.over (Iᶜ.card+2)).left)) e2)).symm
    rw [h1, h2, ← Category.assoc]
    exact congrArg (· ≫ WidePullback.π (fun _ : Fin (Iᶜ.card+2) => F.over.hom) 0) h3
  have hptxy : pt (yoneda.obj F.over.left)
        (((ev(F,I.card+1,x₁,Fin.last I.card)).app ⟨op T⟩).toFunctor.obj x) =
      pt (yoneda.obj F.over.left)
        (((ev(F,Iᶜ.card+2,x₂,0)).app ⟨op T⟩).toFunctor.obj y) :=
    congrArg _ hev
  have hcond : pt (yoneda.obj (pullback (schemePower F.over (I.card+1)).hom
          (schemePower F.over (Iᶜ.card+2)).hom))
        (((C.test.left.app ⟨op T⟩).toFunctor).obj a) ≫
        pullback.fst (schemePower F.over (I.card+1)).hom
          (schemePower F.over (Iᶜ.card+2)).hom ≫
        WidePullback.π (fun _ : Fin (I.card+1) => F.over.hom) (Fin.last I.card) =
      pt (yoneda.obj (pullback (schemePower F.over (I.card+1)).hom
          (schemePower F.over (Iᶜ.card+2)).hom))
        (((C.test.left.app ⟨op T⟩).toFunctor).obj a) ≫
        pullback.snd (schemePower F.over (I.card+1)).hom
          (schemePower F.over (Iᶜ.card+2)).hom ≫
        WidePullback.π (fun _ : Fin (Iᶜ.card+2) => F.over.hom) 0 := by
    rw [← hpt1, ← hpt2, hptxy]
  set mpt := pullback.lift
    (pt (yoneda.obj (pullback (schemePower F.over (I.card+1)).hom
        (schemePower F.over (Iᶜ.card+2)).hom))
      (((C.test.left.app ⟨op T⟩).toFunctor).obj a) ≫
      pullback.fst (schemePower F.over (I.card+1)).hom
        (schemePower F.over (Iᶜ.card+2)).hom)
    (pt (yoneda.obj (pullback (schemePower F.over (I.card+1)).hom
        (schemePower F.over (Iᶜ.card+2)).hom))
      (((C.test.left.app ⟨op T⟩).toFunctor).obj a) ≫
      pullback.snd (schemePower F.over (I.card+1)).hom
        (schemePower F.over (Iᶜ.card+2)).hom) hcond with hmptdef
  let m : ((schemeOverStack (Over.mk (pullback.fst
      (WidePullback.π (fun _ : Fin (I.card+1) => F.over.hom) (Fin.last I.card))
      (WidePullback.π (fun _ : Fin (Iᶜ.card+2) => F.over.hom) 0) ≫
      (WidePullback.π (fun _ : Fin (I.card+1) => F.over.hom) (Fin.last I.card) ≫
        F.over.hom)))).X.toSchPseudofunctor.obj ⟨op T⟩) := schemePt mpt
  have hm : pt (yoneda.obj _) m = mpt := objEquiv_schemePt mpt
  have hιpt : pt (yoneda.obj _) (((C.test.left.app ⟨op T⟩).toFunctor).obj a) =
      pt (yoneda.obj _) (((C.ι.left.app ⟨op T⟩).toFunctor).obj m) := by
    rw [C.inclusion, pt_schemeStackMap_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      exact ((congrArg (· ≫ pullback.fst
        (WidePullback.π (fun _ : Fin (I.card+1) => F.over.hom) (Fin.last I.card))
        (WidePullback.π (fun _ : Fin (Iᶜ.card+2) => F.over.hom) 0)) hm).trans
        (by rw [hmptdef]; exact pullback.lift_fst _ _ _)).symm
    · rw [Category.assoc, pullback.lift_snd]
      exact ((congrArg (· ≫ pullback.snd
        (WidePullback.π (fun _ : Fin (I.card+1) => F.over.hom) (Fin.last I.card))
        (WidePullback.π (fun _ : Fin (Iᶜ.card+2) => F.over.hom) 0)) hm).trans
        (by rw [hmptdef]; exact pullback.lift_snd _ _ _)).symm
  have hιobj : ((C.test.left.app ⟨op T⟩).toFunctor).obj a =
      ((C.ι.left.app ⟨op T⟩).toFunctor).obj m := objEq hιpt
  obtain ⟨z, ⟨hz1⟩, ⟨hz2⟩⟩ :=
    (stackTwoFibreProductCartesianCell_isTwoCartesian C.test.left C.ι.left).exists_obj_of_iso
      a m (eqToIso hιobj)
  exact ⟨z, ⟨((C.x.left.app ⟨op T⟩).toFunctor).mapIso hz1 ≪≫ hx⟩,
    ⟨((C.y.left.app ⟨op T⟩).toFunctor).mapIso hz1 ≪≫ hy⟩⟩

end HodgeAtoms
