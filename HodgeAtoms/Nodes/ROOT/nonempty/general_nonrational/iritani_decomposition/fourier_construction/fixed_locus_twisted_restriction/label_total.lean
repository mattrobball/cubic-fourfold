module

public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.restrictMarkedMapCoherentAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.action_reindex
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Arrows into restrictions, composed over a composite of two base arrows, are carried by a
transformation of category-valued pseudofunctors to arrows composed in the same way. -/
theorem bigJFixed_cell_comp {C : Type*} [Bicategory C] {F G : C ⥤ᵖ Cat} (p : F ⟶ G) {a b c : C}
    (f : a ⟶ b) (g : b ⟶ c) (l : a ⟶ c) (e : f ≫ g = l) {x : F.obj a} {y : F.obj b} {z : F.obj c}
    (u : y ⟶ (F.map f).toFunctor.obj x) (v : z ⟶ (F.map g).toFunctor.obj y)
    (w : z ⟶ (F.map l).toFunctor.obj x)
    (h : w ≫ (F.mapComp' f g l e).hom.toNatTrans.app x = v ≫ (F.map g).toFunctor.map u) :
    ((p.app c).toFunctor.map w ≫ (p.naturality l).hom.toNatTrans.app x) ≫
        (G.mapComp' f g l e).hom.toNatTrans.app ((p.app a).toFunctor.obj x) =
      ((p.app c).toFunctor.map v ≫ (p.naturality g).hom.toNatTrans.app y) ≫
        (G.map g).toFunctor.map
          ((p.app b).toFunctor.map u ≫ (p.naturality f).hom.toNatTrans.app x) := by
  subst l
  rw [Pseudofunctor.mapComp'_eq_mapComp] at h ⊢
  rw [Pseudofunctor.StrongTrans.naturality_comp_hom_app]
  have hc : (G.mapComp f g).inv.toNatTrans.app ((p.app a).toFunctor.obj x) ≫
      (G.mapComp f g).hom.toNatTrans.app ((p.app a).toFunctor.obj x) = 𝟙 _ := by
    rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
    rfl
  have hn := (p.naturality g).hom.toNatTrans.naturality u
  have hm := congrArg (p.app c).toFunctor.map h
  rw [Functor.map_comp, Functor.map_comp] at hm
  simp only [Category.assoc]
  erw [hc, Category.comp_id, reassoc_of% hm, reassoc_of% hn]
  rw [Functor.map_comp]
  rfl

section Curve

variable {S Y : Scheme.{0}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{0}}
  (A : TargetPresheafAction sY 𝒢) (n : ℕ)
  (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
  (hP : ∀ (U : Over S) (g : 𝒢.obj (op U)) (X : MarkedMapObject sY U.hom n),
    P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A n U g).obj X))

local notation "Idx" => LocallyDiscrete (Grothendieck (𝒢 ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))
set_option quotPrecheck false
local notation "Act" => (restrictMarkedMapCoherentAction A n P hP).action
local notation "tot[" f ", " x ", " q "]" =>
  (q).hom.iso.hom.hom.curve.hom ≫
    pullback.fst (x).obj.of.obj.curve.toBase (f).as.base.unop.left

/-- The maps of total curves given by arrows into labelled restrictions compose. -/
theorem bigJFixed_curve_comp {i j k : Idx} (f : i ⟶ j) (g : j ⟶ k) (l : i ⟶ k) (e : f ≫ g = l)
    {x : (Act).obj i} {y : (Act).obj j} {z : (Act).obj k} (q : y ⟶ ((Act).map f).toFunctor.obj x)
    (p : z ⟶ ((Act).map g).toFunctor.obj y) (r : z ⟶ ((Act).map l).toFunctor.obj x)
    (h : r ≫ ((Act).mapComp' f g l e).hom.toNatTrans.app x = p ≫ ((Act).map g).toFunctor.map q) :
    tot[g, y, p] ≫ tot[f, x, q] = tot[l, x, r] := by
  subst l
  rw [Pseudofunctor.mapComp'_eq_mapComp] at h
  have hc := congrArg (fun m => m.hom.iso.hom.hom.curve.hom) h
  have h₁ : (((Act).mapComp f g).hom.toNatTrans.app x).hom.iso.hom.hom.curve.hom =
      (pullbackLeftPullbackSndIso x.obj.of.obj.curve.toBase f.as.base.unop.left
        g.as.base.unop.left).inv :=
    (eq_of_heq (markedMapCoherentAction_comp_total A n P hP f g x)).trans
      (PointedPrestableFamily.pullbackCompIso_inv_hom _ _ _)
  have h₂ : (((Act).map g).toFunctor.map q).hom.iso.hom.hom.curve.hom ≫
      pullback.fst (pullback.snd x.obj.of.obj.curve.toBase f.as.base.unop.left)
        g.as.base.unop.left =
      pullback.fst y.obj.of.obj.curve.toBase g.as.base.unop.left ≫
        q.hom.iso.hom.hom.curve.hom := by
    refine (congrArg (· ≫ _) ((eq_of_heq (markedMapCoherentAction_map_total A n P hP g q)).trans
      ((congrArg (fun m => m.hom) (markedMapActPull_map_curve A n g.as q.hom)).trans
        (PointedPrestableFamily.pullbackMap_hom _ _)))).trans ?_
    exact pullback.lift_fst _ _ _
  have h₃ : r.hom.iso.hom.hom.curve.hom ≫ (pullbackLeftPullbackSndIso x.obj.of.obj.curve.toBase
      f.as.base.unop.left g.as.base.unop.left).inv =
      p.hom.iso.hom.hom.curve.hom ≫
        (((Act).map g).toFunctor.map q).hom.iso.hom.hom.curve.hom := by
    rw [← h₁]
    exact hc
  have h₄ := congrArg (· ≫ pullback.fst (pullback.snd x.obj.of.obj.curve.toBase
    f.as.base.unop.left) g.as.base.unop.left ≫ pullback.fst x.obj.of.obj.curve.toBase
      f.as.base.unop.left) h₃
  refine Eq.trans ?_ ((h₄.symm.trans (Category.assoc _ _ _)).trans
    (congrArg (r.hom.iso.hom.hom.curve.hom ≫ ·) (pullbackLeftPullbackSndIso_inv_fst _ _ _)))
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (p.hom.iso.hom.hom.curve.hom ≫ ·) ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂.symm)).trans
    (Category.assoc _ _ _)

/-- The curve maps attached to a transformation into the action on marked maps compose. -/
theorem bigJFixed_label_comp {Q : Idx ⥤ᵖ Cat.{0, 1}} (α : Q ⟶ Act) {i j k : Idx} (f : i ⟶ j)
    (g : j ⟶ k) (l : i ⟶ k) (e : f ≫ g = l) (x : Q.obj i) (y : Q.obj j) (z : Q.obj k)
    (u : y ⟶ (Q.map f).toFunctor.obj x) (v : z ⟶ (Q.map g).toFunctor.obj y)
    (w : z ⟶ (Q.map l).toFunctor.obj x)
    (h : w ≫ (Q.mapComp' f g l e).hom.toNatTrans.app x = v ≫ (Q.map g).toFunctor.map u) :
    let q := (α.app j).toFunctor.map u ≫ (α.naturality f).hom.toNatTrans.app x
    let p := (α.app k).toFunctor.map v ≫ (α.naturality g).hom.toNatTrans.app y
    let r := (α.app k).toFunctor.map w ≫ (α.naturality l).hom.toNatTrans.app x
    tot[g, (α.app j).toFunctor.obj y, p] ≫ tot[f, (α.app i).toFunctor.obj x, q] =
      tot[l, (α.app i).toFunctor.obj x, r] :=
  bigJFixed_curve_comp A n P hP f g l e _ _ _ (bigJFixed_cell_comp α f g l e u v w h)

end Curve

section Label

variable {S Y : Scheme.{0}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{0}}
  (A : TargetPresheafAction sY 𝒢) (n : ℕ)
  (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
  (hP : ∀ (U : Over S) (g : 𝒢.obj (op U)) (X : MarkedMapObject sY U.hom n),
    P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A n U g).obj X))

set_option quotPrecheck false
local notation "q[" U "]" => 𝒢.singleObjSection.toFunctor.obj (op U)

/-- For a transformation from a trivial action to the action on marked maps, the curve maps given by
the labels are natural in the points, and the unit label gives the identity. -/
theorem bigJFixed_label_total {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (α : (trivialCoherentAction 𝒢 F).action ⟶ (restrictMarkedMapCoherentAction A n P hP).action) :
    let B := (restrictMarkedMapCoherentAction A n P hP).action
    let y := fun (U : Over S) (x : F.obj ⟨op U⟩) => (α.app ⟨q[U]⟩).toFunctor.obj x
    let φ := fun (U : Over S) (x : F.obj ⟨op U⟩) (g : 𝒢.obj (op U)) =>
      let b : q[U] ⟶ q[U] := ⟨𝟙 _, g⟩
      let a : y U x ⟶ (B.map b.toLoc).toFunctor.obj (y U x) :=
        (α.app ⟨q[U]⟩).toFunctor.map ((F.mapId ⟨op U⟩).inv.toNatTrans.app x) ≫
          (α.naturality b.toLoc).hom.toNatTrans.app x
      a.hom.iso.hom.hom.curve.hom ≫ pullback.fst (y U x).obj.of.obj.curve.toBase (𝟙 U.left)
    let r := fun {x z : F.CoGrothendieck} (h : x ⟶ z) =>
      let t : q[z.base] ⟶ q[x.base] := 𝒢.singleObjSection.toFunctor.map h.base.op
      let a : y x.base x.fiber ⟶ (B.map t.toLoc).toFunctor.obj (y z.base z.fiber) :=
        (α.app ⟨q[x.base]⟩).toFunctor.map h.fiber ≫
          (α.naturality t.toLoc).hom.toNatTrans.app z.fiber
      a.hom.iso.hom.hom.curve.hom ≫
        pullback.fst (y z.base z.fiber).obj.of.obj.curve.toBase h.base.left
    (∀ U x, φ U x 1 = 𝟙 _) ∧ ∀ {x z : F.CoGrothendieck} (h : x ⟶ z) (g : 𝒢.obj (op z.base)),
      φ x.base x.fiber (𝒢.map h.base.op g) ≫ r h = r h ≫ φ z.base z.fiber g := by
  intro B y φ r
  let Q := (trivialCoherentAction 𝒢 F).action
  let π := (Grothendieck.forget (deloopedPresheaf 𝒢)).toPseudofunctor
  let lab : ∀ {U V : Over S} (_ : U ⟶ V) (_ : 𝒢.obj (op U)), (q[V] ⟶ q[U]) := fun t m => ⟨t.op, m⟩
  have right : ∀ {U V : Over S} (t : U ⟶ V) (m : 𝒢.obj (op U)),
      lab t (1 : 𝒢.obj (op U)) ≫ lab (𝟙 U) m = lab t m := by
    intro U V t m
    have a := 𝒢.singleObjFiber_comp (lab t (1 : 𝒢.obj (op U))) (lab (𝟙 U) m)
    simp only [lab, Functor.singleObjFiber_mk, map_one, mul_one] at a
    refine Grothendieck.ext _ _ (Category.comp_id _) ?_
    rw [eqToHom_refl, Category.id_comp]
    rw [Functor.singleObjFiber_def] at a
    exact a
  have left : ∀ {U V : Over S} (t : U ⟶ V) (g : 𝒢.obj (op V)),
      lab (𝟙 V) g ≫ lab t (1 : 𝒢.obj (op U)) = lab t (𝒢.map t.op g) := by
    intro U V t g
    have a := 𝒢.singleObjFiber_comp (lab (𝟙 V) g) (lab t (1 : 𝒢.obj (op U)))
    simp only [lab, Functor.singleObjFiber_mk, one_mul] at a
    refine Grothendieck.ext _ _ (Category.id_comp _) ?_
    rw [eqToHom_refl, Category.id_comp]
    rw [Functor.singleObjFiber_def] at a
    exact a
  let Φ := fun {U V : Over S} (t : U ⟶ V) (m : 𝒢.obj (op U)) (ξ : F.obj ⟨op U⟩) (ζ : F.obj ⟨op V⟩)
      (u : ξ ⟶ (F.map t.op.toLoc).toFunctor.obj ζ) =>
    let a : y U ξ ⟶ (B.map (lab t m).toLoc).toFunctor.obj (y V ζ) :=
      (α.app ⟨q[U]⟩).toFunctor.map u ≫ (α.naturality (lab t m).toLoc).hom.toNatTrans.app ζ
    a.hom.iso.hom.hom.curve.hom ≫ pullback.fst (y V ζ).obj.of.obj.curve.toBase t.left
  -- first the label, then the point arrow
  have cr : ∀ {U V : Over S} (t : U ⟶ V) (m : 𝒢.obj (op U)) (ξ : F.obj ⟨op U⟩) (ζ : F.obj ⟨op V⟩)
      (u : ξ ⟶ (F.map t.op.toLoc).toFunctor.obj ζ),
      Φ (𝟙 U) m ξ ξ ((F.mapId ⟨op U⟩).inv.toNatTrans.app ξ) ≫ Φ t 1 ξ ζ u = Φ t m ξ ζ u := by
    intro U V t m ξ ζ u
    refine bigJFixed_label_comp A n P hP (Q := Q) α (i := ⟨q[V]⟩) (j := ⟨q[U]⟩) (k := ⟨q[U]⟩)
      (lab t 1).toLoc (lab (𝟙 U) m).toLoc (lab t m).toLoc
      (congrArg Quiver.Hom.toLoc (right t m)) ζ ξ ξ u ((F.mapId ⟨op U⟩).inv.toNatTrans.app ξ) u ?_
    have e₀ := Pseudofunctor.comp_mapComp'_eq_mapComp' π F (lab t 1).toLoc
      (lab (𝟙 U) m).toLoc (lab t m).toLoc (congrArg Quiver.Hom.toLoc (right t m))
    have e : (Q.mapComp' (lab t 1).toLoc (lab (𝟙 U) m).toLoc (lab t m).toLoc
        (congrArg Quiver.Hom.toLoc (right t m))).hom.toNatTrans.app ζ =
        (F.mapId ⟨op U⟩).inv.toNatTrans.app ((F.map t.op.toLoc).toFunctor.obj ζ) :=
      (congrArg (fun i => i.hom.toNatTrans.app ζ) e₀).trans
        (F.mapComp'_comp_id_hom_app t.op.toLoc ζ)
    exact (congrArg (u ≫ ·) e).trans ((F.mapId ⟨op U⟩).inv.toNatTrans.naturality u)
  -- first the point arrow, then the label
  have cl : ∀ {U V : Over S} (t : U ⟶ V) (g : 𝒢.obj (op V)) (ξ : F.obj ⟨op U⟩) (ζ : F.obj ⟨op V⟩)
      (u : ξ ⟶ (F.map t.op.toLoc).toFunctor.obj ζ),
      Φ t 1 ξ ζ u ≫ Φ (𝟙 V) g ζ ζ ((F.mapId ⟨op V⟩).inv.toNatTrans.app ζ) =
        Φ t (𝒢.map t.op g) ξ ζ u := by
    intro U V t g ξ ζ u
    refine bigJFixed_label_comp A n P hP (Q := Q) α (i := ⟨q[V]⟩) (j := ⟨q[V]⟩) (k := ⟨q[U]⟩)
      (lab (𝟙 V) g).toLoc (lab t 1).toLoc (lab t (𝒢.map t.op g)).toLoc
      (congrArg Quiver.Hom.toLoc (left t g)) ζ ζ ξ ((F.mapId ⟨op V⟩).inv.toNatTrans.app ζ) u u ?_
    have e₀ := Pseudofunctor.comp_mapComp'_eq_mapComp' π F (lab (𝟙 V) g).toLoc
      (lab t 1).toLoc (lab t (𝒢.map t.op g)).toLoc (congrArg Quiver.Hom.toLoc (left t g))
    have e : (Q.mapComp' (lab (𝟙 V) g).toLoc (lab t 1).toLoc (lab t (𝒢.map t.op g)).toLoc
        (congrArg Quiver.Hom.toLoc (left t g))).hom.toNatTrans.app ζ =
        (F.map t.op.toLoc).toFunctor.map ((F.mapId ⟨op V⟩).inv.toNatTrans.app ζ) :=
      (congrArg (fun i => i.hom.toNatTrans.app ζ) e₀).trans
        (F.mapComp'_id_comp_hom_app t.op.toLoc ζ)
    exact congrArg (u ≫ ·) e
  refine ⟨fun U x => ?_, fun {x z} h g => ?_⟩
  · change Φ (𝟙 U) 1 x x ((F.mapId ⟨op U⟩).inv.toNatTrans.app x) = 𝟙 _
    have hh := cr (𝟙 U) 1 x x ((F.mapId ⟨op U⟩).inv.toNatTrans.app x)
    have : IsIso (Φ (𝟙 U) 1 x x ((F.mapId ⟨op U⟩).inv.toNatTrans.app x)) := by
      let a : y U x ⟶ (B.map (lab (𝟙 U) 1).toLoc).toFunctor.obj (y U x) :=
        (α.app ⟨q[U]⟩).toFunctor.map ((F.mapId ⟨op U⟩).inv.toNatTrans.app x) ≫
          (α.naturality (lab (𝟙 U) 1).toLoc).hom.toNatTrans.app x
      have : IsIso a.hom.iso.hom.hom.curve.hom :=
        ⟨⟨a.hom.iso.inv.hom.curve.hom, MarkedMapPrestack.curve_hom_inv a.hom,
          MarkedMapPrestack.curve_inv_hom a.hom⟩⟩
      have fst : IsIso (pullback.fst (y U x).obj.of.obj.curve.toBase (𝟙 U.left)) := inferInstance
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ this fst
    exact (cancel_epi _).mp (hh.trans (Category.comp_id _).symm)
  · exact (cr h.base (𝒢.map h.base.op g) x.fiber z.fiber h.fiber).trans
      (cl h.base g x.fiber z.fiber h.fiber).symm

end Label

end HodgeAtoms
