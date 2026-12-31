module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivial_torsor_chart_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.pullback_2
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.trivialized_hom

/-!
# Points of the torsors in the total category of a quotient stack

An object of the total category of `[B/A]` is an `A`-torsor with a map to `B` over an object `U` of
the site. Its points are the sections of the torsor over `U`. A map of the total category carries a
point of its source to a point of its target if it sends the first to the restriction of the second.
Maps out of a trivial torsor are determined by the point to which they carry the origin.
-/

public section

universe w v u

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option hygiene false in
local notation "SectionsOf(" B ")" =>
  ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).comp
    (catObjectULift.{max u v})).comp (catULift.{max u v})

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}

/-- A point of an object of the total category of `[B/A]`: a section of its torsor over the base. -/
structure QuotientPoint (y : (abelianQuotientStack J A B d).CoGrothendieck) : Type w where
  /-- The section of the torsor over the base. -/
  val : (show sliceQuotientObjects J A B d y.base from y.fiber).torsor.sheaf.obj.obj
    (op (Over.mk (𝟙 y.base)))

/-- The point `p` has image `b` under the map of the torsor to `B`. -/
structure QuotientPoint.HasValue {y : (abelianQuotientStack J A B d).CoGrothendieck}
    (p : QuotientPoint y) (b : B.obj.obj (op y.base)) : Prop where
  /-- The map to `B` sends the point to `b`. -/
  eq : (show sliceQuotientObjects J A B d y.base from y.fiber).toB (Over.mk (𝟙 y.base)) p.val = b

/-- The map `m` carries the point `p` of its source to the point `p'` of its target: the map of
torsors over the base of the source sends `p` to the restriction of `p'`. -/
structure QuotientPoint.MapsTo {y y' : (abelianQuotientStack J A B d).CoGrothendieck}
    (m : y ⟶ y') (p : QuotientPoint y) (p' : QuotientPoint y') : Prop where
  /-- The map of torsors sends `p` to the restriction of `p'`. -/
  eq : (QuotientIso.toIso (x := (show sliceQuotientObjects J A B d y.base from y.fiber))
      (y := QuotientObject.pullback J A B d m.base y'.fiber) m.fiber).hom.hom.hom.app
        (op (Over.mk (𝟙 y.base))) p.val =
    (show sliceQuotientObjects J A B d y'.base from y'.fiber).torsor.sheaf.obj.map
      (Over.homMk m.base ((Category.comp_id _).trans (Category.id_comp _).symm) :
        (Over.map m.base).obj (Over.mk (𝟙 y.base)) ⟶ Over.mk (𝟙 y'.base)).op p'.val

/-- If `m` carries `p` to `p'`, the value of `p` is the restriction of the value of `p'`. -/
theorem QuotientPoint.MapsTo.restrict_value {y y' : (abelianQuotientStack J A B d).CoGrothendieck}
    {m : y ⟶ y'} {p : QuotientPoint y} {p' : QuotientPoint y'} (h : MapsTo m p p')
    {b : B.obj.obj (op y'.base)} (hb : p'.HasValue b) :
    p.HasValue (B.obj.map m.base.op b) := by
  refine ⟨(QuotientIso.compatible (x := (show sliceQuotientObjects J A B d y.base from y.fiber))
    (y := QuotientObject.pullback J A B d m.base y'.fiber) m.fiber
      (Over.mk (𝟙 y.base)) p.val).symm.trans ?_⟩
  refine (congrArg ((QuotientObject.pullback J A B d m.base y'.fiber).toB _) h.eq).trans ?_
  refine ((show sliceQuotientObjects J A B d y'.base from y'.fiber).toB_natural
    (Over.homMk m.base ((Category.comp_id _).trans (Category.id_comp _).symm) :
      (Over.map m.base).obj (Over.mk (𝟙 y.base)) ⟶ Over.mk (𝟙 y'.base)) p'.val).symm.trans ?_
  exact congrArg (B.obj.map m.base.op) hb.eq

/-- Maps which carry points compose. -/
theorem QuotientPoint.MapsTo.comp {y y' y'' : (abelianQuotientStack J A B d).CoGrothendieck}
    {m : y ⟶ y'} {n : y' ⟶ y''} {p : QuotientPoint y} {p' : QuotientPoint y'}
    {p'' : QuotientPoint y''} (h : MapsTo m p p') (h' : MapsTo n p' p'') :
    MapsTo (m ≫ n) p p'' := by
  let evaluate {U : C} {y z : sliceQuotientObjects J A B d U} (f : y ⟶ z)
      (W : (Over U)ᵒᵖ) (p : y.torsor.sheaf.obj.obj W) : z.torsor.sheaf.obj.obj W :=
    f.toIso.hom.hom.hom.app W p
  let P : sliceQuotientObjects J A B d y''.base := y''.fiber
  let W := op (Over.mk (𝟙 y.base))
  let W' := op (Over.mk (𝟙 y'.base))
  let W'' := op (Over.mk (𝟙 y''.base))
  let r : (Over.map m.base).obj W.unop ⟶ W'.unop :=
    Over.homMk m.base ((Category.comp_id _).trans (Category.id_comp _).symm)
  let r' : (Over.map n.base).obj W'.unop ⟶ W''.unop :=
    Over.homMk n.base ((Category.comp_id _).trans (Category.id_comp _).symm)
  let k := (QuotientObject.pullbackCompIso J A B d m.base n.base).app P
  have hk (V : (Over y.base)ᵒᵖ) (t) : evaluate k.hom V t =
      P.torsor.sheaf.obj.map ((Over.mapComp m.base n.base).inv.app V.unop).op t := rfl
  have hkinv (V : (Over y.base)ᵒᵖ) (t) : evaluate k.hom V (evaluate k.inv V t) = t :=
    congrArg (fun f => evaluate f V t) k.inv_hom_id
  have hkinj (V : (Over y.base)ᵒᵖ) (t t') (h : evaluate k.hom V t = evaluate k.hom V t') :
      t = t' := by
    have h' : ∀ s, evaluate k.inv V (evaluate k.hom V s) = s := fun s =>
      congrArg (fun f => evaluate f V s) k.hom_inv_id
    rw [← h' t, h, h' t']
  have h3 : evaluate (y := (show sliceQuotientObjects J A B d y'.base from y'.fiber))
      (z := QuotientObject.pullback J A B d n.base P) n.fiber
        (op ((Over.map m.base).obj W.unop))
        ((show sliceQuotientObjects J A B d y'.base from y'.fiber).torsor.sheaf.obj.map r.op p'.val) =
      P.torsor.sheaf.obj.map ((Over.map n.base).map r).op (P.torsor.sheaf.obj.map r'.op p''.val) :=
    (ConcreteCategory.congr_hom ((QuotientIso.toIso
      (x := (show sliceQuotientObjects J A B d y'.base from y'.fiber))
      (y := QuotientObject.pullback J A B d n.base P) n.fiber).hom.hom.hom.naturality r.op)
        p'.val).trans (congrArg (P.torsor.sheaf.obj.map ((Over.map n.base).map r).op) h'.eq)
  refine ⟨?_⟩
  change evaluate k.inv W (evaluate (z := QuotientObject.pullback J A B d n.base P) n.fiber
    (op ((Over.map m.base).obj W.unop)) (evaluate
      (y := (show sliceQuotientObjects J A B d y.base from y.fiber))
      (z := QuotientObject.pullback J A B d m.base y'.fiber) m.fiber W p.val)) = _
  refine hkinj W _ _ ((hkinv W _).trans ?_)
  refine (congrArg (evaluate (z := QuotientObject.pullback J A B d n.base P) n.fiber _) h.eq).trans ?_
  refine h3.trans (Eq.trans ?_ (hk W _).symm)
  refine (ConcreteCategory.congr_hom (P.torsor.sheaf.obj.map_comp _ _) p''.val).symm.trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (P.torsor.sheaf.obj.map_comp _ _) p''.val)
  refine congrArg (fun m => P.torsor.sheaf.obj.map m p''.val) (Quiver.Hom.unop_inj ?_)
  refine Over.OverMorphism.ext ?_
  exact (Category.id_comp (m.base ≫ n.base)).symm

/-- The trivial torsors of the sections of `B` have origins: points with the given values, carried to
each other by the maps of sections. A map from the trivial torsor of a section `z` to any object is
determined by its base and by the point to which it carries the origin, and every point whose value
restricts to `z` occurs. -/
theorem exists_chart_origin (χ : SectionsOf(B) ⟶ abelianQuotientStack J A B d)
    (T : TrivialTorsorChartData J A B d χ) :
    ∃ o : ∀ z : Pseudofunctor.CoGrothendieck SectionsOf(B),
        QuotientPoint ((Pseudofunctor.CoGrothendieck.map χ).obj z),
      (∀ z, (o z).HasValue (pt (B.obj ⋙ forget AddCommGrpCat) (T := z.base) (show ULift.{max u v}
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).obj
          ⟨op z.base⟩) from z.fiber).down)) ∧
      (∀ {z z' : Pseudofunctor.CoGrothendieck SectionsOf(B)} (n : z ⟶ z'),
        QuotientPoint.MapsTo ((Pseudofunctor.CoGrothendieck.map χ).map n) (o z) (o z')) ∧
      ∀ (z : Pseudofunctor.CoGrothendieck SectionsOf(B))
        (y : (abelianQuotientStack J A B d).CoGrothendieck) (g : z.base ⟶ y.base)
        (p : QuotientPoint y) (b : B.obj.obj (op y.base)), p.HasValue b →
        B.obj.map g.op b = pt (B.obj ⋙ forget AddCommGrpCat) (T := z.base) (show ULift.{max u v}
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).obj
            ⟨op z.base⟩) from z.fiber).down →
        ∃! m : (Pseudofunctor.CoGrothendieck.map χ).obj z ⟶ y,
          m.base = g ∧ QuotientPoint.MapsTo m (o z) p := by
  let evaluate {U : C} {y z : sliceQuotientObjects J A B d U} (f : y ⟶ z)
      (W : (Over U)ᵒᵖ) (p : y.torsor.sheaf.obj.obj W) : z.torsor.sheaf.obj.obj W :=
    f.toIso.hom.hom.hom.app W p
  let origin (U : C) (b : SectionsOf(B).obj ⟨op U⟩) (W : (Over U)ᵒᵖ) :
      (show sliceQuotientObjects J A B d U from
        (χ.app ⟨op U⟩).toFunctor.obj b).torsor.sheaf.obj.obj W :=
    (T.trivialization U b).iso.hom.hom.hom.app W
      (abelianSheafToGrpSheafObjEquiv (A.over U) W 1)
  have origin_toB (U : C) (b : SectionsOf(B).obj ⟨op U⟩) :
      (show sliceQuotientObjects J A B d U from (χ.app ⟨op U⟩).toFunctor.obj b).toB
        (Over.mk (𝟙 U)) (origin U b (op (Over.mk (𝟙 U)))) = pt (B.obj ⋙ forget AddCommGrpCat) (T := U) (show ULift.{max u v}
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).obj
          ⟨op U⟩) from b).down := by
    refine ((T.trivialization U b).toB_eq (Over.mk (𝟙 U)) 0).trans ?_
    rw [map_zero, zero_add]
    change B.obj.map (𝟙 U).op _ = _
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  have origin_map (U : C) (b : SectionsOf(B).obj ⟨op U⟩) {W W' : (Over U)ᵒᵖ} (f : W ⟶ W') :
      (show sliceQuotientObjects J A B d U from
        (χ.app ⟨op U⟩).toFunctor.obj b).torsor.sheaf.obj.map f (origin U b W) =
        origin U b W' := by
    have h := (Sheaf.Torsor.trivialHomEquiv _ (T.trivialization U b).iso.hom).property f
    rw [Sheaf.Torsor.trivialHomEquiv_apply_coe, Sheaf.Torsor.trivialHomEquiv_apply_coe] at h
    simpa only [origin, map_one] using h
  have origin_hom (U : C) (b c : SectionsOf(B).obj ⟨op U⟩) (h : b ⟶ c) (W : (Over U)ᵒᵖ) :
      evaluate ((χ.app ⟨op U⟩).toFunctor.map h) W (origin U b W) = origin U c W := by
    let b' := (show ULift.{max u v} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1}
      (B.obj ⋙ forget AddCommGrpCat)).obj ⟨op U⟩) from b).down
    let c' := (show ULift.{max u v} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1}
      (B.obj ⋙ forget AddCommGrpCat)).obj ⟨op U⟩) from c).down
    have h' := (show ULift.{max u v} (b' ⟶ c') from h).down
    obtain rfl : b = c := ULift.ext (ULift.ext (Discrete.ext (hom_eq _ h')))
    have hsub : Subsingleton (b ⟶ b) := by
      change Subsingleton (ULift.{max u v} (b' ⟶ b'))
      have := instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
        (B.obj ⋙ forget AddCommGrpCat) b' b'
      infer_instance
    obtain rfl : h = 𝟙 b := hsub.elim _ _
    erw [CategoryTheory.Functor.map_id]
    rfl
  refine ⟨fun z => ⟨origin z.base z.fiber (op (Over.mk (𝟙 z.base)))⟩,
    fun z => ⟨origin_toB z.base z.fiber⟩, fun {z z'} n => ⟨?_⟩, fun z y g p b hb hg => ?_⟩
  · let W := op (Over.mk (𝟙 z.base))
    let c := (SectionsOf(B).map n.base.op.toLoc).toFunctor.obj z'.fiber
    let q := (χ.naturality n.base.op.toLoc).hom.toNatTrans.app z'.fiber
    have h1 : evaluate ((χ.app ⟨op z.base⟩).toFunctor.map n.fiber) W
        (origin z.base z.fiber W) = origin z.base c W := origin_hom _ _ _ _ _
    have h2 : evaluate (z := QuotientObject.pullback J A B d n.base
          ((χ.app ⟨op z'.base⟩).toFunctor.obj z'.fiber)) q W (origin z.base c W) =
        origin z'.base z'.fiber (op ((Over.map n.base).obj W.unop)) :=
      T.naturality n.base z'.fiber W
    change evaluate (z := QuotientObject.pullback J A B d n.base
      ((χ.app ⟨op z'.base⟩).toFunctor.obj z'.fiber)) q W
        (evaluate ((χ.app ⟨op z.base⟩).toFunctor.map n.fiber) W (origin z.base z.fiber W)) = _
    rw [h1, h2]
    exact (origin_map z'.base z'.fiber _).symm
  · let P : sliceQuotientObjects J A B d y.base := y.fiber
    let r : (Over.map g).obj (Over.mk (𝟙 z.base)) ⟶ Over.mk (𝟙 y.base) :=
      Over.homMk g ((Category.comp_id _).trans (Category.id_comp _).symm)
    obtain ⟨f, hf, hfu⟩ := existsUnique_hom_of_trivialization J A B d z.base _
      (QuotientObject.pullback J A B d g P) _ (T.trivialization z.base z.fiber)
      (P.torsor.sheaf.obj.map r.op p.val)
      ((P.toB_natural r p.val).symm.trans ((congrArg (B.obj.map g.op) hb.eq).trans hg))
    refine ⟨⟨g, f⟩, ⟨rfl, ⟨hf⟩⟩, ?_⟩
    rintro ⟨g', f'⟩ ⟨h1, h2⟩
    obtain rfl : g' = g := h1
    exact congrArg (fun t => (⟨g', t⟩ : (Pseudofunctor.CoGrothendieck.map χ).obj z ⟶ y))
      (hfu f' h2.eq)

end HodgeAtoms.Stack
