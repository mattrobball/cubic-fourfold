module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.point_lift_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.point_lift_comp

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w v₁ u₁ v₂ u₂
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section General
variable {C : Type u₁} [Category.{v₁} C] (E : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w})

/-- The inverse unit of `E` at `x`, as an arrow of the total category over the identity. -/
private def unitArrow (x : E.CoGrothendieck) :
    x ⟶ (CoGrothendieck.ι E x.base).obj ((E.map (𝟙 ⟨op x.base⟩)).toFunctor.obj x.fiber) :=
  (CoGrothendieck.ι E x.base).map ((E.mapId ⟨op x.base⟩).inv.toNatTrans.app x.fiber)

/-- Move two transports across a commuting square. -/
private theorem eqToHom_shuffle {D : Type*} [Category* D] {a b c b' c' : D} {f : a ⟶ b} {x : b ⟶ c}
    {y : a ⟶ b'} {d' : D} {m : c' ⟶ d'} {e : b' = c'} {e' : d' = c}
    (h : f ≫ x = y ≫ eqToHom e ≫ m ≫ eqToHom e') :
    (y ≫ eqToHom e) ≫ m = f ≫ (x ≫ eqToHom e'.symm) := by
  subst e; subst e'; simpa using h.symm

/-- An arrow followed by a vertical unit arrow, computed on the fibre. -/
private theorem comp_vert_fiber {a : E.CoGrothendieck} {T : C} {d d' : E.obj ⟨op T⟩}
    (f : a ⟶ (⟨T, d⟩ : E.CoGrothendieck)) (ψ : d ⟶ d') :
    f ≫ (⟨𝟙 T, ψ ≫ (E.mapId ⟨op T⟩).inv.toNatTrans.app d'⟩ :
        (⟨T, d⟩ : E.CoGrothendieck) ⟶ ⟨T, d'⟩) =
      ⟨f.base, f.fiber ≫ (E.map f.base.op.toLoc).toFunctor.map ψ⟩ := by
  have h : (E.mapId ⟨op T⟩).inv.toNatTrans.app d' ≫
      (E.mapId ⟨op T⟩).hom.toNatTrans.app d' = 𝟙 _ := by
    rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app]
  have h' := congrArg (E.map f.base.op.toLoc).toFunctor.map h
  rw [Functor.map_comp] at h'
  refine CoGrothendieck.Hom.ext _ _ (Category.comp_id _) ?_
  simp [E.mapComp_id_left_inv_app, Bicategory.Strict.leftUnitor_eqToIso,
    PrelaxFunctor.map₂_eqToHom, reassoc_of% h']

/-- A vertical unit arrow followed by an arrow, computed on the fibre. -/
private theorem vert_comp_fiber {b : E.CoGrothendieck} {T : C} {d d' : E.obj ⟨op T⟩}
    (ψ : d ⟶ d') (g : (⟨T, d'⟩ : E.CoGrothendieck) ⟶ b) :
    (⟨𝟙 T, ψ ≫ (E.mapId ⟨op T⟩).inv.toNatTrans.app d'⟩ :
        (⟨T, d⟩ : E.CoGrothendieck) ⟶ ⟨T, d'⟩) ≫ g = ⟨g.base, ψ ≫ g.fiber⟩ := by
  have h := CoGrothendieck.Hom.congr (Category.id_comp g)
  refine CoGrothendieck.Hom.ext _ _ (Category.id_comp _) ?_
  simp only [CoGrothendieck.categoryStruct_comp_fiber, CoGrothendieck.categoryStruct_id_fiber,
    CoGrothendieck.categoryStruct_id_base, Category.assoc] at h ⊢
  exact congrArg (fun t => ψ ≫ t) h

/-- Naturality of the unit arrow in every arrow of the total category. -/
private theorem unitArrow_naturality {a b : E.CoGrothendieck} (f : a ⟶ b)
    (c : (E.map (𝟙 ⟨op a.base⟩)).toFunctor.obj a.fiber ⟶
      (E.map f.base.op.toLoc).toFunctor.obj ((E.map (𝟙 ⟨op b.base⟩)).toFunctor.obj b.fiber))
    (hc : c = (E.map (𝟙 ⟨op a.base⟩)).toFunctor.map f.fiber ≫
      (E.mapId ⟨op a.base⟩).hom.toNatTrans.app _ ≫
      (E.map f.base.op.toLoc).toFunctor.map ((E.mapId ⟨op b.base⟩).inv.toNatTrans.app b.fiber)) :
    f ≫ unitArrow E b = unitArrow E a ≫
      (⟨f.base, c⟩ : (CoGrothendieck.ι E a.base).obj ((E.map (𝟙 ⟨op a.base⟩)).toFunctor.obj a.fiber) ⟶
      (CoGrothendieck.ι E b.base).obj ((E.map (𝟙 ⟨op b.base⟩)).toFunctor.obj b.fiber)) := by
  have hn := (E.mapId ⟨op a.base⟩).hom.toNatTrans.naturality f.fiber
  have h : (E.mapId ⟨op a.base⟩).inv.toNatTrans.app a.fiber ≫
        (E.mapId ⟨op a.base⟩).hom.toNatTrans.app a.fiber = 𝟙 _ := by
    rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app]
  refine (comp_vert_fiber E (T := b.base) (d := b.fiber) f _).trans
    (Eq.trans ?_ (vert_comp_fiber E _ _).symm)
  have key : f.fiber ≫ (E.map f.base.op.toLoc).toFunctor.map
      ((E.mapId ⟨op b.base⟩).inv.toNatTrans.app b.fiber) =
      (E.mapId ⟨op a.base⟩).inv.toNatTrans.app a.fiber ≫ c := by
    subst hc
    refine Eq.trans ?_ (congrArg (fun t => (E.mapId ⟨op a.base⟩).inv.toNatTrans.app a.fiber ≫ t)
      ((reassoc_of% hn) _).symm)
    exact ((reassoc_of% h) _).symm
  dsimp only
  rw [key]

/-- Identity comparison of a restriction along an ordinary functor. -/
private theorem comp_toPseudofunctor_mapId' {D D' : Type*} [Category* D] [Category* D']
    (H : D ⥤ D') (F : LocallyDiscrete D' ⥤ᵖ Cat.{v, w})
    {x : LocallyDiscrete D} (p : x ⟶ x) (h : p = 𝟙 x) :
    (H.toPseudofunctor.comp F).mapId' p h =
      F.mapId' (H.toPseudofunctor.map p)
        (by subst h; exact LocallyDiscrete.eq_of_hom (H.toPseudofunctor.mapId x).hom) := by
  subst h
  ext x
  simp [mapId']
  exact (Category.id_comp _).trans (congrArg (fun t => (F.map₂ t).toNatTrans.app x ≫
    (F.mapId _).hom.toNatTrans.app x) (Subsingleton.elim _ _))

/-- The two unit comparisons at a composite with an identity. -/
private theorem mapComp'_unit_square {D' : Type*} [Category* D'] (F : LocallyDiscrete D' ⥤ᵖ Cat.{v, w})
    {x y : LocallyDiscrete D'} (p r : x ⟶ y) (h : p ≫ 𝟙 y = r) (h' : 𝟙 x ≫ p = r) (X : F.obj x) :
    (F.mapComp' p (𝟙 y) r h).inv.toNatTrans.app X ≫ (F.mapComp' (𝟙 x) p r h').hom.toNatTrans.app X =
      (F.mapId' (𝟙 y) rfl).hom.toNatTrans.app ((F.map p).toFunctor.obj X) ≫
        (F.map p).toFunctor.map ((F.mapId' (𝟙 x) rfl).inv.toNatTrans.app X) := by
  obtain rfl : p = r := (Bicategory.Strict.comp_id p).symm.trans h
  rw [mapComp'_comp_id_inv_app, mapComp'_id_comp_hom_app, mapId'_eq_mapId, mapId'_eq_mapId]

end General

section Point
variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] (G : Grp C)

/-- Forget the point over `G` of an object of the total category over the slice. -/
private abbrev dropPoint (B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{v, w})
    (a : (((Over.forget G.X).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor).toPseudofunctor.comp
      B).CoGrothendieck) :
    ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck :=
  ⟨a.base.left, a.fiber⟩

/-- Forget the point over `G` of an arrow. -/
private abbrev dropPointMap (B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{v, w})
    {a b : (((Over.forget G.X).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor).toPseudofunctor.comp
      B).CoGrothendieck} (f : a ⟶ b) : dropPoint G B a ⟶ dropPoint G B b :=
  ⟨f.base.left, f.fiber⟩

/-- The point functor of the trivial action is the unit twist, on arrows. -/
private theorem pointFunctor_trivial_naturality (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w})
    {a b : (((Over.forget G.X).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor).toPseudofunctor.comp
      (trivialCoherentAction (yonedaGrp.obj G) F).action).CoGrothendieck} (f : a ⟶ b) :
    dropPointMap G _ f ≫ unitArrow _ (dropPoint G _ b) =
      unitArrow _ (dropPoint G _ a) ≫
        (coherentActionPointFunctor G (trivialCoherentAction (yonedaGrp.obj G) F).action).map f := by
  refine unitArrow_naturality _ (a := dropPoint G _ a) (b := dropPoint G _ b) (dropPointMap G _ f)
    ((CoGrothendieck.map (mapNatTrans _ (coherentActionPointLabel G))).map f).fiber ?_
  rw [CoGrothendieck.map_map_fiber, mapNatTrans_naturality, isoMapOfCommSq_eq _ _ _ rfl]
  refine congrArg (fun t => ((trivialCoherentAction (yonedaGrp.obj G) F).action.map
    ((coherentActionPointLabel G).app (op a.base)).toLoc).toFunctor.map f.fiber ≫ t) ?_
  rw [← mapId'_eq_mapId, ← mapId'_eq_mapId, comp_toPseudofunctor_mapId', comp_toPseudofunctor_mapId']
  dsimp only [trivialCoherentAction]
  rw [comp_toPseudofunctor_mapId', comp_toPseudofunctor_mapId', compToPseudofunctor_mapComp',
    compToPseudofunctor_mapComp']
  exact mapComp'_unit_square F f.base.left.op.toLoc (f.base.left.op.toLoc ≫ 𝟙 _) rfl
    ((Bicategory.Strict.id_comp _).trans (Bicategory.Strict.comp_id _).symm) b.fiber

/-- The point functor of the trivial action is the unit twist, on objects. -/
private theorem pointFunctor_trivial_obj (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w})
    (a : (((Over.forget G.X).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor).toPseudofunctor.comp
      (trivialCoherentAction (yonedaGrp.obj G) F).action).CoGrothendieck) :
    (coherentActionPointFunctor G (trivialCoherentAction (yonedaGrp.obj G) F).action).obj a =
      (CoGrothendieck.ι _ (dropPoint G _ a).base).obj
        ((((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp
          (trivialCoherentAction (yonedaGrp.obj G) F).action).map
          (𝟙 ⟨op (dropPoint G _ a).base⟩)).toFunctor.obj (dropPoint G _ a).fiber) := rfl

/-- Naturality for the trivial point functor, with the object identifications written out. -/
private theorem pointFunctor_trivial_naturality' (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w})
    (a b : (((Over.forget G.X).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor).toPseudofunctor.comp
      (trivialCoherentAction (yonedaGrp.obj G) F).action).CoGrothendieck) (f : a ⟶ b) :
    dropPointMap G _ f ≫ unitArrow _ (dropPoint G _ b) =
      unitArrow _ (dropPoint G _ a) ≫ eqToHom (pointFunctor_trivial_obj G F a).symm ≫
        (coherentActionPointFunctor G (trivialCoherentAction (yonedaGrp.obj G) F).action).map f ≫
          eqToHom (pointFunctor_trivial_obj G F b) := by
  have hr : ∀ {D : Type _} [Category D] {x x' y y' : D} (e : x = x') (e' : y = y') (m : x' ⟶ y)
      (m' : x ⟶ y'), HEq m m' → m' = eqToHom e ≫ m ≫ eqToHom e' := by
    intro D _ x x' y y' e e' m m' h
    subst e; subst e'; simpa using (eq_of_heq h).symm
  exact (pointFunctor_trivial_naturality G F f).trans
    (congrArg (fun t => unitArrow _ (dropPoint G _ a) ≫ t) (hr _ _ _ _ HEq.rfl))

end Point

local notation "OnBase" Y:max => StackOver.ofSlice (Y).val (Y).property.1 (Y).property.2
variable {S : Scheme.{u}} (G : Grp (Over S))

/-- The unit arrow is natural for any action whose point functor is the unit twist. -/
private theorem action_map_of_point (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (hobj : ∀ a, (coherentActionPointFunctor G A.action).obj a =
      (CoGrothendieck.ι _ (dropPoint G A.action a).base).obj
        ((((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A.action).map
          (𝟙 ⟨op (dropPoint G A.action a).base⟩)).toFunctor.obj (dropPoint G A.action a).fiber))
    (hmap : ∀ (a b) (f : a ⟶ b),
      dropPointMap G A.action f ≫ unitArrow _ (dropPoint G A.action b) =
      unitArrow _ (dropPoint G A.action a) ≫ eqToHom (hobj a).symm ≫
        (coherentActionPointFunctor G A.action).map f ≫ eqToHom (hobj b))
    (V : Scheme.{u})
    {z z' : (groupSchemeActionProduct G.X (OnBase X)).X.toSchPseudofunctor.obj ⟨op V⟩}
    (u : z ⟶ z')
    (hz : (((coherentActionMorphism A).left.app ⟨op V⟩).toFunctor.obj z).1 =
      (CoGrothendieck.ι X.val (((groupSchemeActionProjectionPseudofunctor G.X (OnBase X)).app
        ⟨op V⟩).toFunctor.obj z).1.base).obj ((X.val.map (𝟙 ⟨op _⟩)).toFunctor.obj
          (((groupSchemeActionProjectionPseudofunctor G.X (OnBase X)).app
        ⟨op V⟩).toFunctor.obj z).1.fiber))
    (hz' : (((coherentActionMorphism A).left.app ⟨op V⟩).toFunctor.obj z').1 =
      (CoGrothendieck.ι X.val (((groupSchemeActionProjectionPseudofunctor G.X (OnBase X)).app
        ⟨op V⟩).toFunctor.obj z').1.base).obj ((X.val.map (𝟙 ⟨op _⟩)).toFunctor.obj
          (((groupSchemeActionProjectionPseudofunctor G.X (OnBase X)).app
        ⟨op V⟩).toFunctor.obj z').1.fiber)) :
    (((groupSchemeActionProjectionPseudofunctor G.X (OnBase X)).app ⟨op V⟩).toFunctor.map u).1 ≫
      unitArrow X.val (((groupSchemeActionProjectionPseudofunctor G.X (OnBase X)).app
        ⟨op V⟩).toFunctor.obj z').1 =
    unitArrow X.val (((groupSchemeActionProjectionPseudofunctor G.X (OnBase X)).app
        ⟨op V⟩).toFunctor.obj z).1 ≫ eqToHom hz.symm ≫
        (((coherentActionMorphism A).left.app ⟨op V⟩).toFunctor.map u).1 ≫ eqToHom hz' := by
  obtain ⟨X, hG, hS⟩ := X
  obtain ⟨B, hB⟩ := A
  dsimp only at hB
  subst hB
  exact hmap (⟨Over.mk (sliceExtensionActionGroupPoint hG hS V z), z.snd.1.fiber⟩)
    (⟨Over.mk (sliceExtensionActionGroupPoint hG hS V z'), z'.snd.1.fiber⟩)
    ⟨Over.homMk u.snd.1.base (sliceExtensionActionGroupPoint_comp hG hS V u), u.snd.1.fiber⟩

/-- For the trivial coherent action, the inverse unit of `F` carries the projection of an
arrow of the action product to its image under the action morphism. -/
theorem coherentActionMorphism_trivial_map (F : FppfSliceStack S) (V : Scheme.{u})
    {z z' : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩}
    (u : z ⟶ z') :
(((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
          ⟨op V⟩).toFunctor.map u).1 ≫
        (CoGrothendieck.ι F.val ((sliceExtensionTotalComparison F.val).obj
          ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).obj
            (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
              ⟨op V⟩).toFunctor.obj z'))).base).map
        ((F.val.mapId ⟨op ((sliceExtensionTotalComparison F.val).obj
          ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).obj
            (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
              ⟨op V⟩).toFunctor.obj z'))).base⟩).inv.toNatTrans.app
          ((sliceExtensionTotalComparison F.val).obj
            ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).obj
              (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
                ⟨op V⟩).toFunctor.obj z'))).fiber) =
      (CoGrothendieck.ι F.val ((sliceExtensionTotalComparison F.val).obj
          ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).obj
            (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
              ⟨op V⟩).toFunctor.obj z))).base).map
        ((F.val.mapId ⟨op ((sliceExtensionTotalComparison F.val).obj
          ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).obj
            (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
              ⟨op V⟩).toFunctor.obj z))).base⟩).inv.toNatTrans.app
          ((sliceExtensionTotalComparison F.val).obj
            ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).obj
              (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
                ⟨op V⟩).toFunctor.obj z))).fiber) ≫
        (eqToHom (coherentActionMorphism_trivial_obj G F V z).symm ≫
          (((coherentActionMorphism (trivialCoherentAction (yonedaGrp.obj G) F.val)).left.app
            ⟨op V⟩).toFunctor.map u).1 ≫ eqToHom (coherentActionMorphism_trivial_obj G F V z')) := by
  have h := action_map_of_point G F (trivialCoherentAction (yonedaGrp.obj G) F.val)
    (pointFunctor_trivial_obj G F.val) (pointFunctor_trivial_naturality' G F.val) V u
    (coherentActionMorphism_trivial_obj G F V z) (coherentActionMorphism_trivial_obj G F V z')
  exact h

open HodgeAtoms.Nodes.def.stack_layer.slice_extension
local notation "sliceCart[" F ", " h ", " a "]" =>
  (let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
   let x : (F).obj ⟨op (Over.mk (SliceExtension.g a))⟩ :=
     (SliceExtension.base_eq a).symm ▸ (a).1.fiber
   let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f
   (Eq.mp (congrArg (fun b => d ⟶ Subtype.val b) (SliceExtension.mk_eta a))
     (Pseudofunctor.CoGrothendieck.cartesianLift x f) : d ⟶ Subtype.val a))

/-- The naturality cell followed by the Cartesian arrow is the point functor. -/
private theorem natIso_fac (B : LocallyDiscrete
      (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    {V V' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : V ⟶ V')
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj V)
    (n : (coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V').obj
        (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.map
          f).toFunctor.obj z) ⟶ (SliceExtension.pull f.as.unop).obj
      ((coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V).obj z))
    (hn : n = (coherentActionSliceNatIso hG hS ⟨B, Eq.refl _⟩ f).hom.app z) :
    n.1 ≫ sliceCart[(yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B, f.as.unop,
      (coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V).obj z] =
    (coherentActionPointFunctor G B).map
      (⟨Over.homMk ((coherentActionProjectionLift G.X hG hS f).val.app z).base
        (groupPoint_comp_of_lift (G := G) hG hS f z _
          ((coherentActionProjectionLift G.X hG hS f).property z)),
        ((coherentActionProjectionLift G.X hG hS f).val.app z).fiber⟩ :
        (⟨Over.mk (sliceExtensionActionGroupPoint hG hS V'.as.unop
          (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.map
          f).toFunctor.obj z)), ((SliceExtension.pull f.as.unop).obj z.snd).1.fiber⟩ :
          (((Over.forget G.X).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor).toPseudofunctor.comp
            B).CoGrothendieck) ⟶
        ⟨Over.mk (sliceExtensionActionGroupPoint hG hS V.as.unop z), z.snd.1.fiber⟩) := by
  subst hn
  have : IsGroupoid ((totalProj ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp
    B)).Fiber V'.as.unop) := (StackOver.ofSlice _ hG hS).X.isGroupoid V'.as.unop
  exact coherentSlicePullComparison_fac f.as.unop _ _ _ _ z

/-- Naturality in the test scheme, for a fixed action pseudofunctor. -/
private theorem natIso_of_point (B : LocallyDiscrete
      (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    (hobj : ∀ a, (coherentActionPointFunctor G B).obj a =
      (CoGrothendieck.ι _ (dropPoint G B a).base).obj
        ((((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).map
          (𝟙 ⟨op (dropPoint G B a).base⟩)).toFunctor.obj (dropPoint G B a).fiber))
    (hmap : ∀ (a b) (f : a ⟶ b),
      dropPointMap G B f ≫ unitArrow _ (dropPoint G B b) =
      unitArrow _ (dropPoint G B a) ≫ eqToHom (hobj a).symm ≫
        (coherentActionPointFunctor G B).map f ≫ eqToHom (hobj b))
    {V V' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : V ⟶ V')
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj V)
    (n : (coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V').obj
        (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.map
          f).toFunctor.obj z) ⟶ (SliceExtension.pull f.as.unop).obj
      ((coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V).obj z))
    (hn : n = (coherentActionSliceNatIso hG hS ⟨B, Eq.refl _⟩ f).hom.app z)
    (w : z.snd ⟶ (coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V).obj z)
    (hw : w.1 = unitArrow _ z.snd.1 ≫ eqToHom (hobj
      ⟨Over.mk (sliceExtensionActionGroupPoint hG hS V.as.unop z), z.snd.1.fiber⟩).symm)
    (w' : (SliceExtension.pull f.as.unop).obj z.snd ⟶
      (coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V').obj
        (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.map
          f).toFunctor.obj z))
    (hw' : w'.1 = unitArrow _ ((SliceExtension.pull f.as.unop).obj z.snd).1 ≫ eqToHom (hobj
      ⟨Over.mk (sliceExtensionActionGroupPoint hG hS V'.as.unop
        (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.map
          f).toFunctor.obj z)), ((SliceExtension.pull f.as.unop).obj z.snd).1.fiber⟩).symm) :
    w' ≫ n = (SliceExtension.pull f.as.unop).map w := by
  have h1 := natIso_fac G B hG hS f z n hn
  have h2 := SliceExtension.pullMap_fac f.as.unop w
  have h3 := eqToHom_shuffle (hmap _ _
    (⟨Over.homMk ((coherentActionProjectionLift G.X hG hS f).val.app z).base
        (groupPoint_comp_of_lift (G := G) hG hS f z _
          ((coherentActionProjectionLift G.X hG hS f).property z)),
        ((coherentActionProjectionLift G.X hG hS f).val.app z).fiber⟩ :
        (⟨Over.mk (sliceExtensionActionGroupPoint hG hS V'.as.unop
          (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.map
          f).toFunctor.obj z)), ((SliceExtension.pull f.as.unop).obj z.snd).1.fiber⟩ :
          (((Over.forget G.X).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor).toPseudofunctor.comp
            B).CoGrothendieck) ⟶
        ⟨Over.mk (sliceExtensionActionGroupPoint hG hS V.as.unop z), z.snd.1.fiber⟩))
  clear hn
  refine SliceExtension.ext_of_cart f.as.unop
    (sliceCart[(yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B, f.as.unop,
      (coherentActionSliceApp hG hS ⟨B, Eq.refl _⟩ V).obj z]) ?_
  refine Eq.trans ?_ h2.symm
  refine (Category.assoc w'.1 n.1 _).trans ?_
  refine (congrArg (fun t => w'.1 ≫ t) h1).trans ?_
  refine (congrArg (fun t => t ≫ (coherentActionPointFunctor G B).map _) hw').trans ?_
  refine Eq.trans ?_ (congrArg (fun t => _ ≫ t) hw.symm)
  exact h3

/-- The naturality cell of the action morphism is the slice naturality isomorphism. -/
private theorem coherentActionMorphism_naturality_app (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
    (z : (groupSchemeActionProduct G.X (OnBase X)).X.toSchPseudofunctor.obj a) :
    (((coherentActionMorphism A).left.naturality f).hom).toNatTrans.app z =
      (coherentActionSliceNatIso X.property.1 X.property.2 A f).hom.app z := rfl

/-- The naturality cell of the projection is the identity. -/
private theorem projection_naturality_comp (X : FppfSliceStack S)
    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
    (z : (groupSchemeActionProduct G.X (OnBase X)).X.toSchPseudofunctor.obj a)
    {y : (OnBase X).X.toSchPseudofunctor.obj b}
    (t : ((OnBase X).X.toSchPseudofunctor.map f).toFunctor.obj
      (((groupSchemeActionProjectionPseudofunctor G.X (OnBase X)).app a).toFunctor.obj z) ⟶ y) :
    (((groupSchemeActionProjectionPseudofunctor G.X (OnBase X)).naturality f).hom).toNatTrans.app
          z ≫ t = t := Category.id_comp t

/-- Naturality in the test scheme for a general action, by substitution. -/
private theorem natIso_of_action (X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (X.obj ⟨U⟩)) (hS : X.IsStack (Scheme.fppfTopology.over S))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X)
    (hobj : ∀ a, (coherentActionPointFunctor G A.action).obj a =
      (CoGrothendieck.ι _ (dropPoint G A.action a).base).obj
        ((((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A.action).map
          (𝟙 ⟨op (dropPoint G A.action a).base⟩)).toFunctor.obj (dropPoint G A.action a).fiber))
    (hmap : ∀ (a b) (f : a ⟶ b),
      dropPointMap G A.action f ≫ unitArrow _ (dropPoint G A.action b) =
      unitArrow _ (dropPoint G A.action a) ≫ eqToHom (hobj a).symm ≫
        (coherentActionPointFunctor G A.action).map f ≫ eqToHom (hobj b))
    {V V' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : V ⟶ V')
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice X hG hS)).X.toSchPseudofunctor.obj V)
    (n : (coherentActionSliceApp hG hS A V').obj
        (((groupSchemeActionProduct G.X (StackOver.ofSlice X hG hS)).X.toSchPseudofunctor.map
          f).toFunctor.obj z) ⟶ (SliceExtension.pull f.as.unop).obj
      ((coherentActionSliceApp hG hS A V).obj z))
    (hn : n = (coherentActionSliceNatIso hG hS A f).hom.app z)
    (hz : ((coherentActionSliceApp hG hS A V).obj z).1 = (CoGrothendieck.ι X z.snd.1.base).obj
      ((X.map (𝟙 ⟨op z.snd.1.base⟩)).toFunctor.obj z.snd.1.fiber))
    (w : z.snd ⟶ (coherentActionSliceApp hG hS A V).obj z)
    (hw : w.1 = unitArrow _ z.snd.1 ≫ eqToHom hz.symm)
    (w' : (SliceExtension.pull f.as.unop).obj z.snd ⟶ (coherentActionSliceApp hG hS A V').obj
        (((groupSchemeActionProduct G.X (StackOver.ofSlice X hG hS)).X.toSchPseudofunctor.map
          f).toFunctor.obj z))
    (hz' : ((coherentActionSliceApp hG hS A V').obj
        (((groupSchemeActionProduct G.X (StackOver.ofSlice X hG hS)).X.toSchPseudofunctor.map
          f).toFunctor.obj z)).1 = (CoGrothendieck.ι X
        ((SliceExtension.pull f.as.unop).obj z.snd).1.base).obj
      ((X.map (𝟙 ⟨op ((SliceExtension.pull f.as.unop).obj z.snd).1.base⟩)).toFunctor.obj
        ((SliceExtension.pull f.as.unop).obj z.snd).1.fiber))
    (hw' : w'.1 = unitArrow _ ((SliceExtension.pull f.as.unop).obj z.snd).1 ≫ eqToHom hz'.symm) :
    w' ≫ n = (SliceExtension.pull f.as.unop).map w := by
  obtain ⟨B, hB⟩ := A
  subst hB
  exact natIso_of_point G B hG hS hobj hmap f z n hn w hw w' hw'

/-- Naturality of chosen unit isomorphisms in the test scheme. -/
private theorem action_natV_of_point (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (hobj : ∀ a, (coherentActionPointFunctor G A.action).obj a =
      (CoGrothendieck.ι _ (dropPoint G A.action a).base).obj
        ((((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A.action).map
          (𝟙 ⟨op (dropPoint G A.action a).base⟩)).toFunctor.obj (dropPoint G A.action a).fiber))
    (hmap : ∀ (a b) (f : a ⟶ b),
      dropPointMap G A.action f ≫ unitArrow _ (dropPoint G A.action b) =
      unitArrow _ (dropPoint G A.action a) ≫ eqToHom (hobj a).symm ≫
        (coherentActionPointFunctor G A.action).map f ≫ eqToHom (hobj b))
    (hz : ∀ (a) (z : (groupSchemeActionProduct G.X (OnBase X)).X.toSchPseudofunctor.obj a),
      (((coherentActionMorphism A).left.app a).toFunctor.obj z).1 =
      (CoGrothendieck.ι X.val (((groupSchemeActionProjectionPseudofunctor G.X (OnBase X)).app
        a).toFunctor.obj z).1.base).obj ((X.val.map (𝟙 ⟨op _⟩)).toFunctor.obj
          (((groupSchemeActionProjectionPseudofunctor G.X (OnBase X)).app
        a).toFunctor.obj z).1.fiber))
    (w : ∀ (a) (z : (groupSchemeActionProduct G.X (OnBase X)).X.toSchPseudofunctor.obj a),
      ((groupSchemeActionProjectionPseudofunctor G.X (OnBase X)).app a).toFunctor.obj z ⟶
        ((coherentActionMorphism A).left.app a).toFunctor.obj z)
    (hw : ∀ a z, (w a z).1 = unitArrow X.val (((groupSchemeActionProjectionPseudofunctor G.X
      (OnBase X)).app a).toFunctor.obj z).1 ≫ eqToHom (hz a z).symm)
    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
    (z : (groupSchemeActionProduct G.X (OnBase X)).X.toSchPseudofunctor.obj a) :
    w b (((groupSchemeActionProduct G.X (OnBase X)).X.toSchPseudofunctor.map f).toFunctor.obj z) ≫
        (((coherentActionMorphism A).left.naturality f).hom).toNatTrans.app z =
      (((groupSchemeActionProjectionPseudofunctor G.X (OnBase X)).naturality f).hom).toNatTrans.app
          z ≫ ((OnBase X).X.toSchPseudofunctor.map f).toFunctor.map (w a z) := by
  refine Eq.trans ?_ (projection_naturality_comp G X f z _).symm
  exact natIso_of_action G X.val X.property.1 X.property.2 A hobj hmap f z _
    (coherentActionMorphism_naturality_app G X A f z) (hz a z) (w a z) (hw a z)
    (w b (((groupSchemeActionProduct G.X (OnBase X)).X.toSchPseudofunctor.map f).toFunctor.obj z))
    (hz b (((groupSchemeActionProduct G.X (OnBase X)).X.toSchPseudofunctor.map f).toFunctor.obj z))
    (hw b (((groupSchemeActionProduct G.X (OnBase X)).X.toSchPseudofunctor.map f).toFunctor.obj z))

/-- Isomorphisms from the projection to the action morphism of the trivial coherent action
whose arrows are the inverse units of `F` are natural in the test scheme. -/
theorem coherentActionMorphism_trivial_naturality (F : FppfSliceStack S)
    (w : ∀ (V : Scheme.{u})
      (z : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩),
      ((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app ⟨op V⟩).toFunctor.obj z ≅
        ((coherentActionMorphism (trivialCoherentAction (yonedaGrp.obj G) F.val)).left.app
          ⟨op V⟩).toFunctor.obj z)
    (hw1 : ∀ (V : Scheme.{u})
      (z : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩),
      let y := (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
        ⟨op V⟩).toFunctor.obj z).1
      (w V z).hom.1 =
        (CoGrothendieck.ι F.val y.base).map ((F.val.mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber) ≫
          eqToHom (coherentActionMorphism_trivial_obj G F V z).symm)
    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
    (z : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj a) :
      (w b.as.unop
        (((groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.map f).toFunctor.obj
          z)).hom ≫
        (((coherentActionMorphism (trivialCoherentAction (yonedaGrp.obj G) F.val)).left.naturality
          f).hom).toNatTrans.app z =
      (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).naturality f).hom).toNatTrans.app
          z ≫
        (((OnBase F).X.toSchPseudofunctor.map f).toFunctor.map (w a.as.unop z).hom) :=
  action_natV_of_point G F (trivialCoherentAction (yonedaGrp.obj G) F.val)
    (pointFunctor_trivial_obj G F.val) (pointFunctor_trivial_naturality' G F.val)
    (fun a z => coherentActionMorphism_trivial_obj G F a.as.unop z)
    (fun a z => (w a.as.unop z).hom) (fun a z => hw1 a.as.unop z) f z

end HodgeAtoms.Stack
