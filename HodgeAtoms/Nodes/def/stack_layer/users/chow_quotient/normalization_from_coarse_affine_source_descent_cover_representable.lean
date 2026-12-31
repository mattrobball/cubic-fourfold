module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_action
public import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.api
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_is_stack
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
import Mathlib.CategoryTheory.EssentiallySmall
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_of_point_classification
import Mathlib.CategoryTheory.Sites.CoverPreserving
import Mathlib.CategoryTheory.Sites.InducedTopology
import Mathlib.CategoryTheory.Sites.Canonical
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import StacksFrontier.CategoryTheory.Sites.LocalAmalgamation

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite Limits
open Pseudofunctor.CoGrothendieck (ι cartesianLift domainCartesianLift)

namespace HodgeAtoms.Stack

universe u

/-- The functor between total categories induced by `p`. -/
private abbrev ptotFun {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) :
    (schemeStack U).toSchPseudofunctor.CoGrothendieck ⥤
      W.toSchPseudofunctor.CoGrothendieck :=
  Pseudofunctor.CoGrothendieck.map p

/-- The canonical morphism in the total category of `W` over the identity determined by an
isomorphism `φ : p a ≅ p b`. -/
private def thetaHom {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {T : Scheme.{u}}
    {a b : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩}
    (φ : (p.app ⟨op T⟩).toFunctor.obj a ≅ (p.app ⟨op T⟩).toFunctor.obj b) :
    (ptotFun p).obj ⟨T, a⟩ ⟶ (ptotFun p).obj ⟨T, b⟩ :=
  ⟨𝟙 T, φ.hom ≫ (W.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app _⟩

/-- A compatible family of `U'`-points for an object `z` of the total category of `W`: for every
lift of `z` to a point of `h_U`, a point of `U'` over it, compatible with restriction along
morphisms of `h_U` and with the action of `h_U ×_W h_U`. -/
private structure AtlasFamily {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q)
    (z : W.toSchPseudofunctor.CoGrothendieck) where
  val : ∀ {y : (schemeStack U).toSchPseudofunctor.CoGrothendieck},
    ((ptotFun p).obj y ⟶ z) → (y.base ⟶ U')
  over : ∀ {y : (schemeStack U).toSchPseudofunctor.CoGrothendieck}
    (ξ : (ptotFun p).obj y ⟶ z), val ξ ≫ q = pt (yoneda.obj U) y.fiber
  restrict : ∀ {y' y : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (η : y' ⟶ y)
    (ξ : (ptotFun p).obj y ⟶ z), val ((ptotFun p).map η ≫ ξ) = η.base ≫ val ξ
  equiv : ∀ {T : Scheme.{u}} {a b : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩}
    (φ : (p.app ⟨op T⟩).toFunctor.obj a ≅ (p.app ⟨op T⟩).toFunctor.obj b)
    (ξ : (ptotFun p).obj ⟨T, b⟩ ⟶ z),
    val (thetaHom φ ≫ ξ) = A.act ⟨b, a, φ.symm⟩ (val ξ) (over ξ)

private theorem AtlasFamily.ext_val {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {z : W.toSchPseudofunctor.CoGrothendieck} {s t : AtlasFamily A z}
    (h : ∀ {y : (schemeStack U).toSchPseudofunctor.CoGrothendieck}
      (ξ : (ptotFun p).obj y ⟶ z), s.val ξ = t.val ξ) : s = t := by
  obtain ⟨v, _, _, _⟩ := s
  obtain ⟨v', _, _, _⟩ := t
  congr 1
  funext y ξ
  exact h ξ

private theorem pt_map {U : Scheme.{u}} {T' T : Scheme.{u}} (h : T' ⟶ T)
    (a : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩) :
    pt (yoneda.obj U) (((schemeStack U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj a) =
      h ≫ pt (yoneda.obj U) a :=
  Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj h.op.toLoc a


/-- The object of `h_U` over `T` corresponding to a morphism `a : T ⟶ U`. -/
private def ptObj {U : Scheme.{u}} {T : Scheme.{u}} (a : T ⟶ U) :
    (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩ :=
  (Pseudofunctor.ofPresheaf.objEquiv (op T)).symm a

private theorem pt_ptObj {U : Scheme.{u}} {T : Scheme.{u}} (a : T ⟶ U) :
    pt (yoneda.obj U) (ptObj a) = a := by
  simp [pt, ptObj]

/-- Congruence for the action under equality of the endpoint objects and the transported
isomorphism. -/
private theorem act_congr {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {T : Scheme.{u}} {a a' b b' : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩}
    (ha : a = a') (hb : b = b')
    (φ : (p.app ⟨op T⟩).toFunctor.obj a ≅ (p.app ⟨op T⟩).toFunctor.obj b)
    (φ' : (p.app ⟨op T⟩).toFunctor.obj a' ≅ (p.app ⟨op T⟩).toFunctor.obj b')
    (hφ : φ' = (eqToIso (congrArg (p.app ⟨op T⟩).toFunctor.obj ha)).symm ≪≫ φ ≪≫
      eqToIso (congrArg (p.app ⟨op T⟩).toFunctor.obj hb))
    (t : T ⟶ U') (ht : t ≫ q = pt (yoneda.obj U) a) (ht' : t ≫ q = pt (yoneda.obj U) a') :
    A.act ⟨a', b', φ'⟩ t ht' = A.act ⟨a, b, φ⟩ t ht := by
  subst ha
  subst hb
  subst hφ
  simp

/-- Like `act_congr`, but the two points are only propositionally equal. -/
private theorem act_congr_point {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {T : Scheme.{u}} {a a' b b' : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩}
    (ha : a = a') (hb : b = b')
    (φ : (p.app ⟨op T⟩).toFunctor.obj a ≅ (p.app ⟨op T⟩).toFunctor.obj b)
    (φ' : (p.app ⟨op T⟩).toFunctor.obj a' ≅ (p.app ⟨op T⟩).toFunctor.obj b')
    (hφ : φ' = (eqToIso (congrArg (p.app ⟨op T⟩).toFunctor.obj ha)).symm ≪≫ φ ≪≫
      eqToIso (congrArg (p.app ⟨op T⟩).toFunctor.obj hb))
    (t t' : T ⟶ U') (htt : t = t') (ht : t ≫ q = pt (yoneda.obj U) a)
    (ht' : t' ≫ q = pt (yoneda.obj U) a') :
    A.act ⟨a', b', φ'⟩ t' ht' = A.act ⟨a, b, φ⟩ t ht := by
  subst htt
  exact act_congr ha hb φ φ' hφ t ht ht'

/-- The isomorphism `p(b₂) ≅ p(y)` determined by a lift `ξ` to the point over `aT`. -/
private noncomputable def pointIso {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W}
    {T : Scheme.{u}} {aT : T ⟶ U}
    {y : (schemeStack U).toSchPseudofunctor.CoGrothendieck}
    (ξ : (ptotFun p).obj y ⟶ ⟨T, (p.app ⟨op T⟩).toFunctor.obj (ptObj aT)⟩) :
    (p.app ⟨op y.base⟩).toFunctor.obj
        (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT)) ≅
      (p.app ⟨op y.base⟩).toFunctor.obj y.fiber := by
  haveI : IsIso ξ.fiber := @IsGroupoid.all_isIso _ _ (W.isGroupoid y.base) _ _ ξ.fiber
  have h1 : (p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) ≫
      (p.naturality ξ.base.op.toLoc).inv.toNatTrans.app (ptObj aT) = 𝟙 _ :=
    congrArg (fun t => t.toNatTrans.app (ptObj aT)) (p.naturality ξ.base.op.toLoc).hom_inv_id
  have h2 : (p.naturality ξ.base.op.toLoc).inv.toNatTrans.app (ptObj aT) ≫
      (p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) = 𝟙 _ :=
    congrArg (fun t => t.toNatTrans.app (ptObj aT)) (p.naturality ξ.base.op.toLoc).inv_hom_id
  exact ⟨(p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) ≫
      @CategoryTheory.inv _ _ _ _ ξ.fiber
        (@IsGroupoid.all_isIso _ _ (W.isGroupoid y.base) _ _ ξ.fiber),
    ξ.fiber ≫ (p.naturality ξ.base.op.toLoc).inv.toNatTrans.app (ptObj aT),
    by
      calc ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) ≫
            @CategoryTheory.inv _ _ _ _ ξ.fiber
              (@IsGroupoid.all_isIso _ _ (W.isGroupoid y.base) _ _ ξ.fiber)) ≫
          (ξ.fiber ≫ (p.naturality ξ.base.op.toLoc).inv.toNatTrans.app (ptObj aT))
          = (p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) ≫
            ((@CategoryTheory.inv _ _ _ _ ξ.fiber
              (@IsGroupoid.all_isIso _ _ (W.isGroupoid y.base) _ _ ξ.fiber)) ≫ ξ.fiber) ≫
            (p.naturality ξ.base.op.toLoc).inv.toNatTrans.app (ptObj aT) := by
            simp only [Category.assoc]
        _ = (p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) ≫
            (p.naturality ξ.base.op.toLoc).inv.toNatTrans.app (ptObj aT) := by
            have hi : (@CategoryTheory.inv _ _ _ _ ξ.fiber
                (@IsGroupoid.all_isIso _ _ (W.isGroupoid y.base) _ _ ξ.fiber)) ≫ ξ.fiber =
              𝟙 _ := @IsIso.inv_hom_id _ _ _ _ ξ.fiber
                (@IsGroupoid.all_isIso _ _ (W.isGroupoid y.base) _ _ ξ.fiber)
            rw [hi]
            exact congrArg _ (Category.id_comp _)
        _ = 𝟙 _ := h1,
    by
      calc (ξ.fiber ≫ (p.naturality ξ.base.op.toLoc).inv.toNatTrans.app (ptObj aT)) ≫
          ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) ≫
            @CategoryTheory.inv _ _ _ _ ξ.fiber
              (@IsGroupoid.all_isIso _ _ (W.isGroupoid y.base) _ _ ξ.fiber))
          = ξ.fiber ≫
            ((p.naturality ξ.base.op.toLoc).inv.toNatTrans.app (ptObj aT) ≫
              (p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT)) ≫
            @CategoryTheory.inv _ _ _ _ ξ.fiber
              (@IsGroupoid.all_isIso _ _ (W.isGroupoid y.base) _ _ ξ.fiber) := by
            simp only [Category.assoc]
        _ = ξ.fiber ≫ @CategoryTheory.inv _ _ _ _ ξ.fiber
              (@IsGroupoid.all_isIso _ _ (W.isGroupoid y.base) _ _ ξ.fiber) := by
            rw [h2]
            exact congrArg _ (Category.id_comp _)
        _ = 𝟙 _ := @IsIso.hom_inv_id _ _ _ _ ξ.fiber
            (@IsGroupoid.all_isIso _ _ (W.isGroupoid y.base) _ _ ξ.fiber)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism `pointIso (thetaHom φ ≫ ξ)` agrees with `pointIso ξ ≪≫ φ.symm`
up to the equality of the restricted objects. -/
private theorem pointIso_thetaHom_comp {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {T : Scheme.{u}} {aT : T ⟶ U}
    {S : Scheme.{u}} {a b : (schemeStack U).toSchPseudofunctor.obj ⟨op S⟩}
    (φ : (p.app ⟨op S⟩).toFunctor.obj a ≅ (p.app ⟨op S⟩).toFunctor.obj b)
    (ξ : (ptotFun p).obj ⟨S, b⟩ ⟶ ⟨T, (p.app ⟨op T⟩).toFunctor.obj (ptObj aT)⟩) :
    pointIso (thetaHom φ ≫ ξ) =
      (eqToIso (congrArg (p.app ⟨op S⟩).toFunctor.obj (show
        ((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT) =
          ((schemeStack U).toSchPseudofunctor.map (thetaHom φ ≫ ξ).base.op.toLoc).toFunctor.obj
            (ptObj aT) from by
        have hbase : (thetaHom φ ≫ ξ).base = ξ.base := by
          simp [thetaHom]
          exact Category.id_comp _
        apply pt_injective
        exact (pt_map ξ.base (ptObj aT)).trans
          ((congrArg (· ≫ pt (yoneda.obj U) (ptObj aT)) hbase.symm).trans
            (pt_map (thetaHom φ ≫ ξ).base (ptObj aT)).symm)))).symm ≪≫
        (pointIso ξ ≪≫ φ.symm) ≪≫
          eqToIso (congrArg (p.app ⟨op S⟩).toFunctor.obj (rfl : a = a)) := by
  haveI : ∀ (T : Scheme.{u}) {X Y : W.toSchPseudofunctor.obj ⟨op T⟩} (f : X ⟶ Y),
      IsIso f :=
    fun T {X Y} f => @IsGroupoid.all_isIso _ _ (W.isGroupoid T) _ _ f
  apply Iso.ext
  simp [pointIso, thetaHom, Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
    Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber, Category.assoc]
  simp [Pseudofunctor.StrongTrans.naturality_comp_hom_app,
    Pseudofunctor.StrongTrans.naturality_id_hom_app,
    Pseudofunctor.mapComp_id_right_hom_app,
    Pseudofunctor.mapComp_id_right_inv_app,
    PrelaxFunctor.map₂_id, Functor.map_comp, Functor.map_inv,
    Bicategory.Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom,
    Cat.eqToHom_app]
  show (p.app { as := op ((ptotFun p).obj { base := S, fiber := a }).base }).toFunctor.map
        (((schemeStack U).toSchPseudofunctor.mapComp ξ.base.op.toLoc (𝟙 _)).hom.toNatTrans.app
          (ptObj aT)) ≫
      (p.naturality (𝟙 _)).hom.toNatTrans.app
          (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT)) ≫
        (W.toSchPseudofunctor.map (𝟙 _)).toFunctor.map
            ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT)) ≫
          inv ((W.toSchPseudofunctor.map (𝟙 _)).toFunctor.map ξ.fiber) ≫
            inv
                ((W.toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
                  ((p.app { as := op S }).toFunctor.1 b)) ≫
              φ.inv =
    𝟙
        ((p.app { as := op ((ptotFun p).obj { base := S, fiber := a }).base }).toFunctor.obj
          (((schemeStack U).toSchPseudofunctor.map (ξ.base.op.toLoc ≫ (𝟙 _))).toFunctor.obj
            (ptObj aT))) ≫
      (p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) ≫ inv ξ.fiber ≫ φ.inv
  simp [Pseudofunctor.mapComp_id_right_hom_app,
    Pseudofunctor.StrongTrans.naturality_id_hom_app,
    Functor.map_comp, Functor.map_inv,
    Bicategory.Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom,
    Cat.eqToHom_app]
  simp [← Functor.map_comp, ← Functor.map_inv]
  show (p.app { as := op S }).toFunctor.map
        (((schemeStack U).toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
          (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
            (ptObj aT))) ≫
      (p.app { as := op S }).toFunctor.map
        (((schemeStack U).toSchPseudofunctor.mapId { as := op S }).hom.toNatTrans.app
          (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
            (ptObj aT))) ≫
        (W.toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
          ((p.app { as := op S }).toFunctor.obj
            (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
              (ptObj aT))) ≫
          (W.toSchPseudofunctor.map (𝟙 _)).toFunctor.map
              ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT)) ≫
            (W.toSchPseudofunctor.map (𝟙 _)).toFunctor.map (inv ξ.fiber) ≫
              inv
                  ((W.toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
                    ((p.app { as := op S }).toFunctor.obj b)) ≫
                φ.inv =
    (p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) ≫ inv ξ.fiber ≫ φ.inv
  have hInvHom {X Y : Cat} {F G : X ⟶ Y} (α : F ≅ G) (Z : ↑X) :
      α.inv.toNatTrans.app Z ≫ α.hom.toNatTrans.app Z = 𝟙 _ := by
    simpa using congrArg (fun η => η.toNatTrans.app Z) α.inv_hom_id
  have hnat : (W.toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
        ((p.app { as := op S }).toFunctor.obj
          (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
            (ptObj aT))) ≫
      (W.toSchPseudofunctor.map (𝟙 _)).toFunctor.map
          ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) ≫ inv ξ.fiber) =
      ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) ≫ inv ξ.fiber) ≫
        (W.toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
          ((p.app { as := op S }).toFunctor.obj b) := by
    have h := ((W.toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans).naturality
      ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) ≫ inv ξ.fiber)
    exact h.symm
  have hInvInvAssoc : inv
        ((W.toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
          ((p.app { as := op S }).toFunctor.obj b)) ≫ φ.inv =
      (W.toSchPseudofunctor.mapId { as := op S }).hom.toNatTrans.app
          ((p.app { as := op S }).toFunctor.obj b) ≫ φ.inv :=
    congrArg (· ≫ φ.inv) (IsIso.eq_inv_of_hom_inv_id (hInvHom _ _)).symm
  have hnatAssoc : (W.toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
        ((p.app { as := op S }).toFunctor.obj
          (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
            (ptObj aT))) ≫
      (W.toSchPseudofunctor.map (𝟙 _)).toFunctor.map
          ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) ≫ inv ξ.fiber) ≫
        (W.toSchPseudofunctor.mapId { as := op S }).hom.toNatTrans.app
          ((p.app { as := op S }).toFunctor.obj b) ≫ φ.inv =
      ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) ≫ inv ξ.fiber) ≫
        (W.toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
          ((p.app { as := op S }).toFunctor.obj b) ≫
        (W.toSchPseudofunctor.mapId { as := op S }).hom.toNatTrans.app
          ((p.app { as := op S }).toFunctor.obj b) ≫ φ.inv := by
    rw [← Category.assoc, hnat, Category.assoc]
  have hInvHomAssoc : (W.toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
        ((p.app { as := op S }).toFunctor.obj b) ≫
      (W.toSchPseudofunctor.mapId { as := op S }).hom.toNatTrans.app
        ((p.app { as := op S }).toFunctor.obj b) ≫ φ.inv = φ.inv := by
    rw [← Category.assoc, hInvHom, Category.id_comp]
  have h12Assoc : (p.app { as := op S }).toFunctor.map
        (((schemeStack U).toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
          (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
            (ptObj aT))) ≫
      (p.app { as := op S }).toFunctor.map
        (((schemeStack U).toSchPseudofunctor.mapId { as := op S }).hom.toNatTrans.app
          (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
            (ptObj aT))) ≫
        (W.toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
          ((p.app { as := op S }).toFunctor.obj
            (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
              (ptObj aT))) ≫
          (W.toSchPseudofunctor.map (𝟙 _)).toFunctor.map
              ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT)) ≫
            (W.toSchPseudofunctor.map (𝟙 _)).toFunctor.map (inv ξ.fiber) ≫
              inv
                  ((W.toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
                    ((p.app { as := op S }).toFunctor.obj b)) ≫ φ.inv =
      (W.toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
          ((p.app { as := op S }).toFunctor.obj
            (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
              (ptObj aT))) ≫
        (W.toSchPseudofunctor.map (𝟙 _)).toFunctor.map
            ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT)) ≫
          (W.toSchPseudofunctor.map (𝟙 _)).toFunctor.map (inv ξ.fiber) ≫
            inv
                ((W.toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
                  ((p.app { as := op S }).toFunctor.obj b)) ≫ φ.inv := by
    rw [← Category.assoc, ← Functor.map_comp, hInvHom,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have hWAssoc : (W.toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
        ((p.app { as := op S }).toFunctor.obj
          (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
            (ptObj aT))) ≫
      (W.toSchPseudofunctor.map (𝟙 _)).toFunctor.map
          ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT)) ≫
        (W.toSchPseudofunctor.map (𝟙 _)).toFunctor.map (inv ξ.fiber) ≫
          (W.toSchPseudofunctor.mapId { as := op S }).hom.toNatTrans.app
            ((p.app { as := op S }).toFunctor.obj b) ≫ φ.inv =
      (W.toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
          ((p.app { as := op S }).toFunctor.obj
            (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
              (ptObj aT))) ≫
        (W.toSchPseudofunctor.map (𝟙 _)).toFunctor.map
            ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) ≫
              inv ξ.fiber) ≫
          (W.toSchPseudofunctor.mapId { as := op S }).hom.toNatTrans.app
            ((p.app { as := op S }).toFunctor.obj b) ≫ φ.inv :=
    (congrArg
      ((W.toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
        ((p.app { as := op S }).toFunctor.obj
          (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
            (ptObj aT))) ≫ ·)
      (Category.assoc _ _ _).symm).trans
      (congrArg
        ((W.toSchPseudofunctor.mapId { as := op S }).inv.toNatTrans.app
          ((p.app { as := op S }).toFunctor.obj
            (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
              (ptObj aT))) ≫ ·)
        (congrArg (· ≫ (W.toSchPseudofunctor.mapId { as := op S }).hom.toNatTrans.app
            ((p.app { as := op S }).toFunctor.obj b) ≫ φ.inv)
          (Functor.map_comp _ _ _).symm))
  rw [h12Assoc, hInvInvAssoc, hWAssoc, hnatAssoc, hInvHomAssoc, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The compatible family over `T` determined by a point `t` of `U'` over `aT`, by transport
along `A.act`. -/
private noncomputable def familyOfPoint {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {T : Scheme.{u}} {aT : T ⟶ U} (t : T ⟶ U') (ht : t ≫ q = aT) :
    AtlasFamily A ⟨T, (p.app ⟨op T⟩).toFunctor.obj (ptObj aT)⟩ where
  val ξ := A.act ⟨((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
      (ptObj aT), _, pointIso ξ⟩ (ξ.base ≫ t)
    ((Category.assoc ξ.base t q).trans ((congrArg (ξ.base ≫ ·) ht).trans (by
      show ξ.base ≫ aT = pt (yoneda.obj U)
        (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT))
      rw [pt_map, pt_ptObj])))
  over ξ := A.act_comp _ _ _
  restrict η ξ := by
    have hOverξ : (ξ.base ≫ t) ≫ q =
        pt (yoneda.obj U)
          (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT)) :=
      (Category.assoc ξ.base t q).trans
        ((congrArg (ξ.base ≫ ·) ht).trans (by
          show ξ.base ≫ aT = pt (yoneda.obj U)
            (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT))
          rw [pt_map, pt_ptObj]))
    have hOver : ((η.base ≫ ξ.base) ≫ t) ≫ q =
        pt (yoneda.obj U)
          (((schemeStack U).toSchPseudofunctor.map (η.base ≫ ξ.base).op.toLoc).toFunctor.obj
            (ptObj aT)) :=
      (Category.assoc (η.base ≫ ξ.base) t q).trans
        ((congrArg ((η.base ≫ ξ.base) ≫ ·) ht).trans (by
          show (η.base ≫ ξ.base) ≫ aT = pt (yoneda.obj U)
            (((schemeStack U).toSchPseudofunctor.map (η.base ≫ ξ.base).op.toLoc).toFunctor.obj
              (ptObj aT))
          rw [pt_map, pt_ptObj]))
    have hOver' : (η.base ≫ (ξ.base ≫ t)) ≫ q =
        pt (yoneda.obj U)
          (((schemeStack U).toSchPseudofunctor.map (η.base ≫ ξ.base).op.toLoc).toFunctor.obj
            (ptObj aT)) :=
      (congrArg (· ≫ q) (Category.assoc η.base ξ.base t)).symm.trans hOver
    have htNat : (η.base ≫ (ξ.base ≫ t)) ≫ q =
        pt (yoneda.obj U)
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p η.base.op).obj
            ⟨((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT),
              _, pointIso ξ⟩).fst) :=
      (Category.assoc η.base (ξ.base ≫ t) q).trans (congrArg (η.base ≫ ·) hOverξ)
    show A.act ⟨((schemeStack U).toSchPseudofunctor.map (η.base ≫ ξ.base).op.toLoc).toFunctor.obj
        (ptObj aT), _, pointIso ((ptotFun p).map η ≫ ξ)⟩ ((η.base ≫ ξ.base) ≫ t) hOver =
      η.base ≫ A.act ⟨((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
        (ptObj aT), _, pointIso ξ⟩ (ξ.base ≫ t) hOverξ
    calc A.act ⟨((schemeStack U).toSchPseudofunctor.map (η.base ≫ ξ.base).op.toLoc).toFunctor.obj
            (ptObj aT), _, pointIso ((ptotFun p).map η ≫ ξ)⟩ ((η.base ≫ ξ.base) ≫ t) hOver
        = A.act ⟨((schemeStack U).toSchPseudofunctor.map (η.base ≫ ξ.base).op.toLoc).toFunctor.obj
            (ptObj aT), _, pointIso ((ptotFun p).map η ≫ ξ)⟩ (η.base ≫ (ξ.base ≫ t)) hOver' :=
          act_congr_point rfl rfl (pointIso ((ptotFun p).map η ≫ ξ))
            (pointIso ((ptotFun p).map η ≫ ξ)) (by
            apply Iso.ext
            simp only [ptotFun, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
            simp) (η.base ≫ (ξ.base ≫ t)) (((η.base ≫ ξ.base) ≫ t))
            (Category.assoc η.base ξ.base t).symm hOver' hOver
      _ = A.act ⟨((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p η.base.op).obj
            ⟨((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT),
              _, pointIso ξ⟩).fst,
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p η.base.op).obj
            ⟨((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT),
              _, pointIso ξ⟩).snd,
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p η.base.op).obj
            ⟨((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT),
              _, pointIso ξ⟩).iso⟩ (η.base ≫ (ξ.base ≫ t)) htNat :=
          act_congr_point (by
            apply pt_injective
            simp only [TauCeti.Stack.twoFiberProduct.map]
            exact (pt_map η.base (((schemeStack U).toSchPseudofunctor.map
                ξ.base.op.toLoc).toFunctor.obj (ptObj aT))).trans
              ((congrArg (η.base ≫ ·) ((pt_map ξ.base (ptObj aT)).trans
                (congrArg (ξ.base ≫ ·) (pt_ptObj aT)))).trans
                ((Category.assoc η.base ξ.base aT).symm.trans
                  ((pt_map (η.base ≫ ξ.base) (ptObj aT)).trans
                    (congrArg ((η.base ≫ ξ.base) ≫ ·) (pt_ptObj aT))).symm)))
            (by
            apply pt_injective
            simp only [TauCeti.Stack.twoFiberProduct.map]
            exact (hom_eq (yoneda.obj U) η.fiber).symm)
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p η.base.op).obj
              ⟨((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT),
                _, pointIso ξ⟩).iso
            (pointIso ((ptotFun p).map η ≫ ξ)) (by
            haveI : ∀ (T : Scheme.{u}) {X Y : W.toSchPseudofunctor.obj ⟨op T⟩} (f : X ⟶ Y),
                IsIso f :=
              fun T {X Y} f => @IsGroupoid.all_isIso _ _ (W.isGroupoid T) _ _ f
            have hinvcomp : inv ((W.toSchPseudofunctor.mapComp ξ.base.op.toLoc
                  η.base.op.toLoc).inv.toNatTrans.app
                ((p.app ⟨op T⟩).toFunctor.obj (ptObj aT))) =
                (W.toSchPseudofunctor.mapComp ξ.base.op.toLoc η.base.op.toLoc).hom.toNatTrans.app
                  ((p.app ⟨op T⟩).toFunctor.obj (ptObj aT)) :=
              NatIso.inv_inv_app
                (Cat.Hom.toNatIso (W.toSchPseudofunctor.mapComp ξ.base.op.toLoc
                  η.base.op.toLoc)) _
            have hnat : (p.naturality (η.base ≫ ξ.base).op.toLoc).hom.toNatTrans.app
                  (ptObj aT) =
                (p.app ⟨op ((ptotFun p).obj _).base⟩).toFunctor.map
                    (((schemeStack U).toSchPseudofunctor.mapComp ξ.base.op.toLoc
                      η.base.op.toLoc).hom.toNatTrans.app (ptObj aT)) ≫
                  (p.naturality η.base.op.toLoc).hom.toNatTrans.app
                    (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
                      (ptObj aT)) ≫
                  (W.toSchPseudofunctor.map η.base.op.toLoc).toFunctor.map
                    ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT)) ≫
                  (W.toSchPseudofunctor.mapComp ξ.base.op.toLoc η.base.op.toLoc).inv.toNatTrans.app
                    ((p.app ⟨op T⟩).toFunctor.obj (ptObj aT)) :=
              Pseudofunctor.StrongTrans.naturality_comp_hom_app p ξ.base.op.toLoc
                η.base.op.toLoc (ptObj aT)
            apply Iso.ext
            show (p.naturality (η.base ≫ ξ.base).op.toLoc).hom.toNatTrans.app (ptObj aT) ≫
                @CategoryTheory.inv _ _ _ _
                  (((p.app ⟨op ((ptotFun p).obj _).base⟩).toFunctor.map η.fiber ≫
                  (p.naturality η.base.op.toLoc).hom.toNatTrans.app _) ≫
                  ((W.toSchPseudofunctor.map η.base.op.toLoc).toFunctor.map ξ.fiber ≫
                  (W.toSchPseudofunctor.mapComp ξ.base.op.toLoc η.base.op.toLoc).inv.toNatTrans.app
                    ((p.app ⟨op T⟩).toFunctor.obj (ptObj aT))))
                  (@IsGroupoid.all_isIso _ _ (W.isGroupoid _) _ _ _) = _
            rw [hnat]
            simp only [IsIso.inv_comp, hinvcomp, Category.assoc]
            haveI (S : Scheme.{u}) :
                CategoryTheory.IsDiscrete ((schemeStack U).toSchPseudofunctor.obj ⟨op S⟩) := by
              rw [schemeStack_toSchPseudofunctor]
              infer_instance
            have hmc :
                ((schemeStack U).toSchPseudofunctor.mapComp ξ.base.op.toLoc
                    η.base.op.toLoc).hom.toNatTrans.app (ptObj aT) = 𝟙 _ :=
              Subsingleton.elim _ _
            rw [hmc]
            have hmapid :
                ((p.app ⟨op ((ptotFun p).obj _).base⟩).toFunctor.map
                    (𝟙 (((schemeStack U).toSchPseudofunctor.map
                        (ξ.base.op.toLoc ≫ η.base.op.toLoc)).toFunctor.obj (ptObj aT)))) =
                  𝟙 _ := by
              simp
            rw [hmapid]
            refine (Category.id_comp _).trans ?_
            have hcancel :
                (W.toSchPseudofunctor.mapComp ξ.base.op.toLoc η.base.op.toLoc).inv.toNatTrans.app
                    ((p.app ⟨op T⟩).toFunctor.obj (ptObj aT)) ≫
                  (W.toSchPseudofunctor.mapComp ξ.base.op.toLoc η.base.op.toLoc).hom.toNatTrans.app
                    ((p.app ⟨op T⟩).toFunctor.obj (ptObj aT)) = 𝟙 _ := by
              simp
            have hop {C : Type (u + 1)} [Category.{u, u + 1} C] {X Y Z : C}
                (a : X ⟶ Y) (b : Y ⟶ X) (rest : X ⟶ Z) (h : a ≫ b = 𝟙 X) :
                a ≫ b ≫ rest = rest := by
              rw [← Category.assoc, h, Category.id_comp]
            refine (congrArg (fun x =>
                (p.naturality η.base.op.toLoc).hom.toNatTrans.app
                    (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
                      (ptObj aT)) ≫
                  (W.toSchPseudofunctor.map η.base.op.toLoc).toFunctor.map
                    ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT)) ≫ x)
                (hop _ _ _ hcancel)).trans ?_
            rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
            rw [TauCeti.Stack.twoFiberProduct.map_obj_iso,
              TauCeti.Stack.twoFiberProduct.mapIso_hom]
            have hpi : (pointIso ξ).hom =
                (p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) ≫ inv ξ.fiber := rfl
            rw [hpi]
            have hinvnat (X) :
                inv ((p.naturality η.base.op.toLoc).hom.toNatTrans.app X) =
                  (p.naturality η.base.op.toLoc).inv.toNatTrans.app X :=
              (IsIso.eq_inv_of_hom_inv_id
                ((Cat.Hom.toNatIso (p.naturality η.base.op.toLoc)).hom_inv_id_app X)).symm
            have hmap :
                (W.toSchPseudofunctor.map η.base.op.toLoc).toFunctor.map
                    ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) ≫ inv ξ.fiber) =
                  (W.toSchPseudofunctor.map η.base.op.toLoc).toFunctor.map
                    ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT)) ≫
                  inv ((W.toSchPseudofunctor.map η.base.op.toLoc).toFunctor.map ξ.fiber) := by
              rw [Functor.map_comp, Functor.map_inv]
            have hη : η.fiber = eqToHom (pt_injective (hom_eq (yoneda.obj U) η.fiber)) :=
              Subsingleton.elim _ _
            rw [hmap, hinvnat, hη, eqToHom_map, inv_eqToHom]
            simp only [Category.assoc]
            exact (Category.id_comp _).symm)
            (η.base ≫ (ξ.base ≫ t)) (η.base ≫ (ξ.base ≫ t)) rfl htNat hOver'
      _ = η.base ≫ A.act ⟨((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
            (ptObj aT), _, pointIso ξ⟩ (ξ.base ≫ t) hOverξ :=
          A.act_naturality η.base
            ⟨((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT),
              _, pointIso ξ⟩ (ξ.base ≫ t) hOverξ

  equiv := by
    intro S a b φ ξ
    have hOverξ : (ξ.base ≫ t) ≫ q =
        pt (yoneda.obj U)
          (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT)) :=
      (Category.assoc ξ.base t q).trans
        ((congrArg (ξ.base ≫ ·) ht).trans (by
          show ξ.base ≫ aT = pt (yoneda.obj U)
            (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT))
          rw [pt_map, pt_ptObj]))
    refine Eq.trans ?_
      (A.act_act
        (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT))
        b a (pointIso ξ) φ.symm (ξ.base ≫ t) hOverξ).symm
    have hbase : (thetaHom φ ≫ ξ).base = ξ.base := by
      simp [thetaHom]
      exact Category.id_comp _
    have hOverθ : ((thetaHom φ ≫ ξ).base ≫ t) ≫ q =
        pt (yoneda.obj U)
          (((schemeStack U).toSchPseudofunctor.map (thetaHom φ ≫ ξ).base.op.toLoc).toFunctor.obj
            (ptObj aT)) :=
      (Category.assoc (thetaHom φ ≫ ξ).base t q).trans
        ((congrArg ((thetaHom φ ≫ ξ).base ≫ ·) ht).trans (by
          show (thetaHom φ ≫ ξ).base ≫ aT = pt (yoneda.obj U)
            (((schemeStack U).toSchPseudofunctor.map (thetaHom φ ≫ ξ).base.op.toLoc).toFunctor.obj
              (ptObj aT))
          rw [pt_map, pt_ptObj]))
    have hfst :
        ((schemeStack U).toSchPseudofunctor.map (thetaHom φ ≫ ξ).base.op.toLoc).toFunctor.obj
            (ptObj aT) =
          ((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT) := by
      apply pt_injective
      rw [pt_map, pt_map, hbase]
    show A.act ⟨((schemeStack U).toSchPseudofunctor.map (thetaHom φ ≫ ξ).base.op.toLoc).toFunctor.obj
        (ptObj aT), _, pointIso (thetaHom φ ≫ ξ)⟩ ((thetaHom φ ≫ ξ).base ≫ t) hOverθ =
      A.act ⟨((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT),
        a, pointIso ξ ≪≫ φ.symm⟩ (ξ.base ≫ t) hOverξ
    exact act_congr_point hfst rfl _ _ (pointIso_thetaHom_comp φ ξ)
      ((thetaHom φ ≫ ξ).base ≫ t) (ξ.base ≫ t)
      (by simp [hbase]) hOverξ hOverθ

set_option backward.isDefEq.respectTransparency false in
/-- A lift `ξ` to the point over `aT` factors as the canonical morphism over the identity
determined by `pointIso ξ` followed by the image of the cartesian lift along `ξ.base`. -/
private theorem eq_thetaHom_comp_map_cartesianLift {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {T : Scheme.{u}} {aT : T ⟶ U}
    {y : (schemeStack U).toSchPseudofunctor.CoGrothendieck}
    (ξ : (ptotFun p).obj y ⟶ ⟨T, (p.app ⟨op T⟩).toFunctor.obj (ptObj aT)⟩) :
    ξ = thetaHom (pointIso ξ).symm ≫
      (ptotFun p).map (cartesianLift (ptObj aT) ξ.base) := by
  obtain ⟨S, b⟩ := y
  haveI : ∀ (T : Scheme.{u}) {X Y : W.toSchPseudofunctor.obj ⟨op T⟩} (f : X ⟶ Y),
      IsIso f :=
    fun T {X Y} f => @IsGroupoid.all_isIso _ _ (W.isGroupoid T) _ _ f
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
  · show ξ.base = 𝟙 S ≫ ξ.base
    exact (Category.id_comp _).symm
  · simp only [ptotFun, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber, thetaHom, pointIso,
      cartesianLift, Pseudofunctor.CoGrothendieck.map_map_fiber, Iso.symm_hom, Iso.symm_inv,
      Category.assoc]
    simp [Pseudofunctor.StrongTrans.naturality_comp_hom_app,
      Pseudofunctor.StrongTrans.naturality_id_hom_app,
      Pseudofunctor.mapComp_id_right_hom_app,
      Pseudofunctor.mapComp_id_right_inv_app,
      PrelaxFunctor.map₂_id, Functor.map_comp, Functor.map_inv,
      Bicategory.Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom,
      Cat.eqToHom_app]
    show ξ.fiber = ξ.fiber ≫
        (p.naturality ξ.base.op.toLoc).inv.toNatTrans.app (ptObj aT) ≫
          (W.toSchPseudofunctor.mapId ⟨op _⟩).inv.toNatTrans.app
              ((p.app ⟨op S⟩).toFunctor.obj
                (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
                  (ptObj aT))) ≫
            (W.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.map
                ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT)) ≫
              (W.toSchPseudofunctor.mapComp ξ.base.op.toLoc
                (𝟙 (LocallyDiscrete.mk (op ((ptotFun p).obj ⟨S, b⟩).base)))).inv.toNatTrans.app
                  ((p.app ⟨op T⟩).toFunctor.obj (ptObj aT))
    have h1 : (W.toSchPseudofunctor.mapId ⟨op _⟩).inv.toNatTrans.app
          ((p.app ⟨op S⟩).toFunctor.obj
            (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
              (ptObj aT))) ≫
        (W.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.map
          ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT)) ≫
          (W.toSchPseudofunctor.mapComp ξ.base.op.toLoc
            (𝟙 (LocallyDiscrete.mk (op ((ptotFun p).obj ⟨S, b⟩).base)))).inv.toNatTrans.app
              ((p.app ⟨op T⟩).toFunctor.obj (ptObj aT)) =
      (p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) := by
      have hid := Pseudofunctor.CoGrothendieck.Hom.congr
        (Category.id_comp ((ptotFun p).map (cartesianLift (ptObj aT) ξ.base)))
      convert hid using 2 <;>
        simp [ptotFun, Pseudofunctor.CoGrothendieck.map_map_fiber, cartesianLift,
          Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
          Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber] <;> rfl
    have hNatIso : (p.naturality ξ.base.op.toLoc).inv.toNatTrans.app (ptObj aT) ≫
        (p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) = 𝟙 _ :=
      congrArg (fun η => η.toNatTrans.app (ptObj aT))
        (p.naturality ξ.base.op.toLoc).inv_hom_id
    have htail : (p.naturality ξ.base.op.toLoc).inv.toNatTrans.app (ptObj aT) ≫
        (W.toSchPseudofunctor.mapId ⟨op _⟩).inv.toNatTrans.app
          ((p.app ⟨op S⟩).toFunctor.obj
            (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
              (ptObj aT))) ≫
          (W.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.map
            ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT)) ≫
            (W.toSchPseudofunctor.mapComp ξ.base.op.toLoc
              (𝟙 (LocallyDiscrete.mk (op ((ptotFun p).obj ⟨S, b⟩).base)))).inv.toNatTrans.app
                ((p.app ⟨op T⟩).toFunctor.obj (ptObj aT)) = 𝟙 _ := by
      calc (p.naturality ξ.base.op.toLoc).inv.toNatTrans.app (ptObj aT) ≫
            (W.toSchPseudofunctor.mapId ⟨op _⟩).inv.toNatTrans.app
              ((p.app ⟨op S⟩).toFunctor.obj
                (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
                  (ptObj aT))) ≫
              (W.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.map
                ((p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT)) ≫
                (W.toSchPseudofunctor.mapComp ξ.base.op.toLoc
                  (𝟙 (LocallyDiscrete.mk (op ((ptotFun p).obj ⟨S, b⟩).base)))).inv.toNatTrans.app
                    ((p.app ⟨op T⟩).toFunctor.obj (ptObj aT))
          = (p.naturality ξ.base.op.toLoc).inv.toNatTrans.app (ptObj aT) ≫
              (p.naturality ξ.base.op.toLoc).hom.toNatTrans.app (ptObj aT) :=
            congrArg ((p.naturality ξ.base.op.toLoc).inv.toNatTrans.app (ptObj aT) ≫ ·) h1
        _ = 𝟙 _ := hNatIso
    rw [htail]
    exact (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating `familyOfPoint t` at the identity lift recovers `t`: the restricted point over
the identity base is the point itself, its canonical isomorphism is the identity up to that
equality, and the action along the identity is the identity. -/
private theorem familyOfPoint_val_id {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {T : Scheme.{u}} {aT : T ⟶ U} (t : T ⟶ U') (ht : t ≫ q = aT) :
    (familyOfPoint (A := A) t ht).val (y := ⟨T, ptObj aT⟩)
      (𝟙 (⟨T, (p.app ⟨op T⟩).toFunctor.obj (ptObj aT)⟩ : W.toSchPseudofunctor.CoGrothendieck)) = t := by
  have ha : ptObj aT =
      ((schemeStack U).toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj (ptObj aT) := by
    apply pt_injective
    rw [pt_map, pt_ptObj, Category.id_comp]
  have hφ : pointIso (y := ⟨T, ptObj aT⟩) (𝟙 (⟨T, (p.app ⟨op T⟩).toFunctor.obj (ptObj aT)⟩ : W.toSchPseudofunctor.CoGrothendieck)) =
      (eqToIso (congrArg (p.app ⟨op T⟩).toFunctor.obj ha)).symm ≪≫ Iso.refl _ ≪≫
        eqToIso (congrArg (p.app ⟨op T⟩).toFunctor.obj (rfl : ptObj aT = ptObj aT)) := by
    have hnatid : (p.naturality (𝟙 T).op.toLoc).hom.toNatTrans.app (ptObj aT) =
        (p.app ⟨op T⟩).toFunctor.map
            (((schemeStack U).toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app (ptObj aT)) ≫
          (W.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app
            ((p.app ⟨op T⟩).toFunctor.obj (ptObj aT)) :=
      Pseudofunctor.StrongTrans.naturality_id_hom_app p ⟨op T⟩ (ptObj aT)
    have hmap : (p.app ⟨op T⟩).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app (ptObj aT)) =
        𝟙 _ := by
      haveI : CategoryTheory.IsDiscrete ((schemeStack U).toSchPseudofunctor.obj ⟨op T⟩) := by
        rw [schemeStack_toSchPseudofunctor]
        infer_instance
      have heq : ((schemeStack U).toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
            (ptObj aT) = eqToHom ha.symm :=
        Subsingleton.elim _ _
      rw [heq, eqToHom_map]
      simp [ha]
    apply Iso.ext
    simp [pointIso, ha]
    rw [hnatid, hmap]
    simp only [Category.id_comp]
    exact (Category.id_comp _).symm
  show A.act ⟨((schemeStack U).toSchPseudofunctor.map
        (𝟙 T).op.toLoc).toFunctor.obj
          (ptObj aT), ptObj aT,
        pointIso (y := ⟨T, ptObj aT⟩) (𝟙 (⟨T, (p.app ⟨op T⟩).toFunctor.obj (ptObj aT)⟩ : W.toSchPseudofunctor.CoGrothendieck))⟩
      (𝟙 T ≫ t) _ = t
  rw [act_congr_point ha rfl (Iso.refl _) _ hφ t _
    (Category.id_comp t).symm (ht.trans (pt_ptObj aT).symm) _]
  exact A.act_id _ _ _

/-- Evaluation at the identity lift is a bijection between compatible families over the point
of `W` determined by `aT : T ⟶ U` and points of `U'` over `aT`: the inverse sends a point to
the family constructed from it by the action, and the two composites are the identity by
evaluation at the identity and by factoring an arbitrary lift through the cartesian lift. -/
private noncomputable def atlasFamilyEquivOfPoint {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {T : Scheme.{u}} {aT : T ⟶ U} :
    AtlasFamily A ⟨T, (p.app ⟨op T⟩).toFunctor.obj (ptObj aT)⟩ ≃ {t : T ⟶ U' // t ≫ q = aT} where
  toFun s := ⟨s.val (y := ⟨T, ptObj aT⟩) (𝟙 _),
    (s.over (y := ⟨T, ptObj aT⟩) (𝟙 _)).trans (pt_ptObj aT)⟩
  invFun t := familyOfPoint t.1 t.2
  left_inv s := by
    apply AtlasFamily.ext_val
    intro y ξ
    have hfac := eq_thetaHom_comp_map_cartesianLift ξ
    have hζ : s.val (y := domainCartesianLift (ptObj aT) ξ.base)
          ((ptotFun p).map (cartesianLift (ptObj aT) ξ.base)) =
        ξ.base ≫ s.val (y := ⟨T, ptObj aT⟩) (𝟙 _) := by
      have h := s.restrict (y := ⟨T, ptObj aT⟩) (cartesianLift (ptObj aT) ξ.base) (𝟙 _)
      exact (congrArg (fun ξ' => s.val (y := domainCartesianLift (ptObj aT) ξ.base) ξ')
        (Category.comp_id ((ptotFun p).map (cartesianLift (ptObj aT) ξ.base)))).symm.trans h
    show A.act ⟨((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
          (ptObj aT), y.fiber, pointIso ξ⟩
        (ξ.base ≫ s.val (y := ⟨T, ptObj aT⟩) (𝟙 _)) _ = s.val ξ
    refine Eq.trans (b := A.act ⟨((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
            (ptObj aT), y.fiber, pointIso ξ⟩
          (s.val (y := domainCartesianLift (ptObj aT) ξ.base)
            ((ptotFun p).map (cartesianLift (ptObj aT) ξ.base)))
          (s.over ((ptotFun p).map (cartesianLift (ptObj aT) ξ.base)))) ?_
      (Eq.trans (b := s.val (thetaHom (pointIso ξ).symm ≫
            (ptotFun p).map (cartesianLift (ptObj aT) ξ.base))) ?_ ?_)
    · exact (act_congr_point rfl rfl (pointIso ξ) (pointIso ξ) (by simp) _ _ hζ.symm _ _).symm
    · exact (s.equiv (pointIso ξ).symm _).symm
    · exact congrArg (fun ξ' => s.val ξ') hfac.symm
  right_inv t := by
    apply Subtype.ext
    exact familyOfPoint_val_id t.1 t.2

/-- Pulling a family back along a morphism in the total category of `W`, by precomposition. -/
private def AtlasFamily.pull {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {z' z : W.toSchPseudofunctor.CoGrothendieck} (θ : z' ⟶ z)
    (s : AtlasFamily A z) : AtlasFamily A z' where
  val ξ := s.val (ξ ≫ θ)
  over ξ := s.over _
  restrict η ξ := by
    rw [Category.assoc]
    exact s.restrict η (ξ ≫ θ)
  equiv φ ξ := by
    rw [Category.assoc]
    exact s.equiv φ (ξ ≫ θ)

private theorem AtlasFamily.pull_val {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {z' z : W.toSchPseudofunctor.CoGrothendieck} (θ : z' ⟶ z)
    (s : AtlasFamily A z) {y : (schemeStack U).toSchPseudofunctor.CoGrothendieck}
    (ξ : (ptotFun p).obj y ⟶ z') : (s.pull θ).val ξ = s.val (ξ ≫ θ) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a compatible family over the point determined by `aT` at a lift `ξ` is the
transport of its value at the identity lift along `ξ.base`, transported further along the
action by `pointIso ξ`: factor `ξ` through the cartesian lift, use restriction along the
cartesian lift and equivariance along `pointIso ξ`. -/
private theorem AtlasFamily.val_apply {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {T : Scheme.{u}} {aT : T ⟶ U}
    (s : AtlasFamily A ⟨T, (p.app ⟨op T⟩).toFunctor.obj (ptObj aT)⟩)
    {y : (schemeStack U).toSchPseudofunctor.CoGrothendieck}
    (ξ : (ptotFun p).obj y ⟶ ⟨T, (p.app ⟨op T⟩).toFunctor.obj (ptObj aT)⟩) :
    s.val ξ = A.act ⟨((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
        (ptObj aT), y.fiber, pointIso ξ⟩ (ξ.base ≫ s.val (y := ⟨T, ptObj aT⟩) (𝟙 _))
      ((Category.assoc ξ.base (s.val (y := ⟨T, ptObj aT⟩) (𝟙 _)) q).trans
        ((congrArg (ξ.base ≫ ·) ((s.over (y := ⟨T, ptObj aT⟩) (𝟙 _)).trans (pt_ptObj aT))).trans (by
          show ξ.base ≫ aT = pt (yoneda.obj U)
            (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT))
          rw [pt_map, pt_ptObj]))) := by
  have hfac := eq_thetaHom_comp_map_cartesianLift ξ
  have hζ : s.val (y := domainCartesianLift (ptObj aT) ξ.base)
        ((ptotFun p).map (cartesianLift (ptObj aT) ξ.base)) =
      ξ.base ≫ s.val (y := ⟨T, ptObj aT⟩) (𝟙 _) := by
    have h := s.restrict (y := ⟨T, ptObj aT⟩) (cartesianLift (ptObj aT) ξ.base) (𝟙 _)
    exact (congrArg (fun ξ' => s.val (y := domainCartesianLift (ptObj aT) ξ.base) ξ')
      (Category.comp_id ((ptotFun p).map (cartesianLift (ptObj aT) ξ.base)))).symm.trans h
  calc s.val ξ = s.val (thetaHom (pointIso ξ).symm ≫
          (ptotFun p).map (cartesianLift (ptObj aT) ξ.base)) :=
        congrArg (fun ξ' => s.val ξ') hfac
    _ = A.act ⟨((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
          (ptObj aT), y.fiber, pointIso ξ⟩
          (s.val (y := domainCartesianLift (ptObj aT) ξ.base)
            ((ptotFun p).map (cartesianLift (ptObj aT) ξ.base)))
          (s.over ((ptotFun p).map (cartesianLift (ptObj aT) ξ.base))) :=
        s.equiv (pointIso ξ).symm _
    _ = A.act ⟨((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj
          (ptObj aT), y.fiber, pointIso ξ⟩ (ξ.base ≫ s.val (y := ⟨T, ptObj aT⟩) (𝟙 _))
          ((Category.assoc ξ.base (s.val (y := ⟨T, ptObj aT⟩) (𝟙 _)) q).trans
            ((congrArg (ξ.base ≫ ·) ((s.over (y := ⟨T, ptObj aT⟩) (𝟙 _)).trans (pt_ptObj aT))).trans (by
              show ξ.base ≫ aT = pt (yoneda.obj U)
                (((schemeStack U).toSchPseudofunctor.map ξ.base.op.toLoc).toFunctor.obj (ptObj aT))
              rw [pt_map, pt_ptObj]))) :=
        act_congr_point rfl rfl (pointIso ξ) (pointIso ξ) (by simp) _ _ hζ.symm _ _

/-- The presheaf of compatible families on the total category of `W`. -/
private def famPresheaf {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q) :
    W.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ Type (u + 1) where
  obj z := AtlasFamily A z.unop
  map {X Y} f := TypeCat.ofHom (fun (s : AtlasFamily A X.unop) => s.pull f.unop)
  map_id z := by
    ext s
    apply AtlasFamily.ext_val
    intro y ξ
    show s.val (ξ ≫ (𝟙 z).unop) = s.val ξ
    congr 1
    exact Category.comp_id ξ
  map_comp f g := by
    ext s
    apply AtlasFamily.ext_val
    intro y ξ
    show s.val (ξ ≫ (f ≫ g).unop) = s.val ((ξ ≫ g.unop) ≫ f.unop)
    congr 1
    exact (Category.assoc ξ g.unop f.unop).symm

/-- The value of `famPresheaf` on morphisms is pullback of families. -/
private theorem famPresheaf_map_apply {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {X Y : W.toSchPseudofunctor.CoGrothendieckᵒᵖ} (f : X ⟶ Y) (s : AtlasFamily A X.unop) :
    (famPresheaf A).map f s = s.pull f.unop :=
  rfl

/-- The hom sets of `Discrete (AtlasFamily A z)` are subsingletons, hence `u`-small. -/
private instance famLocallySmall {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    (z : W.toSchPseudofunctor.CoGrothendieck) :
    LocallySmall.{u} (Discrete (AtlasFamily A z)) where
  hom_small X Y := small_subsingleton _

/-- The discrete pseudofunctor on the total category of `W` of the presheaf of compatible
families, with morphism sets shrunk to universe `u` by `ShrinkHoms`. -/
private noncomputable def famPseudofunctor {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q) :
    Pseudofunctor (LocallyDiscrete W.toSchPseudofunctor.CoGrothendieckᵒᵖ) Cat.{u, u + 1} :=
  LocallyDiscrete.mkPseudofunctor
    (fun z => Cat.of (ShrinkHoms (Discrete (AtlasFamily A z.unop))))
    (fun f => (ShrinkHoms.inverse (Discrete (AtlasFamily A _)) ⋙
      { obj := fun s => Discrete.mk ((famPresheaf A).map f s.as)
        map := fun φ => ⟨congrArg ((famPresheaf A).map f) φ.eq⟩
        map_id := fun _ => Subsingleton.elim _ _
        map_comp := fun _ _ => Subsingleton.elim _ _ } ⋙
      ShrinkHoms.functor (Discrete (AtlasFamily A _))).toCatHom)
    (fun z => Cat.Hom.isoMk (NatIso.ofComponents
      (fun s => (ShrinkHoms.functor (Discrete (AtlasFamily A z.unop))).mapIso
        (eqToIso (congrArg Discrete.mk (AtlasFamily.ext_val
          (s := (famPresheaf A).map (𝟙 z) s.as) (t := s.as) (fun ξ => by
            show s.as.val (ξ ≫ (𝟙 z).unop) = s.as.val ξ
            congr 1
            exact Category.comp_id ξ)))))
      (by
        intro X Y f
        apply (ShrinkHoms.inverse _).map_injective
        exact Subsingleton.elim _ _)))
    (fun {X Y Z} f g => Cat.Hom.isoMk (NatIso.ofComponents
      (fun s => (ShrinkHoms.functor (Discrete (AtlasFamily A Z.unop))).mapIso
        (eqToIso (congrArg Discrete.mk (AtlasFamily.ext_val
          (s := (famPresheaf A).map (f ≫ g) s.as)
          (t := (famPresheaf A).map g ((famPresheaf A).map f s.as)) (fun ξ => by
            show s.as.val (ξ ≫ (f ≫ g).unop) = s.as.val ((ξ ≫ g.unop) ≫ f.unop)
            congr 1
            exact (Category.assoc ξ g.unop f.unop).symm)))))
      (by
        intro X Y f
        apply (ShrinkHoms.inverse _).map_injective
        exact Subsingleton.elim _ _)))
    (fun f g h => by
      apply Cat.Hom₂.ext
      ext s
      apply (ShrinkHoms.inverse _).map_injective
      exact Subsingleton.elim _ _)
    (fun f => by
      apply Cat.Hom₂.ext
      ext s
      apply (ShrinkHoms.inverse _).map_injective
      exact Subsingleton.elim _ _)
    (fun f => by
      apply Cat.Hom₂.ext
      ext s
      apply (ShrinkHoms.inverse _).map_injective
      exact Subsingleton.elim _ _)

/-- The fibres of `famPseudofunctor` are groupoids, since they are shrunk discrete categories. -/
private theorem famPseudofunctor_isGroupoid {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q)
    (x : W.toSchPseudofunctor.CoGrothendieck) :
    IsGroupoid ((famPseudofunctor A).obj ⟨op x⟩) := by
  letI : LocallySmall.{u} (Discrete (AtlasFamily A x)) := famLocallySmall x
  exact ⟨fun φ => ⟨(ShrinkHoms.functor (Discrete (AtlasFamily A x))).map
      (eqToHom (Discrete.ext (Discrete.eq_of_hom
        ((ShrinkHoms.inverse (Discrete (AtlasFamily A x))).map φ)).symm)),
    by
      apply (ShrinkHoms.inverse _).map_injective
      exact Subsingleton.elim _ _,
    by
      apply (ShrinkHoms.inverse _).map_injective
      exact Subsingleton.elim _ _⟩⟩

/-- The sieve on a lift `y` of arrows whose image in `W`, followed by `ξ`, lie in `S`. -/
private def preimageSieve {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W}
    {z : W.toSchPseudofunctor.CoGrothendieck}
    {y : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (ξ : (ptotFun p).obj y ⟶ z)
    (S : Sieve z) : Sieve y :=
  (S.pullback ξ).functorPullback (ptotFun p)

private theorem mem_preimageSieve {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W}
    {z : W.toSchPseudofunctor.CoGrothendieck}
    {y y' : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (ξ : (ptotFun p).obj y ⟶ z)
    (S : Sieve z) (η : y' ⟶ y) :
    (preimageSieve ξ S) η ↔ S ((ptotFun p).map η ≫ ξ) :=
  Iff.rfl

set_option backward.isDefEq.respectTransparency false in
/-- The image on schemes of the preimage sieve along `ξ` is the pullback of the image of `S`. -/
private theorem preimageSieve_functorPushforward {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W}
    {z : W.toSchPseudofunctor.CoGrothendieck}
    {y : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (ξ : (ptotFun p).obj y ⟶ z)
    (S : Sieve z) :
    (preimageSieve ξ S).functorPushforward
        (Pseudofunctor.CoGrothendieck.forget (schemeStack U).toSchPseudofunctor) =
      (S.functorPushforward
        (Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor)).pullback ξ.base := by
  rw [← StackBigFlatSite.forget_pullback_pushforward _ W.isGroupoid ξ S]
  apply le_antisymm
  · rintro T f ⟨y', η, c, hη, rfl⟩
    refine ⟨(ptotFun p).obj y', (ptotFun p).map η, c, hη, ?_⟩
    simp [ptotFun]
  · rintro T f ⟨w, h, c, hh, rfl⟩
    obtain ⟨θ, hθbase, hθ⟩ := StackBigFlatSite.factor_over _ W.isGroupoid ((ptotFun p).map
      (cartesianLift y.fiber (c ≫ h.base))) h c (by simp [ptotFun])
    refine ⟨domainCartesianLift y.fiber (c ≫ h.base), cartesianLift y.fiber (c ≫ h.base),
      𝟙 T, ?_, ?_⟩
    · show S ((ptotFun p).map (cartesianLift y.fiber (c ≫ h.base)) ≫ ξ)
      rw [← hθ, Category.assoc]
      exact S.downward_closed hh θ
    · simp

private theorem preimageSieve_pushforward_mem {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W}
    {z : W.toSchPseudofunctor.CoGrothendieck} {S : Sieve z}
    (hS : S.functorPushforward (Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor) ∈
      Scheme.fppfTopology z.base)
    {y : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (ξ : (ptotFun p).obj y ⟶ z) :
    (preimageSieve ξ S).functorPushforward
        (Pseudofunctor.CoGrothendieck.forget (schemeStack U).toSchPseudofunctor) ∈
      Scheme.fppfTopology y.base := by
  rw [preimageSieve_functorPushforward ξ S]
  exact Scheme.fppfTopology.pullback_stable ξ.base hS

/-- The local values of a compatible family over `S`: at `η` in the preimage sieve along `ξ`,
evaluate the family at `ptotFun p η ≫ ξ` at the identity lift. -/
private def localFam {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {z : W.toSchPseudofunctor.CoGrothendieck} {S : Sieve z}
    {y : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (ξ : (ptotFun p).obj y ⟶ z)
    (x : Presieve.FamilyOfElements (famPresheaf A) S.arrows) :
    Presieve.FamilyOfElements
      ((Pseudofunctor.CoGrothendieck.forget (schemeStack U).toSchPseudofunctor).op ⋙
        yoneda.obj U') (preimageSieve ξ S).arrows :=
  fun {_} η hη => (x ((ptotFun p).map η ≫ ξ) hη).val (𝟙 _)

private theorem localFam_apply {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {z : W.toSchPseudofunctor.CoGrothendieck} {S : Sieve z}
    {y y' : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (ξ : (ptotFun p).obj y ⟶ z)
    (x : Presieve.FamilyOfElements (famPresheaf A) S.arrows) (η : y' ⟶ y)
    (hη : (preimageSieve ξ S) η) :
    localFam ξ x η hη = (x ((ptotFun p).map η ≫ ξ) hη).val (𝟙 _) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The local values of a compatible family are a compatible family over the preimage sieve. -/
private theorem localFam_compatible {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {z : W.toSchPseudofunctor.CoGrothendieck} {S : Sieve z}
    {y : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (ξ : (ptotFun p).obj y ⟶ z)
    (x : Presieve.FamilyOfElements (famPresheaf A) S.arrows) (hx : x.Compatible) :
    (localFam ξ x).Compatible := by
  intro _ _ _ κ₁ κ₂ η₁ η₂ h₁ h₂ heq
  have heqT : (ptotFun p).map κ₁ ≫ ((ptotFun p).map η₁ ≫ ξ) =
      (ptotFun p).map κ₂ ≫ ((ptotFun p).map η₂ ≫ ξ) := by
    rw [← Category.assoc, ← (ptotFun p).map_comp, ← Category.assoc, ← (ptotFun p).map_comp,
      heq]
  have hcomp := hx ((ptotFun p).map κ₁) ((ptotFun p).map κ₂) h₁ h₂ heqT
  have hval := congrArg (fun s : AtlasFamily A _ => s.val (𝟙 _)) hcomp
  simp only [famPresheaf_map_apply, AtlasFamily.pull_val, Category.id_comp] at hval
  have hr₁ := (x _ h₁).restrict κ₁ (𝟙 _)
  have hr₂ := (x _ h₂).restrict κ₂ (𝟙 _)
  simp only [Category.comp_id] at hr₁ hr₂
  show κ₁.base ≫ localFam ξ x η₁ h₁ = κ₂.base ≫ localFam ξ x η₂ h₂
  rw [localFam_apply, localFam_apply, ← hr₁, ← hr₂]
  exact hval

/-- The fibres of `h_U` are discrete, hence groupoids. -/
private theorem schemeStack_isGroupoidValued (U : Scheme.{u}) :
    IsGroupoidValued (schemeStack U).toSchPseudofunctor :=
  fun T => by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance

/-- A scheme as an fppf sheaf of types, by subcanonicity of the fppf topology. -/
private noncomputable def yonedaSheaf (T : Scheme.{u}) :
    Sheaf Scheme.fppfTopology.{u} (Type u) :=
  Scheme.fppfTopology.{u}.yoneda.obj T

/-- The sheaf condition for `U'` over the pushed-forward preimage sieve. -/
private theorem yoneda_isSheafFor_preimage {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W}
    {z : W.toSchPseudofunctor.CoGrothendieck} {S : Sieve z}
    (hS : S.functorPushforward (Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor) ∈
      Scheme.fppfTopology z.base)
    {y : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (ξ : (ptotFun p).obj y ⟶ z) :
    Presieve.IsSheafFor (yoneda.obj U')
      ((preimageSieve ξ S).functorPushforward
        (Pseudofunctor.CoGrothendieck.forget (schemeStack U).toSchPseudofunctor)).arrows :=
  (yonedaSheaf U').property.isSheafFor _
    (preimageSieve_pushforward_mem hS ξ)

/-- The compatibility of the pushed-forward local family. -/
private theorem pushedLocalFam_compatible {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {z : W.toSchPseudofunctor.CoGrothendieck} {S : Sieve z}
    {y : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (ξ : (ptotFun p).obj y ⟶ z)
    (x : Presieve.FamilyOfElements (famPresheaf A) S.arrows) (hx : x.Compatible) :
    ((localFam ξ x).functorPushforward
      (Pseudofunctor.CoGrothendieck.forget (schemeStack U).toSchPseudofunctor)).Compatible :=
  (localFam_compatible ξ x hx).functorPushforward
    (StackBigFlatSite.forget_compatiblePreserving _ (schemeStack_isGroupoidValued U) Scheme.fppfTopology)
    (yonedaSheaf U')

/-- The glued map `y.base ⟶ U'` obtained from a compatible family over `S`. -/
private noncomputable def gluedVal {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {z : W.toSchPseudofunctor.CoGrothendieck} {S : Sieve z}
    (hS : S.functorPushforward (Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor) ∈
      Scheme.fppfTopology z.base)
    (x : Presieve.FamilyOfElements (famPresheaf A) S.arrows) (hx : x.Compatible)
    {y : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (ξ : (ptotFun p).obj y ⟶ z) :
    y.base ⟶ U' :=
  (yoneda_isSheafFor_preimage hS ξ).amalgamate
    ((localFam ξ x).functorPushforward
      (Pseudofunctor.CoGrothendieck.forget (schemeStack U).toSchPseudofunctor))
    (pushedLocalFam_compatible ξ x hx)

set_option backward.isDefEq.respectTransparency false in
private theorem gluedVal_restrict {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {z : W.toSchPseudofunctor.CoGrothendieck} {S : Sieve z}
    (hS : S.functorPushforward (Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor) ∈
      Scheme.fppfTopology z.base)
    (x : Presieve.FamilyOfElements (famPresheaf A) S.arrows) (hx : x.Compatible)
    {y y' : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (ξ : (ptotFun p).obj y ⟶ z)
    (η : y' ⟶ y) (hη : (preimageSieve ξ S) η) :
    η.base ≫ gluedVal hS x hx ξ = (x ((ptotFun p).map η ≫ ξ) hη).val (𝟙 _) := by
  have h := (yoneda_isSheafFor_preimage hS ξ).isAmalgamation
    (pushedLocalFam_compatible ξ x hx)
    ((Pseudofunctor.CoGrothendieck.forget (schemeStack U).toSchPseudofunctor).map η)
    (Presieve.image_mem_functorPushforward _ _ hη)
  have h2 : (yoneda.obj U').map η.base.op (gluedVal hS x hx ξ) =
      (x ((ptotFun p).map η ≫ ξ) hη).val (𝟙 _) :=
    h.trans (CompatiblePreserving.apply_map
      (StackBigFlatSite.forget_compatiblePreserving _ (schemeStack_isGroupoidValued U) Scheme.fppfTopology)
      (yonedaSheaf U') (localFam_compatible ξ x hx) hη)
  simpa using h2

set_option backward.isDefEq.respectTransparency false in
/-- Two maps to a scheme agreeing after pullback along every arrow of a preimage sieve
over a covering sieve are equal, by separatedness of representable sheaves. -/
private theorem eq_of_preimageSieve {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W}
    {z : W.toSchPseudofunctor.CoGrothendieck} {S : Sieve z}
    (hS : S.functorPushforward (Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor) ∈
      Scheme.fppfTopology z.base)
    {y : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (ξ : (ptotFun p).obj y ⟶ z)
    {V : Scheme.{u}} {s t : y.base ⟶ V}
    (h : ∀ {y' : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (η : y' ⟶ y),
      (preimageSieve ξ S) η → η.base ≫ s = η.base ≫ t) : s = t := by
  apply (yoneda_isSheafFor_preimage (U' := V) hS ξ).isSeparatedFor.ext
  rintro T f ⟨y', η, c, hη, rfl⟩
  show (c ≫ η.base) ≫ s = (c ≫ η.base) ≫ t
  rw [Category.assoc, Category.assoc, h η hη]


set_option backward.isDefEq.respectTransparency false in
private theorem thetaHom_comp_map_eq {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {S : Scheme.{u}}
    {a b : (schemeStack U).toSchPseudofunctor.obj ⟨op S⟩}
    (φ : (p.app ⟨op S⟩).toFunctor.obj a ≅ (p.app ⟨op S⟩).toFunctor.obj b)
    {y' : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (ηa : y' ⟶ ⟨S, a⟩) :
    thetaHom ((TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} p p ηa.base.op ⟨a, b, φ⟩).symm ≪≫
      eqToIso (congrArg (p.app ⟨op y'.base⟩).toFunctor.obj
        (pt_injective (hom_eq (yoneda.obj U) ηa.fiber).symm))) ≫
      (ptotFun p).map ηa ≫ thetaHom φ =
    (ptotFun p).map (cartesianLift b ηa.base) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
  · show 𝟙 y'.base ≫ ηa.base ≫ 𝟙 S = ηa.base
    simp
  · simp only [ptotFun, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber, thetaHom,
      Pseudofunctor.CoGrothendieck.map_map_fiber,
      Pseudofunctor.CoGrothendieck.map_map_base, Iso.trans_hom, Iso.symm_hom,
      cartesianLift, Category.assoc]
    simp [TauCeti.Stack.twoFiberProduct.mapIso, TauCeti.Stack.twoFiberProduct.mapIso_hom,
      Pseudofunctor.StrongTrans.naturality_comp_hom_app,
      Pseudofunctor.StrongTrans.naturality_id_hom_app,
      Pseudofunctor.mapComp_id_right_hom_app,
      Pseudofunctor.mapComp_id_right_inv_app,
      Pseudofunctor.mapComp_id_left_hom_app,
      Pseudofunctor.mapComp_id_left_inv_app,
      PrelaxFunctor.map₂_id, Functor.map_comp, Functor.map_inv,
      Bicategory.Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom,
      Cat.eqToHom_app, eqToHom_map]
    show (p.naturality ηa.base.op.toLoc).hom.toNatTrans.app b ≫
        (W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.inv ≫
        (p.naturality ηa.base.op.toLoc).inv.toNatTrans.app a ≫
        eqToHom (congrArg (p.app ⟨op y'.base⟩).toFunctor.obj
          (pt_injective (hom_eq (yoneda.obj U) ηa.fiber).symm)) ≫
        (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
          ((p.app ⟨op y'.base⟩).toFunctor.obj y'.fiber) ≫
        (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
          ((p.app ⟨op y'.base⟩).toFunctor.map ηa.fiber) ≫
        (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
          ((p.naturality ηa.base.op.toLoc).hom.toNatTrans.app a) ≫
        (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
          ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.hom) ≫
        (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
          ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.mapId ⟨op S⟩).inv.toNatTrans.app
              ((p.app ⟨op S⟩).toFunctor.obj b))) ≫
        (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
          ((W.toSchPseudofunctor.mapComp (𝟙 S).op.toLoc ηa.base.op.toLoc).inv.toNatTrans.app
            ((p.app ⟨op S⟩).toFunctor.obj b)) ≫
        (W.toSchPseudofunctor.mapComp ((𝟙 S).op.toLoc ≫ ηa.base.op.toLoc)
          (𝟙 y'.base).op.toLoc).inv.toNatTrans.app
            ((p.app ⟨op S⟩).toFunctor.obj b) =
      𝟙 ((p.app ⟨op y'.base⟩).toFunctor.obj
          (((schemeStack U).toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.obj b)) ≫
        (p.naturality ηa.base.op.toLoc).hom.toNatTrans.app b
    have ha' : ((schemeStack U).toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.obj a =
        y'.fiber :=
      pt_injective (hom_eq (yoneda.obj U) ηa.fiber).symm
    haveI : ∀ T : Scheme.{u}, CategoryTheory.IsDiscrete ((schemeStack U).toSchPseudofunctor.obj ⟨op T⟩) :=
      fun T => by
        rw [schemeStack_toSchPseudofunctor]
        infer_instance
    haveI := this y'.base
    have hηf : ηa.fiber = eqToHom ha'.symm := Subsingleton.elim _ _
    have he : (p.app ⟨op y'.base⟩).toFunctor.map ηa.fiber =
        eqToHom (congrArg (p.app ⟨op y'.base⟩).toFunctor.obj ha'.symm) := by
      rw [hηf, eqToHom_map]
    have hEq : eqToHom (congrArg (p.app ⟨op y'.base⟩).toFunctor.obj ha') ≫
        eqToHom (congrArg (p.app ⟨op y'.base⟩).toFunctor.obj ha'.symm) = 𝟙 _ :=
      (eqToHom_trans _ _).trans rfl
    have hnat1 : (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
          ((p.app ⟨op y'.base⟩).toFunctor.obj y'.fiber) ≫
        (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
          ((p.app ⟨op y'.base⟩).toFunctor.map ηa.fiber) =
      (p.app ⟨op y'.base⟩).toFunctor.map ηa.fiber ≫
        (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
          ((p.app ⟨op y'.base⟩).toFunctor.obj
            (((schemeStack U).toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.obj a)) := by
      simpa using ((W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.naturality
        ((p.app ⟨op y'.base⟩).toFunctor.map ηa.fiber)).symm
    have hnat2 : (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
          ((p.app ⟨op y'.base⟩).toFunctor.obj
            (((schemeStack U).toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.obj a)) ≫
        (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
          ((p.naturality ηa.base.op.toLoc).hom.toNatTrans.app a) =
      (p.naturality ηa.base.op.toLoc).hom.toNatTrans.app a ≫
        (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
          ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.obj
            ((p.app ⟨op S⟩).toFunctor.obj a)) := by
      simpa using ((W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.naturality
        ((p.naturality ηa.base.op.toLoc).hom.toNatTrans.app a)).symm
    have h1core : eqToHom (congrArg (p.app ⟨op y'.base⟩).toFunctor.obj ha') ≫
        (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
          ((p.app ⟨op y'.base⟩).toFunctor.obj y'.fiber) ≫
        (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
          ((p.app ⟨op y'.base⟩).toFunctor.map ηa.fiber) ≫
        (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
          ((p.naturality ηa.base.op.toLoc).hom.toNatTrans.app a) =
      (p.naturality ηa.base.op.toLoc).hom.toNatTrans.app a ≫
        (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
          ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.obj
            ((p.app ⟨op S⟩).toFunctor.obj a)) := by
      calc eqToHom (congrArg (p.app ⟨op y'.base⟩).toFunctor.obj ha') ≫
            (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
              ((p.app ⟨op y'.base⟩).toFunctor.obj y'.fiber) ≫
            (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
              ((p.app ⟨op y'.base⟩).toFunctor.map ηa.fiber) ≫
            (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
              ((p.naturality ηa.base.op.toLoc).hom.toNatTrans.app a)
          = (eqToHom (congrArg (p.app ⟨op y'.base⟩).toFunctor.obj ha') ≫
              (p.app ⟨op y'.base⟩).toFunctor.map ηa.fiber) ≫
            (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
              ((p.app ⟨op y'.base⟩).toFunctor.obj
                (((schemeStack U).toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.obj a)) ≫
            (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
              ((p.naturality ηa.base.op.toLoc).hom.toNatTrans.app a) := by
            rw [← Category.assoc
              ((W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
                ((p.app ⟨op y'.base⟩).toFunctor.obj y'.fiber))
              ((W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
                ((p.app ⟨op y'.base⟩).toFunctor.map ηa.fiber))
              ((W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
                ((p.naturality ηa.base.op.toLoc).hom.toNatTrans.app a)), hnat1]
            simp only [Category.assoc]
        _ = (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
              ((p.app ⟨op y'.base⟩).toFunctor.obj
                (((schemeStack U).toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.obj a)) ≫
            (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
              ((p.naturality ηa.base.op.toLoc).hom.toNatTrans.app a) := by
            rw [he, hEq, Category.id_comp]
        _ = (p.naturality ηa.base.op.toLoc).hom.toNatTrans.app a ≫
            (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
              ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.obj
                ((p.app ⟨op S⟩).toFunctor.obj a)) := hnat2
    have hIH : (p.naturality ηa.base.op.toLoc).inv.toNatTrans.app a ≫
        (p.naturality ηa.base.op.toLoc).hom.toNatTrans.app a = 𝟙 _ := by
      simpa using congrArg (fun η => η.toNatTrans.app a)
        (p.naturality ηa.base.op.toLoc).inv_hom_id
    have hnat3 : (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
          ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.obj
            ((p.app ⟨op S⟩).toFunctor.obj a)) ≫
        (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
          ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.hom) =
      (W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.hom ≫
        (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
          ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.obj
            ((p.app ⟨op S⟩).toFunctor.obj b)) := by
      simpa using ((W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.naturality
        ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.hom)).symm
    have hφmap : (W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.inv ≫
        (W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.hom = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    have htail : (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
          ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.obj
            ((p.app ⟨op S⟩).toFunctor.obj b)) ≫
        (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
          ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.mapId ⟨op S⟩).inv.toNatTrans.app
              ((p.app ⟨op S⟩).toFunctor.obj b))) ≫
        (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
          ((W.toSchPseudofunctor.mapComp (𝟙 S).op.toLoc ηa.base.op.toLoc).inv.toNatTrans.app
            ((p.app ⟨op S⟩).toFunctor.obj b)) ≫
        (W.toSchPseudofunctor.mapComp ((𝟙 S).op.toLoc ≫ ηa.base.op.toLoc)
          (𝟙 y'.base).op.toLoc).inv.toNatTrans.app
            ((p.app ⟨op S⟩).toFunctor.obj b) = 𝟙 _ := by
      simp [Pseudofunctor.mapComp_id_left_inv_app, Pseudofunctor.mapComp_id_right_inv_app,
        Pseudofunctor.StrongTrans.naturality_id_hom_app, PrelaxFunctor.map₂_eqToHom,
        Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
        Cat.Hom.inv_hom_id_toNatTrans_app_assoc, Cat.Hom.inv_hom_id_toNatTrans_app,
        PrelaxFunctor.map₂_id, ← Functor.map_comp, Cat.Hom.toNatTrans_id, NatTrans.id_app]
      have h2id {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
          (X : W.toSchPseudofunctor.obj a) :
          (W.toSchPseudofunctor.map₂ (𝟙 f)).toNatTrans.app X = 𝟙 _ := by
        rw [PrelaxFunctor.map₂_id]
        rfl
      exact (congrArg₂ (· ≫ ·) (h2id _ _) (h2id _ _)).trans (Category.id_comp _)
    calc (p.naturality ηa.base.op.toLoc).hom.toNatTrans.app b ≫
          (W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.inv ≫
          (p.naturality ηa.base.op.toLoc).inv.toNatTrans.app a ≫
          eqToHom (congrArg (p.app ⟨op y'.base⟩).toFunctor.obj ha') ≫
          (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
            ((p.app ⟨op y'.base⟩).toFunctor.obj y'.fiber) ≫
          (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((p.app ⟨op y'.base⟩).toFunctor.map ηa.fiber) ≫
          (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((p.naturality ηa.base.op.toLoc).hom.toNatTrans.app a) ≫
          (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.hom) ≫
          (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map
              ((W.toSchPseudofunctor.mapId ⟨op S⟩).inv.toNatTrans.app
                ((p.app ⟨op S⟩).toFunctor.obj b))) ≫
          (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.mapComp (𝟙 S).op.toLoc ηa.base.op.toLoc).inv.toNatTrans.app
              ((p.app ⟨op S⟩).toFunctor.obj b)) ≫
          (W.toSchPseudofunctor.mapComp ((𝟙 S).op.toLoc ≫ ηa.base.op.toLoc)
            (𝟙 y'.base).op.toLoc).inv.toNatTrans.app
              ((p.app ⟨op S⟩).toFunctor.obj b)
        = (p.naturality ηa.base.op.toLoc).hom.toNatTrans.app b ≫
          (W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.inv ≫
          (p.naturality ηa.base.op.toLoc).inv.toNatTrans.app a ≫
          ((p.naturality ηa.base.op.toLoc).hom.toNatTrans.app a ≫
            (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
              ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.obj
                ((p.app ⟨op S⟩).toFunctor.obj a))) ≫
          (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.hom) ≫
          (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map
              ((W.toSchPseudofunctor.mapId ⟨op S⟩).inv.toNatTrans.app
                ((p.app ⟨op S⟩).toFunctor.obj b))) ≫
          (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.mapComp (𝟙 S).op.toLoc ηa.base.op.toLoc).inv.toNatTrans.app
              ((p.app ⟨op S⟩).toFunctor.obj b)) ≫
          (W.toSchPseudofunctor.mapComp ((𝟙 S).op.toLoc ≫ ηa.base.op.toLoc)
            (𝟙 y'.base).op.toLoc).inv.toNatTrans.app
              ((p.app ⟨op S⟩).toFunctor.obj b) :=
        by
          simpa only [Category.assoc] using congrArg (fun t => (p.naturality ηa.base.op.toLoc).hom.toNatTrans.app b ≫
          (W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.inv ≫
          (p.naturality ηa.base.op.toLoc).inv.toNatTrans.app a ≫ t ≫
          (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.hom) ≫
          (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map
              ((W.toSchPseudofunctor.mapId ⟨op S⟩).inv.toNatTrans.app
                ((p.app ⟨op S⟩).toFunctor.obj b))) ≫
          (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.mapComp (𝟙 S).op.toLoc ηa.base.op.toLoc).inv.toNatTrans.app
              ((p.app ⟨op S⟩).toFunctor.obj b)) ≫
          (W.toSchPseudofunctor.mapComp ((𝟙 S).op.toLoc ≫ ηa.base.op.toLoc)
            (𝟙 y'.base).op.toLoc).inv.toNatTrans.app
              ((p.app ⟨op S⟩).toFunctor.obj b)) h1core
      _ = (p.naturality ηa.base.op.toLoc).hom.toNatTrans.app b ≫
          (W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.inv ≫
          (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
            ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.obj
              ((p.app ⟨op S⟩).toFunctor.obj a)) ≫
          (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.hom) ≫
          (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map
              ((W.toSchPseudofunctor.mapId ⟨op S⟩).inv.toNatTrans.app
                ((p.app ⟨op S⟩).toFunctor.obj b))) ≫
          (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.mapComp (𝟙 S).op.toLoc ηa.base.op.toLoc).inv.toNatTrans.app
              ((p.app ⟨op S⟩).toFunctor.obj b)) ≫
          (W.toSchPseudofunctor.mapComp ((𝟙 S).op.toLoc ≫ ηa.base.op.toLoc)
            (𝟙 y'.base).op.toLoc).inv.toNatTrans.app
              ((p.app ⟨op S⟩).toFunctor.obj b) := by
        simp only [Category.assoc]
        rw [← Category.assoc ((p.naturality ηa.base.op.toLoc).inv.toNatTrans.app a)
          ((p.naturality ηa.base.op.toLoc).hom.toNatTrans.app a) _, hIH, Category.id_comp]
      _ = (p.naturality ηa.base.op.toLoc).hom.toNatTrans.app b ≫
          (W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.inv ≫
          (W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.hom ≫
          (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
            ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.obj
              ((p.app ⟨op S⟩).toFunctor.obj b)) ≫
          (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map
              ((W.toSchPseudofunctor.mapId ⟨op S⟩).inv.toNatTrans.app
                ((p.app ⟨op S⟩).toFunctor.obj b))) ≫
          (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.mapComp (𝟙 S).op.toLoc ηa.base.op.toLoc).inv.toNatTrans.app
              ((p.app ⟨op S⟩).toFunctor.obj b)) ≫
          (W.toSchPseudofunctor.mapComp ((𝟙 S).op.toLoc ≫ ηa.base.op.toLoc)
            (𝟙 y'.base).op.toLoc).inv.toNatTrans.app
              ((p.app ⟨op S⟩).toFunctor.obj b) := by
        rw [← Category.assoc
          ((W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
            ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.obj
              ((p.app ⟨op S⟩).toFunctor.obj a)))
          ((W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.hom)) _,
          hnat3]
        simp only [Category.assoc]
      _ = (p.naturality ηa.base.op.toLoc).hom.toNatTrans.app b ≫
          (W.toSchPseudofunctor.mapId ⟨op y'.base⟩).inv.toNatTrans.app
            ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.obj
              ((p.app ⟨op S⟩).toFunctor.obj b)) ≫
          (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map
              ((W.toSchPseudofunctor.mapId ⟨op S⟩).inv.toNatTrans.app
                ((p.app ⟨op S⟩).toFunctor.obj b))) ≫
          (W.toSchPseudofunctor.map (𝟙 y'.base).op.toLoc).toFunctor.map
            ((W.toSchPseudofunctor.mapComp (𝟙 S).op.toLoc ηa.base.op.toLoc).inv.toNatTrans.app
              ((p.app ⟨op S⟩).toFunctor.obj b)) ≫
          (W.toSchPseudofunctor.mapComp ((𝟙 S).op.toLoc ≫ ηa.base.op.toLoc)
            (𝟙 y'.base).op.toLoc).inv.toNatTrans.app
              ((p.app ⟨op S⟩).toFunctor.obj b) := by
        rw [← Category.assoc ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.inv)
          ((W.toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.map φ.hom) _,
          hφmap, Category.id_comp]
      _ = 𝟙 ((p.app ⟨op y'.base⟩).toFunctor.obj
            (((schemeStack U).toSchPseudofunctor.map ηa.base.op.toLoc).toFunctor.obj b)) ≫
          (p.naturality ηa.base.op.toLoc).hom.toNatTrans.app b := by
        rw [htail]
        simp

set_option backward.isDefEq.respectTransparency false in
/-- The compatible family over `z` glued from a compatible family over a covering sieve `S`. -/
private noncomputable def gluedFamily {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {z : W.toSchPseudofunctor.CoGrothendieck} {S : Sieve z}
    (hS : S.functorPushforward (Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor) ∈
      Scheme.fppfTopology z.base)
    (x : Presieve.FamilyOfElements (famPresheaf A) S.arrows) (hx : x.Compatible) :
    AtlasFamily A z where
  val ξ := gluedVal hS x hx ξ
  over ξ := by
    apply eq_of_preimageSieve hS ξ
    intro y' η hη
    calc η.base ≫ (gluedVal hS x hx ξ ≫ q)
        = (η.base ≫ gluedVal hS x hx ξ) ≫ q := (Category.assoc _ _ _).symm
      _ = pt (yoneda.obj U) y'.fiber := by
          rw [gluedVal_restrict hS x hx ξ η hη]
          exact (x _ hη).over _
      _ = η.base ≫ pt (yoneda.obj U) _ :=
          (hom_eq (yoneda.obj U) η.fiber).trans (pt_map η.base _)
  restrict η ξ := by
    apply eq_of_preimageSieve hS ((ptotFun p).map η ≫ ξ)
    intro y'' θ hθ
    have hθ' : (preimageSieve ξ S) (θ ≫ η) := by
      show S ((ptotFun p).map (θ ≫ η) ≫ ξ)
      rw [(ptotFun p).map_comp, Category.assoc]
      exact hθ
    calc θ.base ≫ gluedVal hS x hx ((ptotFun p).map η ≫ ξ)
        = (x ((ptotFun p).map θ ≫ ((ptotFun p).map η ≫ ξ)) hθ).val (𝟙 _) :=
          gluedVal_restrict hS x hx _ θ hθ
      _ = (x ((ptotFun p).map (θ ≫ η) ≫ ξ) hθ').val (𝟙 _) :=
          congrArg (fun s => s.val (𝟙 _)) (Stacks.CategoryTheory.Presieve.FamilyOfElements.congr_arrow x (by
            rw [← Category.assoc, ← (ptotFun p).map_comp]) hθ hθ')
      _ = (θ ≫ η).base ≫ gluedVal hS x hx ξ := by
          rw [gluedVal_restrict hS x hx ξ (θ ≫ η) hθ']
      _ = θ.base ≫ (η.base ≫ gluedVal hS x hx ξ) := by
          simp [Category.assoc]
  equiv := by
    intro T a b φ ξ
    have hover : ∀ {y : (schemeStack U).toSchPseudofunctor.CoGrothendieck}
        (ξ' : (ptotFun p).obj y ⟶ z), gluedVal hS x hx ξ' ≫ q = pt (yoneda.obj U) y.fiber := by
      intro y ξ'
      apply eq_of_preimageSieve hS ξ'
      intro y' η hη
      calc η.base ≫ (gluedVal hS x hx ξ' ≫ q)
          = (η.base ≫ gluedVal hS x hx ξ') ≫ q := (Category.assoc _ _ _).symm
        _ = pt (yoneda.obj U) y'.fiber := by
            rw [gluedVal_restrict hS x hx ξ' η hη]
            exact (x _ hη).over _
        _ = η.base ≫ pt (yoneda.obj U) y.fiber :=
            (hom_eq (yoneda.obj U) η.fiber).trans (pt_map η.base _)
    apply eq_of_preimageSieve hS (thetaHom φ ≫ ξ)
    intro y' η hη
    set Θ : (p.app ⟨op y'.base⟩).toFunctor.obj
        (((schemeStack U).toSchPseudofunctor.map η.base.op.toLoc).toFunctor.obj b) ≅
        (p.app ⟨op y'.base⟩).toFunctor.obj y'.fiber :=
      (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} p p η.base.op ⟨a, b, φ⟩).symm ≪≫
        eqToIso (congrArg (p.app ⟨op y'.base⟩).toFunctor.obj
          (pt_injective (hom_eq (yoneda.obj U) η.fiber).symm)) with hΘdef
    have hId : thetaHom Θ ≫ (ptotFun p).map η ≫ thetaHom φ =
        (ptotFun p).map (cartesianLift b η.base) :=
      thetaHom_comp_map_eq φ η
    have heqarr : thetaHom Θ ≫ ((ptotFun p).map η ≫ (thetaHom φ ≫ ξ)) =
        (ptotFun p).map (cartesianLift b η.base) ≫ ξ := by
      calc thetaHom Θ ≫ ((ptotFun p).map η ≫ (thetaHom φ ≫ ξ))
          = (thetaHom Θ ≫ (ptotFun p).map η ≫ thetaHom φ) ≫ ξ := by
            simp only [Category.assoc]
        _ = (ptotFun p).map (cartesianLift b η.base) ≫ ξ := by rw [hId]
    have hg_b : S ((ptotFun p).map (cartesianLift b η.base) ≫ ξ) := by
      have hdown := S.downward_closed hη (thetaHom Θ)
      rw [← heqarr]
      exact hdown
    have ht_b : η.base ≫ gluedVal (y := ⟨T, b⟩) hS x hx ξ =
        (x ((ptotFun p).map (cartesianLift b η.base) ≫ ξ) hg_b).val (𝟙 _) :=
      gluedVal_restrict hS x hx ξ (cartesianLift b η.base) hg_b
    have hcomp := hx (𝟙 ((ptotFun p).obj (domainCartesianLift b η.base)))
      (thetaHom Θ) hg_b hη (by
        show (𝟙 _) ≫ ((ptotFun p).map (cartesianLift b η.base) ≫ ξ) =
          thetaHom Θ ≫ ((ptotFun p).map η ≫ (thetaHom φ ≫ ξ))
        rw [Category.id_comp]
        exact heqarr.symm)
    have hval := congrArg (fun s : AtlasFamily A _ => s.val (𝟙 _)) hcomp
    simp only [famPresheaf_map_apply, AtlasFamily.pull_val, Category.id_comp,
      Category.comp_id] at hval
    have hequiv := (x ((ptotFun p).map η ≫ (thetaHom φ ≫ ξ)) hη).equiv Θ
      (𝟙 ((ptotFun p).obj y'))
    simp only [Category.comp_id] at hequiv
    have ht_b_act : (x ((ptotFun p).map (cartesianLift b η.base) ≫ ξ) hg_b).val (𝟙 _) =
        A.act ⟨y'.fiber,
          ((schemeStack U).toSchPseudofunctor.map η.base.op.toLoc).toFunctor.obj b, Θ.symm⟩
          ((x ((ptotFun p).map η ≫ (thetaHom φ ≫ ξ)) hη).val (𝟙 _))
          ((x ((ptotFun p).map η ≫ (thetaHom φ ≫ ξ)) hη).over _) :=
      hval.trans hequiv
    have hwiso : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p η.base.op).obj
        ⟨b, a, φ.symm⟩).iso) =
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} p p η.base.op ⟨a, b, φ⟩).symm := by
      rw [TauCeti.Stack.twoFiberProduct.map_obj_iso]
      simp [TauCeti.Stack.twoFiberProduct.mapIso]
    have ht1 : (η.base ≫ gluedVal (y := ⟨T, b⟩) hS x hx ξ) ≫ q =
        pt (yoneda.obj U) (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p η.base.op).obj
          ⟨b, a, φ.symm⟩).fst) := by
      calc (η.base ≫ gluedVal (y := ⟨T, b⟩) hS x hx ξ) ≫ q
          = η.base ≫ (gluedVal (y := ⟨T, b⟩) hS x hx ξ ≫ q) := Category.assoc _ _ _
        _ = η.base ≫ pt (yoneda.obj U) b := by rw [hover ξ]
        _ = pt (yoneda.obj U) (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p
              η.base.op).obj ⟨b, a, φ.symm⟩).fst) := (pt_map η.base b).symm
    have hcalc : η.base ≫ A.act ⟨b, a, φ.symm⟩ (gluedVal (y := ⟨T, b⟩) hS x hx ξ) (hover ξ) =
        η.base ≫ gluedVal hS x hx (thetaHom φ ≫ ξ) := by
      calc η.base ≫ A.act ⟨b, a, φ.symm⟩ (gluedVal (y := ⟨T, b⟩) hS x hx ξ) (hover ξ)
          = A.act ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p η.base.op).obj ⟨b, a, φ.symm⟩)
              (η.base ≫ gluedVal (y := ⟨T, b⟩) hS x hx ξ) ht1 :=
            (A.act_naturality η.base ⟨b, a, φ.symm⟩ (gluedVal (y := ⟨T, b⟩) hS x hx ξ) (hover ξ)).symm
        _ = A.act ⟨((schemeStack U).toSchPseudofunctor.map η.base.op.toLoc).toFunctor.obj b,
              y'.fiber, Θ⟩
              ((x ((ptotFun p).map (cartesianLift b η.base) ≫ ξ) hg_b).val
                (y := domainCartesianLift b η.base)
                (𝟙 ((ptotFun p).obj (domainCartesianLift b η.base))))
              ((x ((ptotFun p).map (cartesianLift b η.base) ≫ ξ) hg_b).over
                (y := domainCartesianLift b η.base)
                (𝟙 ((ptotFun p).obj (domainCartesianLift b η.base)))) :=
            act_congr_point rfl (pt_injective (hom_eq (yoneda.obj U) η.fiber).symm).symm Θ
              (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p η.base.op).obj ⟨b, a, φ.symm⟩).iso)
              (by rw [hwiso, hΘdef]; simp [Iso.trans_assoc])
              _ _ ht_b.symm ((x ((ptotFun p).map (cartesianLift b η.base) ≫ ξ) hg_b).over
                (y := domainCartesianLift b η.base)
                (𝟙 ((ptotFun p).obj (domainCartesianLift b η.base)))) ht1
        _ = A.act ⟨((schemeStack U).toSchPseudofunctor.map η.base.op.toLoc).toFunctor.obj b,
              y'.fiber, Θ⟩
              (A.act ⟨y'.fiber,
                ((schemeStack U).toSchPseudofunctor.map η.base.op.toLoc).toFunctor.obj b, Θ.symm⟩
                ((x ((ptotFun p).map η ≫ (thetaHom φ ≫ ξ)) hη).val (𝟙 _))
                ((x ((ptotFun p).map η ≫ (thetaHom φ ≫ ξ)) hη).over _))
              (A.act_comp _ _ ((x ((ptotFun p).map η ≫ (thetaHom φ ≫ ξ)) hη).over _)) :=
            act_congr_point (A := A) rfl rfl Θ Θ (by simp) _ _ ht_b_act.symm
              (A.act_comp _ _ ((x ((ptotFun p).map η ≫ (thetaHom φ ≫ ξ)) hη).over _))
              ((x ((ptotFun p).map (cartesianLift b η.base) ≫ ξ) hg_b).over
                (y := domainCartesianLift b η.base)
                (𝟙 ((ptotFun p).obj (domainCartesianLift b η.base))))
        _ = A.act ⟨y'.fiber, y'.fiber, Θ.symm ≪≫ Θ⟩
              ((x ((ptotFun p).map η ≫ (thetaHom φ ≫ ξ)) hη).val (𝟙 _))
              ((x ((ptotFun p).map η ≫ (thetaHom φ ≫ ξ)) hη).over _) :=
            A.act_act _ _ _ _ _ _ _
        _ = A.act ⟨y'.fiber, y'.fiber, Iso.refl _⟩
              ((x ((ptotFun p).map η ≫ (thetaHom φ ≫ ξ)) hη).val (𝟙 _))
              ((x ((ptotFun p).map η ≫ (thetaHom φ ≫ ξ)) hη).over _) :=
            (act_congr_point rfl rfl (Θ.symm ≪≫ Θ) (Iso.refl _) (by simp) _ _ rfl
              ((x ((ptotFun p).map η ≫ (thetaHom φ ≫ ξ)) hη).over _)
              ((x ((ptotFun p).map η ≫ (thetaHom φ ≫ ξ)) hη).over _)).symm
        _ = (x ((ptotFun p).map η ≫ (thetaHom φ ≫ ξ)) hη).val (𝟙 _) :=
            A.act_id _ _ _
        _ = η.base ≫ gluedVal hS x hx (thetaHom φ ≫ ξ) :=
            (gluedVal_restrict hS x hx (thetaHom φ ≫ ξ) η hη).symm
    exact hcalc.symm

set_option backward.isDefEq.respectTransparency false in
/-- The glued family restricts to the given family along arrows of `S`. -/
private theorem gluedFamily_pull {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {z : W.toSchPseudofunctor.CoGrothendieck} {S : Sieve z}
    (hS : S.functorPushforward (Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor) ∈
      Scheme.fppfTopology z.base)
    (x : Presieve.FamilyOfElements (famPresheaf A) S.arrows) (hx : x.Compatible)
    {w : W.toSchPseudofunctor.CoGrothendieck} (g : w ⟶ z) (hg : S g) :
    (gluedFamily hS x hx).pull g = x g hg := by
  apply AtlasFamily.ext_val
  intro y ξ
  show gluedVal hS x hx (ξ ≫ g) = (x g hg).val ξ
  apply eq_of_preimageSieve hS (ξ ≫ g)
  intro y' η hη
  have hcomp := hx ((ptotFun p).map η ≫ ξ) (𝟙 _) hg hη
    ((Category.assoc _ _ _).trans (Category.id_comp _).symm)
  have hval := congrArg (fun s : AtlasFamily A _ => s.val (𝟙 _)) hcomp
  simp only [famPresheaf_map_apply, AtlasFamily.pull_val, Category.id_comp,
    Category.comp_id] at hval
  have hr := (x g hg).restrict η ξ
  calc η.base ≫ gluedVal hS x hx (ξ ≫ g)
      = (x ((ptotFun p).map η ≫ (ξ ≫ g)) hη).val (𝟙 _) :=
        gluedVal_restrict hS x hx _ η hη
    _ = (x g hg).val ((ptotFun p).map η ≫ ξ) := hval.symm
    _ = η.base ≫ (x g hg).val ξ := hr

set_option backward.isDefEq.respectTransparency false in
/-- The presheaf of compatible families satisfies the sheaf condition for a sieve whose image
under the forgetful functor from the total category of `W` is an fppf cover: the amalgamation
is the glued family, and uniqueness holds by evaluation along the preimage sieve. -/
private theorem famPresheaf_isSheafFor {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {z : W.toSchPseudofunctor.CoGrothendieck} {S : Sieve z}
    (hS : S.functorPushforward (Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor) ∈
      Scheme.fppfTopology z.base) :
    Presieve.IsSheafFor (famPresheaf A) S.arrows := by
  intro x hx
  refine ⟨gluedFamily hS x hx, ?_, ?_⟩
  · intro w g hg
    exact gluedFamily_pull hS x hx g hg
  · intro t ht
    apply AtlasFamily.ext_val
    intro y ξ
    show t.val ξ = gluedVal hS x hx ξ
    apply eq_of_preimageSieve hS ξ
    intro y' η hη
    have htη : t.val ((ptotFun p).map η ≫ ξ) =
        (x ((ptotFun p).map η ≫ ξ) hη).val (𝟙 _) := by
      have hv := congrArg (fun s : AtlasFamily A _ => s.val (𝟙 _))
        (ht ((ptotFun p).map η ≫ ξ) hη)
      simpa [famPresheaf_map_apply, AtlasFamily.pull_val] using hv
    calc η.base ≫ t.val ξ = t.val ((ptotFun p).map η ≫ ξ) := (t.restrict η ξ).symm
      _ = (x ((ptotFun p).map η ≫ ξ) hη).val (𝟙 _) := htη
      _ = η.base ≫ gluedVal hS x hx ξ := (gluedVal_restrict hS x hx ξ η hη).symm

/-- The presheaf of compatible families is a sheaf on the total category of `W` with the
topology restricted from the fppf topology on schemes along the forgetful functor. -/
private theorem famPresheaf_isSheaf {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q) :
    Presheaf.IsSheaf ((Pseudofunctor.CoGrothendieck.forget
        W.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology) (famPresheaf A) := by
  rw [isSheaf_iff_isSheaf_of_type]
  change Presieve.IsSheaf (Precoverage.comap (Pseudofunctor.CoGrothendieck.forget
    W.toSchPseudofunctor) Scheme.fppfTopology.toPrecoverage).toGrothendieck (famPresheaf A)
  rw [Precoverage.isSheaf_toGrothendieck_iff]
  intro X Y f R hR
  apply famPresheaf_isSheafFor
  rw [StackBigFlatSite.forget_pullback_pushforward _ W.isGroupoid f (Sieve.generate R),
    ← Sieve.generate_map_eq_functorPushforward]
  apply Scheme.fppfTopology.pullback_stable
  exact (Scheme.fppfTopology.mem_toPrecoverage_iff _).mp (Precoverage.mem_comap_iff.mp hR)

set_option backward.isDefEq.respectTransparency false in
/-- The discrete pseudofunctor of compatible families is a stack for the topology induced from
schemes along the forgetful functor: separatedness gives descent of morphisms, and the sheaf
condition for `famPresheaf` gives effective descent, following the proof that the discrete
pseudofunctor of a sheaf of sets is a stack. -/
private theorem famPseudofunctor_isStack {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q) :
    (famPseudofunctor A).IsStack
      ((Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor).inducedTopology
        Scheme.fppfTopology) := by
  have hSheaf : Presieve.IsSheaf
      ((Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor).inducedTopology
        Scheme.fppfTopology) (famPresheaf A) :=
    Presieve.isSheaf_of_le _ Functor.inducedTopology_le_restrictedTopology
      ((isSheaf_iff_isSheaf_of_type _ _).mp (famPresheaf_isSheaf A))
  apply Pseudofunctor.IsStack.of_isStackFor
  intro S R hR
  rw [Pseudofunctor.isStackFor_iff]
  have hFor : Presieve.IsSheafFor (famPresheaf A) R.arrows := hSheaf R hR
  have hSep : Presieve.IsSeparatedFor (famPresheaf A) R.arrows := hFor.isSeparatedFor
  refine { faithful := { map_injective := ?_ }
           full := { map_surjective := fun {M N} φ => ?_ }
           essSurj := { mem_essImage := fun D => ?_ } }
  · intro X Y f g _
    apply (ShrinkHoms.inverse _).map_injective
    exact Subsingleton.elim _ _
  · have h_eq : M.as = N.as := by
      apply hSep.ext
      intro Y f hf
      exact Discrete.eq_of_hom ((ShrinkHoms.inverse _).map
        (φ.hom (Presieve.categoryMk R.arrows f hf)))
    refine ⟨(ShrinkHoms.functor _).map (eqToHom (Discrete.ext h_eq)), ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    apply (ShrinkHoms.inverse _).map_injective
    exact Subsingleton.elim _ _
  · let x : Presieve.FamilyOfElements (famPresheaf A) R.arrows :=
      fun {Y} g hg => (D.obj (Presieve.categoryMk R.arrows g hg)).as
    have hx : x.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e
      exact Discrete.eq_of_hom ((ShrinkHoms.inverse _).map
        (D.hom (g₁ ≫ f₁) (i₁ := Presieve.categoryMk R.arrows f₁ h₁)
          (i₂ := Presieve.categoryMk R.arrows f₂ h₂) g₁ g₂ rfl e.symm))
    obtain ⟨t, ht, -⟩ := hFor x hx
    refine ⟨(ShrinkHoms.functor (Discrete (AtlasFamily A S))).obj (Discrete.mk t), ⟨?_⟩⟩
    exact Pseudofunctor.DescentData.isoMk (fun i =>
      (ShrinkHoms.functor _).mapIso (eqToIso (Discrete.ext (ht i.obj.hom i.property))))
      (by
        intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
        apply (ShrinkHoms.inverse _).map_injective
        exact Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The stack of compatible families attached to an atlas action, as a stack in groupoids:
its underlying pseudofunctor is the total pseudofunctor of the discrete pseudofunctor of
compatible families over `W`. -/
private noncomputable def famStack {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q) :
    StackInGroupoids.{u} where
  toSchPseudofunctor := totalStack (famPseudofunctor A)
  isGroupoid T :=
    (totalStack_isStack Scheme.fppfTopology W.toSchPseudofunctor (famPseudofunctor A)
      (fun T => W.isGroupoid T) (fun x => famPseudofunctor_isGroupoid A x)
      W.isStack (famPseudofunctor_isStack A)).1 T
  isStack :=
    (totalStack_isStack Scheme.fppfTopology W.toSchPseudofunctor (famPseudofunctor A)
      (fun T => W.isGroupoid T) (fun x => famPseudofunctor_isGroupoid A x)
      W.isStack (famPseudofunctor_isStack A)).2

set_option backward.isDefEq.respectTransparency false in
/-- The projection from the stack of compatible families to `W`. -/
private noncomputable def famNu {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q) :
    StackInGroupoids.Hom (famStack A) W :=
  totalStackProj (famPseudofunctor A)

set_option backward.isDefEq.respectTransparency false in
/-- The object of the 2-fibre product over `b` determined by a point `t : b ⟶ U'`: its family
is the compatible family built from `t`, its `h_U`-component is the point `t ≫ q`, and the
comparison isomorphism is the identity. -/
private noncomputable def forwardPullbackObj {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q)
    {b : Scheme.{u}ᵒᵖ} (t : b.unop ⟶ U') :
    CategoricalPullback ((famNu A).app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor :=
  ⟨⟨(p.app ⟨b⟩).toFunctor.obj (ptObj (t ≫ q)),
      (ShrinkHoms.functor (Discrete (AtlasFamily A
        ⟨b.unop, (p.app ⟨b⟩).toFunctor.obj (ptObj (t ≫ q))⟩))).obj
        (Discrete.mk (familyOfPoint t rfl))⟩,
    ptObj (t ≫ q), Iso.refl _⟩

set_option backward.isDefEq.respectTransparency false in
/-- The projection from the stack of compatible families sends a morphism in a fibre to its
base arrow in `W`. -/
private theorem famNu_app_map {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q)
    {b : Scheme.{u}ᵒᵖ} {e e' : (famStack A).toSchPseudofunctor.obj ⟨b⟩} (k : e ⟶ e') :
    ((famNu A).app ⟨b⟩).toFunctor.map k = k.base :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Morphisms in the 2-fibre product over `b` of the projection from the stack of compatible
families and `p` are unique: the second component is a morphism in a discrete fibre, the base
of the first component is determined by the compatibility equation, and the fibre component
of the first component is a morphism in a shrunk discrete fibre. -/
private theorem pullbackHom_subsingleton {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q)
    {b : Scheme.{u}ᵒᵖ}
    (c d : CategoricalPullback ((famNu A).app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor) :
    Subsingleton (c ⟶ d) := by
  constructor
  intro φ ψ
  haveI : CategoryTheory.IsDiscrete ((schemeStack U).toSchPseudofunctor.obj ⟨b⟩) := by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  have hsnd : φ.snd = ψ.snd := Subsingleton.elim _ _
  have hbase : ∀ θ : c ⟶ d, θ.fst.base =
      c.iso.hom ≫ (p.app ⟨b⟩).toFunctor.map θ.snd ≫ d.iso.inv := by
    intro θ
    have hw := θ.w
    rw [famNu_app_map] at hw
    calc θ.fst.base = (θ.fst.base ≫ d.iso.hom) ≫ d.iso.inv := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = c.iso.hom ≫ (p.app ⟨b⟩).toFunctor.map θ.snd ≫ d.iso.inv := by
          rw [hw, Category.assoc]
  have hb : φ.fst.base = ψ.fst.base := by rw [hbase φ, hbase ψ, hsnd]
  refine CategoricalPullback.Hom.ext ?_ hsnd
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hb ?_
  apply (ShrinkHoms.inverse _).map_injective
  exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
/-- The object assignment of the functor from the discrete category on points of `U'` over
`b` to the 2-fibre product over `b`. -/
private noncomputable def forwardObjFun {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q)
    (b : Scheme.{u}ᵒᵖ) :
    (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U')).obj ⟨b⟩ →
      CategoricalPullback ((famNu A).app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor :=
  fun X => forwardPullbackObj A X.down.as

set_option backward.isDefEq.respectTransparency false in
/-- The morphism assignment of the functor from the discrete category on points of `U'` over
`b` to the 2-fibre product over `b`: a morphism in the discrete category is an equality of
points, mapped to transport. -/
private noncomputable def forwardMapFun {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q)
    (b : Scheme.{u}ᵒᵖ)
    {X Y : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U')).obj ⟨b⟩} (φ : X ⟶ Y) :
    forwardObjFun A b X ⟶ forwardObjFun A b Y :=
  eqToHom (congrArg (forwardPullbackObj A) (Discrete.eq_of_hom φ))

/-- The forward morphism assignment preserves identities, by uniqueness of morphisms in the
2-fibre product. -/
private theorem forwardMapFun_id {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q)
    (b : Scheme.{u}ᵒᵖ) (X : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U')).obj ⟨b⟩) :
    forwardMapFun A b (𝟙 X) = 𝟙 (forwardObjFun A b X) := by
  haveI : Subsingleton (forwardObjFun A b X ⟶ forwardObjFun A b X) :=
    pullbackHom_subsingleton A _ _
  exact Subsingleton.elim _ _

/-- The forward morphism assignment preserves composition, by uniqueness of morphisms in the
2-fibre product. -/
private theorem forwardMapFun_comp {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q)
    (b : Scheme.{u}ᵒᵖ)
    {X Y Z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U')).obj ⟨b⟩} (φ : X ⟶ Y)
    (ψ : Y ⟶ Z) :
    forwardMapFun A b (φ ≫ ψ) = forwardMapFun A b φ ≫ forwardMapFun A b ψ := by
  haveI : Subsingleton (forwardObjFun A b X ⟶ forwardObjFun A b Z) :=
    pullbackHom_subsingleton A _ _
  exact Subsingleton.elim _ _

/-- The compatible family carried by an object of the fibre over `b` of the stack of compatible
families. -/
private noncomputable def famOf {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {b : Scheme.{u}ᵒᵖ} (e : (famStack A).toSchPseudofunctor.obj ⟨b⟩) :
    AtlasFamily A ⟨b.unop, e.base⟩ :=
  ((ShrinkHoms.inverse (Discrete (AtlasFamily A ⟨b.unop, e.base⟩))).obj e.fiber).as

set_option backward.isDefEq.respectTransparency false in
/-- A morphism in a fibre of the stack of compatible families identifies the family of its source
with the pullback of the family of its target along the image of its base arrow. -/
private theorem famOf_eq_of_hom {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {b : Scheme.{u}ᵒᵖ} {e e' : (famStack A).toSchPseudofunctor.obj ⟨b⟩} (k : e ⟶ e') :
    famOf e = (famOf e').pull ((ι W.toSchPseudofunctor b.unop).map k.base) :=
  Discrete.eq_of_hom ((ShrinkHoms.inverse _).map k.fiber)

set_option backward.isDefEq.respectTransparency false in
/-- A morphism in a fibre of the stack of compatible families from a base arrow and an
identification of the family of the source with the pulled back family of the target. -/
private noncomputable def famHomMk {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {b : Scheme.{u}ᵒᵖ} {e e' : (famStack A).toSchPseudofunctor.obj ⟨b⟩} (k : e.base ⟶ e'.base)
    (h : famOf e = (famOf e').pull ((ι W.toSchPseudofunctor b.unop).map k)) : e ⟶ e' :=
  ⟨k, (ShrinkHoms.functor _).map (eqToHom (congrArg Discrete.mk h))⟩

/-- Two compatible families over the point of `W` determined by `aT` agree when their values at
the identity lift agree. -/
private theorem AtlasFamily.eq_of_val_id {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {T : Scheme.{u}} {aT : T ⟶ U}
    {s s' : AtlasFamily A ⟨T, (p.app ⟨op T⟩).toFunctor.obj (ptObj aT)⟩}
    (h : s.val (y := ⟨T, ptObj aT⟩) (𝟙 _) = s'.val (y := ⟨T, ptObj aT⟩) (𝟙 _)) : s = s' :=
  atlasFamilyEquivOfPoint.injective (Subtype.ext h)

set_option backward.isDefEq.respectTransparency false in
/-- Precomposing a lift with the image of an equality of points of `h_U` does not change the
value of a family. -/
private theorem AtlasFamily.val_map_eqToHom_comp {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} {A : AtlasAction p q}
    {T : Scheme.{u}} {a₁ a₂ : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩} (h : a₁ = a₂)
    {z : W.toSchPseudofunctor.CoGrothendieck} (s : AtlasFamily A z)
    (ξ : (ptotFun p).obj ⟨T, a₂⟩ ⟶ z) :
    s.val (y := ⟨T, a₁⟩)
        ((ι W.toSchPseudofunctor T).map ((p.app ⟨op T⟩).toFunctor.map (eqToHom h)) ≫ ξ) =
      s.val ξ := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact congrArg (fun η => s.val η) (Category.id_comp ξ)

set_option backward.isDefEq.respectTransparency false in
/-- The vertical arrow given by the naturality of `p` followed by the cartesian lift in `W` is
the image under `p` of the cartesian lift in `h_U`. -/
private theorem ι_map_naturality_comp_cartesianLift {W : StackInGroupoids.{u}}
    {U : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) W) {R S : Scheme.{u}}
    (g : R ⟶ S) (a : (schemeStack U).toSchPseudofunctor.obj ⟨op S⟩) :
    (ι W.toSchPseudofunctor R).map ((p.naturality g.op.toLoc).hom.toNatTrans.app a) ≫
        cartesianLift ((p.app ⟨op S⟩).toFunctor.obj a) g =
      (ptotFun p).map (cartesianLift a g) := by
  have h := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_fiber_comp_cartesianLift
    ((ptotFun p).map (cartesianLift a g))
  have hf : ((ptotFun p).map (cartesianLift a g)).fiber =
      (p.naturality g.op.toLoc).hom.toNatTrans.app a := by
    show (p.app ⟨op R⟩).toFunctor.map (𝟙 _) ≫ _ = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hf] at h
  exact h

/-- The first component of the forward object is uniquely an endomorphism. -/
private theorem forward_hthin {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q)
    (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ U') :
    Subsingleton (forwardPullbackObj A x ⟶ forwardPullbackObj A x) :=
  pullbackHom_subsingleton A _ _

/-- The `h_U`-component of the forward object of `x` is the point `x ≫ q`. -/
private theorem forward_hbase {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q)
    (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ U') :
    Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b (forwardPullbackObj A x).snd =
      (yoneda.map q).app b x := by
  have h : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b (forwardPullbackObj A x).snd =
      x ≫ q := pt_ptObj (x ≫ q)
  rw [h]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- A morphism between forward objects forces equal points. -/
private theorem forward_hinj {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q)
    (b : Scheme.{u}ᵒᵖ) (x y : b.unop ⟶ U')
    (h : Nonempty (forwardPullbackObj A x ⟶ forwardPullbackObj A y)) : x = y := by
  obtain ⟨φ⟩ := h
  haveI : CategoryTheory.IsDiscrete ((schemeStack U).toSchPseudofunctor.obj ⟨b⟩) := by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  have hsnd : ptObj (x ≫ q) = ptObj (y ≫ q) := IsDiscrete.eq_of_hom φ.snd
  have hbase : φ.fst.base = (p.app ⟨b⟩).toFunctor.map (eqToHom hsnd) := by
    have hw := φ.w
    rw [famNu_app_map] at hw
    have hφ : φ.snd = eqToHom hsnd := Subsingleton.elim _ _
    rw [hφ] at hw
    exact ((Category.comp_id _).symm.trans hw).trans (Category.id_comp _)
  have hv := congrArg (fun s => s.val (y := ⟨b.unop, ptObj (x ≫ q)⟩) (𝟙 (⟨b.unop, (p.app ⟨op b.unop⟩).toFunctor.obj (ptObj (x ≫ q))⟩ :
        W.toSchPseudofunctor.CoGrothendieck)))
    (famOf_eq_of_hom φ.fst)
  change (familyOfPoint (A := A) x rfl).val (y := ⟨b.unop, ptObj (x ≫ q)⟩) (𝟙 (⟨b.unop, (p.app ⟨op b.unop⟩).toFunctor.obj (ptObj (x ≫ q))⟩ :
        W.toSchPseudofunctor.CoGrothendieck)) =
    (familyOfPoint (A := A) y rfl).val (y := ⟨b.unop, ptObj (x ≫ q)⟩)
      ((𝟙 (⟨b.unop, (p.app ⟨op b.unop⟩).toFunctor.obj (ptObj (x ≫ q))⟩ :
        W.toSchPseudofunctor.CoGrothendieck)) ≫ (ι W.toSchPseudofunctor b.unop).map φ.fst.base) at hv
  refine (familyOfPoint_val_id x rfl).symm.trans (hv.trans ?_)
  refine (congrArg
    (fun ξ => (familyOfPoint (A := A) y rfl).val (y := ⟨b.unop, ptObj (x ≫ q)⟩) ξ)
    ((Category.id_comp _).trans ((congrArg (ι W.toSchPseudofunctor b.unop).map hbase).trans
      (Category.comp_id _).symm))).trans ?_
  refine (AtlasFamily.val_map_eqToHom_comp hsnd _ _).trans ?_
  exact familyOfPoint_val_id y rfl

set_option backward.isDefEq.respectTransparency false in
/-- The forward object of `t` is isomorphic to an object `P` of the 2-fibre product once the
second component of `P` is the point `t ≫ q` and the family of `P`, evaluated along the arrow
forced by the comparison isomorphism of `P`, returns `t`. -/
private theorem forward_iso_of_val {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q)
    {b : Scheme.{u}ᵒᵖ}
    (P : CategoricalPullback ((famNu A).app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor)
    (t : b.unop ⟶ U') (hsnd : ptObj (t ≫ q) = P.snd)
    (hval : (famOf P.fst).val (y := ⟨b.unop, ptObj (t ≫ q)⟩)
      ((ι W.toSchPseudofunctor b.unop).map
        ((p.app ⟨b⟩).toFunctor.map (eqToHom hsnd) ≫ P.iso.inv)) = t) :
    Nonempty (forwardPullbackObj A t ≅ P) := by
  let k : (forwardPullbackObj A t).fst ⟶ P.fst :=
    famHomMk ((p.app ⟨b⟩).toFunctor.map (eqToHom hsnd) ≫ P.iso.inv) (by
      apply AtlasFamily.eq_of_val_id
      change (familyOfPoint (A := A) t rfl).val (y := ⟨b.unop, ptObj (t ≫ q)⟩) (𝟙 (⟨b.unop, (p.app ⟨op b.unop⟩).toFunctor.obj (ptObj (t ≫ q))⟩ :
        W.toSchPseudofunctor.CoGrothendieck)) =
        (famOf P.fst).val (y := ⟨b.unop, ptObj (t ≫ q)⟩) ((𝟙 (⟨b.unop, (p.app ⟨op b.unop⟩).toFunctor.obj (ptObj (t ≫ q))⟩ :
        W.toSchPseudofunctor.CoGrothendieck)) ≫ _)
      exact (familyOfPoint_val_id t rfl).trans (hval.symm.trans
        (congrArg (fun ξ => (famOf P.fst).val (y := ⟨b.unop, ptObj (t ≫ q)⟩) ξ)
          (Category.id_comp _).symm)))
  haveI : IsIso k := @IsGroupoid.all_isIso _ _ ((famStack A).isGroupoid b.unop) _ _ k
  refine ⟨CategoricalPullback.mkIso (asIso k) (eqToIso hsnd) ?_⟩
  rw [asIso_hom, famNu_app_map]
  change ((p.app ⟨b⟩).toFunctor.map (eqToHom hsnd) ≫ P.iso.inv) ≫ P.iso.hom =
    𝟙 _ ≫ (p.app ⟨b⟩).toFunctor.map (eqToHom hsnd)
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Every object of the 2-fibre product over `b` is isomorphic to a forward object. -/
private theorem forward_hsurj {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q)
    (b : Scheme.{u}ᵒᵖ)
    (P : CategoricalPullback ((famNu A).app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor) :
    ∃ x : b.unop ⟶ U', Nonempty (forwardPullbackObj A x ≅ P) := by
  have hP : ptObj (pt (yoneda.obj U) P.snd) = P.snd := by
    apply pt_injective
    rw [pt_ptObj]
  let s' : AtlasFamily A ⟨b.unop,
      (p.app ⟨op b.unop⟩).toFunctor.obj (ptObj (pt (yoneda.obj U) P.snd))⟩ :=
    (famOf P.fst).pull ((ι W.toSchPseudofunctor b.unop).map
      ((p.app ⟨b⟩).toFunctor.map (eqToHom hP) ≫ P.iso.inv))
  let tt := atlasFamilyEquivOfPoint (A := A) s'
  have hsnd : ptObj (tt.1 ≫ q) = P.snd := (congrArg ptObj tt.2).trans hP
  refine ⟨tt.1, forward_iso_of_val A P tt.1 hsnd ?_⟩
  change _ = (famOf P.fst).val (y := ⟨b.unop, ptObj (pt (yoneda.obj U) P.snd)⟩)
    (𝟙 _ ≫ (ι W.toSchPseudofunctor b.unop).map
      ((p.app ⟨b⟩).toFunctor.map (eqToHom hP) ≫ P.iso.inv))
  rw [Category.id_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    AtlasFamily.val_map_eqToHom_comp, AtlasFamily.val_map_eqToHom_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The forward objects are compatible with restriction up to isomorphism. -/
private theorem forward_hres {W : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack U) W} {q : U' ⟶ U} (A : AtlasAction p q)
    {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (x : b.unop ⟶ U') :
    Nonempty (forwardPullbackObj A (v.unop ≫ x) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (famNu A) p v).obj
        (forwardPullbackObj A x)) := by
  have hsnd : ptObj ((v.unop ≫ x) ≫ q) =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (famNu A) p v).obj
        (forwardPullbackObj A x)).snd := by
    apply pt_injective
    rw [pt_ptObj]
    change _ = pt (yoneda.obj U)
      (((schemeStack U).toSchPseudofunctor.map v.unop.op.toLoc).toFunctor.obj (ptObj (x ≫ q)))
    rw [pt_map, pt_ptObj, Category.assoc]
  refine forward_iso_of_val A _ (v.unop ≫ x) hsnd ?_
  have hiso : (forwardPullbackObj A x).iso.hom = 𝟙 _ := rfl
  have hnat : ((famNu A).naturality v.unop.op.toLoc).hom.toNatTrans.app
      (forwardPullbackObj A x).fst = 𝟙 _ := rfl
  have hinvhom : (p.naturality v.unop.op.toLoc).inv.toNatTrans.app (ptObj (x ≫ q)) ≫
      (p.naturality v.unop.op.toLoc).hom.toNatTrans.app (ptObj (x ≫ q)) = 𝟙 _ :=
    congrArg (fun t => t.toNatTrans.app (ptObj (x ≫ q))) (p.naturality v.unop.op.toLoc).inv_hom_id
  have hQ : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (famNu A) p v.unop.op).obj
      (forwardPullbackObj A x)).iso.inv =
      (p.naturality v.unop.op.toLoc).hom.toNatTrans.app (ptObj (x ≫ q)) := by
    apply Iso.inv_ext
    change (TauCeti.Stack.twoFiberProduct.mapIso (famNu A) p v.unop.op
      (forwardPullbackObj A x)).hom ≫ _ = _
    rw [TauCeti.Stack.twoFiberProduct.mapIso_hom, hnat, hiso, CategoryTheory.Functor.map_id,
      Category.id_comp]
    exact (congrArg (fun f => f ≫ (p.naturality v.unop.op.toLoc).hom.toNatTrans.app (ptObj (x ≫ q)))
      (Category.id_comp ((p.naturality v.unop.op.toLoc).inv.toNatTrans.app (ptObj (x ≫ q))))).trans
      hinvhom
  change (familyOfPoint (A := A) x rfl).val (y := ⟨b'.unop, ptObj ((v.unop ≫ x) ≫ q)⟩)
    ((ι W.toSchPseudofunctor b'.unop).map
        ((p.app ⟨b'⟩).toFunctor.map (eqToHom hsnd) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (famNu A) p v.unop.op).obj
            (forwardPullbackObj A x)).iso.inv) ≫
      cartesianLift ((p.app ⟨b⟩).toFunctor.obj (ptObj (x ≫ q))) v.unop) = v.unop ≫ x
  rw [hQ, CategoryTheory.Functor.map_comp,
    Category.assoc ((ι W.toSchPseudofunctor b'.unop).map
      ((p.app ⟨b'⟩).toFunctor.map (eqToHom hsnd))),
    ι_map_naturality_comp_cartesianLift]
  refine (AtlasFamily.val_map_eqToHom_comp hsnd _ _).trans ?_
  refine (congrArg (fun ξ => (familyOfPoint (A := A) x rfl).val ξ)
    (Category.comp_id ((ptotFun p).map (cartesianLift (ptObj (x ≫ q)) v.unop))).symm).trans ?_
  refine ((familyOfPoint (A := A) x rfl).restrict (cartesianLift (ptObj (x ≫ q)) v.unop)
    (𝟙 (⟨b.unop, (p.app ⟨op b.unop⟩).toFunctor.obj (ptObj (x ≫ q))⟩ :
      W.toSchPseudofunctor.CoGrothendieck))).trans ?_
  exact congrArg (v.unop ≫ ·) (familyOfPoint_val_id x rfl)

/-- The stack attached to an action of `h_U ×_W h_U` on `q : U' ⟶ U`: a stack `S` with a morphism
`ν : S ⟶ W` whose base change along `p : h_U ⟶ W` is represented by `q`. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_representable"]
theorem exists_stack_of_atlasAction (W : StackInGroupoids.{u}) {U U' : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (q : U' ⟶ U) (A : AtlasAction p q) :
    ∃ (S : StackInGroupoids.{u}) (ν : StackInGroupoids.Hom S W) (R : SpaceRep ν p),
      Nonempty (Over.mk (yoneda.map q) ≅ Over.mk R.toBase) := by
  obtain ⟨Rrep, e, he⟩ := spaceRep_of_pointClassification (famNu A) p (yoneda.obj U')
    (Spaces.IsAlgebraicSpace.yoneda_obj U') (yoneda.map q)
    (fun b x => forwardPullbackObj A x) (forward_hsurj A) (forward_hinj A) (forward_hthin A)
    (fun v x => forward_hres A v x) (forward_hbase A)
  refine ⟨famStack A, famNu A, Rrep, ⟨Over.isoMk e.symm ?_⟩⟩
  change e.inv ≫ Rrep.toBase = yoneda.map q
  rw [he, Iso.inv_hom_id_assoc]

end HodgeAtoms.Stack
