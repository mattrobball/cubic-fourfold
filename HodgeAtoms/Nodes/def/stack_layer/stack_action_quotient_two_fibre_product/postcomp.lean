module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.grothendieck_modification
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.grothendieck_modification.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.eq_of_comp_fiberInclusion

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Whiskering on the right preserves composition of functors. -/
theorem whiskeringRight_obj_comp {D C₁ C₂ C₃ : Type*} [Category* D] [Category* C₁]
    [Category* C₂] [Category* C₃] (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) :
    (Functor.whiskeringRight D C₁ C₃).obj (F ⋙ G) =
      (Functor.whiskeringRight D C₁ C₂).obj F ⋙
        (Functor.whiskeringRight D C₂ C₃).obj G :=
  rfl

/-- An isomorphism between the composites of two functors with the fibre inclusion, all of whose
components lie over the identity, is an isomorphism of the functors into the fibre. -/
def fiberIsoOfInclusion {𝒮 𝒳 C : Type*} [Category* 𝒮] [Category* 𝒳] [Category* C]
    {p : 𝒳 ⥤ 𝒮} {S : 𝒮} {F G : C ⥤ p.Fiber S}
    (θ : F ⋙ Functor.Fiber.fiberInclusion ≅ G ⋙ Functor.Fiber.fiberInclusion)
    (hhom : ∀ c, p.IsHomLift (𝟙 S) (θ.hom.app c))
    (hinv : ∀ c, p.IsHomLift (𝟙 S) (θ.inv.app c)) : F ≅ G :=
  NatIso.ofComponents (fun c =>
    { hom := ⟨θ.hom.app c, hhom c⟩
      inv := ⟨θ.inv.app c, hinv c⟩
      hom_inv_id := Functor.Fiber.hom_ext (θ.hom_inv_id_app c)
      inv_hom_id := Functor.Fiber.hom_ext (θ.inv_hom_id_app c) })
    (fun {_ _} Ψ => Functor.Fiber.hom_ext (θ.hom.naturality Ψ))

variable {S : Scheme.{u}} (G : Grp (Over S))
  {F H J : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
  {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H}
  {C : CoherentGroupPresheafAction (yonedaGrp.obj G) J}

/-- Postcomposition with an equivariant map, composed with the fibre inclusion, is
postcomposition with the induced Grothendieck functor. -/
theorem coherentEquivariantMapsPostcomp_comp_fiberInclusion
    (α : A.action ⟶ B.action) (Q : Mod (Over S) G.X) :
    coherentEquivariantMapsPostcomp G α Q ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙
        (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
          (Pseudofunctor.Grothendieck.map α) :=
  rfl

/-- Postcomposition is the functor induced from postcomposition at the level of
Grothendieck constructions. -/
theorem coherentEquivariantMapsPostcomp_eq_induced
    (α : A.action ⟶ B.action) (Q : Mod (Over S) G.X)
    (hF : (Functor.Fiber.fiberInclusion ⋙
          (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
            (Pseudofunctor.Grothendieck.map α)) ⋙
        (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
          (Pseudofunctor.Grothendieck.forget B.action) =
      (Functor.const (CoherentEquivariantMaps G A Q)).obj
        (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))) :
    coherentEquivariantMapsPostcomp G α Q = Functor.Fiber.inducedFunctor hF :=
  eq_of_comp_fiberInclusion
    ((coherentEquivariantMapsPostcomp_comp_fiberInclusion G α Q).trans
      (Functor.Fiber.inducedFunctor_comp hF).symm)

/-- The hypothesis for `coherentEquivariantMapsPostcomp_eq_induced`, proved by
postcomposition with the Grothendieck forgetful functor. -/
theorem coherentEquivariantMapsPostcomp_factors
    (α : A.action ⟶ B.action) (Q : Mod (Over S) G.X) :
    (Functor.Fiber.fiberInclusion ⋙
          (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
            (Pseudofunctor.Grothendieck.map α)) ⋙
        (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
          (Pseudofunctor.Grothendieck.forget B.action) =
      (Functor.const (CoherentEquivariantMaps G A Q)).obj
        (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})) := by
  simp only [Functor.assoc, ← whiskeringRight_obj_comp,
    Pseudofunctor.Grothendieck.map_comp_forget,
    Functor.Fiber.fiberInclusion_comp_eq_const]

/-- Postcomposition respects composition of equivariant maps, up to isomorphism. -/
def coherentEquivariantMapsPostcomp_comp_iso
    (α : A.action ⟶ B.action) (β : B.action ⟶ C.action) (Q : Mod (Over S) G.X) :
    coherentEquivariantMapsPostcomp G α Q ⋙ coherentEquivariantMapsPostcomp G β Q ≅
      coherentEquivariantMapsPostcomp G (α ≫ β) Q := by
  have ha : ∀ Φ : CoherentEquivariantMaps G A Q,
      ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
          (Pseudofunctor.Grothendieck.forget C.action)).obj
        (Φ.val ⋙ Pseudofunctor.Grothendieck.map α ⋙
          Pseudofunctor.Grothendieck.map β) =
        Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}) := by
    intro Φ
    show ((Φ.val ⋙ Pseudofunctor.Grothendieck.map α ⋙
        Pseudofunctor.Grothendieck.map β) ⋙
          Pseudofunctor.Grothendieck.forget C.action) = _
    simp only [Functor.assoc, Pseudofunctor.Grothendieck.map_comp_forget]
    exact Φ.property
  have hb : ∀ Φ : CoherentEquivariantMaps G A Q,
      ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
          (Pseudofunctor.Grothendieck.forget C.action)).obj
        (Φ.val ⋙ Pseudofunctor.Grothendieck.map (α ≫ β)) =
        Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}) := by
    intro Φ
    show ((Φ.val ⋙ Pseudofunctor.Grothendieck.map (α ≫ β)) ⋙
        Pseudofunctor.Grothendieck.forget C.action) = _
    simp only [Functor.assoc, Pseudofunctor.Grothendieck.map_comp_forget]
    exact Φ.property
  have hhom : ∀ Φ : CoherentEquivariantMaps G A Q,
      ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
          (Pseudofunctor.Grothendieck.forget C.action)).IsHomLift
        (CategoryStruct.id
          (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})))
        ((((Functor.whiskeringLeft _ _ _).obj Functor.Fiber.fiberInclusion).mapIso
            ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).mapIso
              (Pseudofunctor.Grothendieck.mapCompIso α β).symm)).hom.app Φ) :=
    fun Φ => CategoryTheory.IsHomLift.of_fac' _ (CategoryStruct.id _) _ (ha Φ) (hb Φ) (by
      ext d
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app,
        Functor.whiskeringRight_obj_map, Functor.whiskeringLeft_obj_map,
        Functor.whiskerRight_app, Functor.Fiber.fiberInclusion, NatTrans.id_app,
        Functor.whiskeringRight_map_app_app, Functor.mapIso_hom, Functor.mapIso_inv,
        Pseudofunctor.Grothendieck.forget_map, CategoryTheory.eqToHom_app,
        eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
      erw [CategoryTheory.eqToHom_app, eqToHom_trans]
      change ((Pseudofunctor.Grothendieck.mapCompIso α β).symm.hom.app
        (Φ.val.obj d)).base = 𝟙 _
      exact rfl)
  have hinv : ∀ Φ : CoherentEquivariantMaps G A Q,
      ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
          (Pseudofunctor.Grothendieck.forget C.action)).IsHomLift
        (CategoryStruct.id
          (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})))
        ((((Functor.whiskeringLeft _ _ _).obj Functor.Fiber.fiberInclusion).mapIso
            ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).mapIso
              (Pseudofunctor.Grothendieck.mapCompIso α β).symm)).inv.app Φ) :=
    fun Φ => CategoryTheory.IsHomLift.of_fac' _ (CategoryStruct.id _) _ (hb Φ) (ha Φ) (by
      ext d
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app,
        Functor.whiskeringRight_obj_map, Functor.whiskeringLeft_obj_map,
        Functor.whiskerRight_app, Functor.Fiber.fiberInclusion, NatTrans.id_app,
        Functor.whiskeringRight_map_app_app, Functor.mapIso_hom, Functor.mapIso_inv,
        Pseudofunctor.Grothendieck.forget_map, CategoryTheory.eqToHom_app,
        eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
      erw [CategoryTheory.eqToHom_app, eqToHom_trans]
      change ((Pseudofunctor.Grothendieck.mapCompIso α β).symm.inv.app
        (Φ.val.obj d)).base = 𝟙 _
      exact rfl)
  exact fiberIsoOfInclusion
      (((Functor.whiskeringLeft _ _ _).obj Functor.Fiber.fiberInclusion).mapIso
        ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).mapIso
          (Pseudofunctor.Grothendieck.mapCompIso α β).symm)) hhom hinv

/-- Postcomposition with an isomorphism of equivariant maps is an isomorphism. -/
def coherentEquivariantMapsPostcomp_iso
    {α β : A.action ⟶ B.action} (e : α ≅ β) (Q : Mod (Over S) G.X) :
    coherentEquivariantMapsPostcomp G α Q ≅
      coherentEquivariantMapsPostcomp G β Q := by
  have ha : ∀ Φ : CoherentEquivariantMaps G A Q,
      ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
          (Pseudofunctor.Grothendieck.forget B.action)).obj
        (Φ.val ⋙ Pseudofunctor.Grothendieck.map α) =
        Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}) := by
    intro Φ
    show ((Φ.val ⋙ Pseudofunctor.Grothendieck.map α) ⋙
        Pseudofunctor.Grothendieck.forget B.action) = _
    simp only [Functor.assoc, Pseudofunctor.Grothendieck.map_comp_forget]
    exact Φ.property
  have hb : ∀ Φ : CoherentEquivariantMaps G A Q,
      ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
          (Pseudofunctor.Grothendieck.forget B.action)).obj
        (Φ.val ⋙ Pseudofunctor.Grothendieck.map β) =
        Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}) := by
    intro Φ
    show ((Φ.val ⋙ Pseudofunctor.Grothendieck.map β) ⋙
        Pseudofunctor.Grothendieck.forget B.action) = _
    simp only [Functor.assoc, Pseudofunctor.Grothendieck.map_comp_forget]
    exact Φ.property
  have hhom : ∀ Φ : CoherentEquivariantMaps G A Q,
      ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
          (Pseudofunctor.Grothendieck.forget B.action)).IsHomLift
        (CategoryStruct.id
          (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})))
        ((((Functor.whiskeringLeft _ _ _).obj Functor.Fiber.fiberInclusion).mapIso
            ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).mapIso
              (grothendieckMapIso e))).hom.app Φ) :=
    fun Φ => CategoryTheory.IsHomLift.of_fac' _ (CategoryStruct.id _) _ (ha Φ) (hb Φ) (by
      ext d
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app,
        Functor.whiskeringRight_obj_map, Functor.whiskeringLeft_obj_map,
        Functor.whiskerRight_app, Functor.Fiber.fiberInclusion, NatTrans.id_app,
        Functor.whiskeringRight_map_app_app, Functor.mapIso_hom, Functor.mapIso_inv,
        Pseudofunctor.Grothendieck.forget_map, CategoryTheory.eqToHom_app,
        eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
      erw [CategoryTheory.eqToHom_app, eqToHom_trans]
      change ((grothendieckMapIso e).hom.app (Φ.val.obj d)).base = 𝟙 _
      exact grothendieckMapIso_hom_app_base e _)
  have hinv : ∀ Φ : CoherentEquivariantMaps G A Q,
      ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
          (Pseudofunctor.Grothendieck.forget B.action)).IsHomLift
        (CategoryStruct.id
          (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})))
        ((((Functor.whiskeringLeft _ _ _).obj Functor.Fiber.fiberInclusion).mapIso
            ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).mapIso
              (grothendieckMapIso e))).inv.app Φ) :=
    fun Φ => CategoryTheory.IsHomLift.of_fac' _ (CategoryStruct.id _) _ (hb Φ) (ha Φ) (by
      ext d
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app,
        Functor.whiskeringRight_obj_map, Functor.whiskeringLeft_obj_map,
        Functor.whiskerRight_app, Functor.Fiber.fiberInclusion, NatTrans.id_app,
        Functor.whiskeringRight_map_app_app, Functor.mapIso_hom, Functor.mapIso_inv,
        Pseudofunctor.Grothendieck.forget_map, CategoryTheory.eqToHom_app,
        eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
      erw [CategoryTheory.eqToHom_app, eqToHom_trans]
      change ((grothendieckMapIso e).inv.app (Φ.val.obj d)).base = 𝟙 _
      exact grothendieckMapIso_inv_app_base e _)
  exact fiberIsoOfInclusion
      (((Functor.whiskeringLeft _ _ _).obj Functor.Fiber.fiberInclusion).mapIso
        ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).mapIso
          (grothendieckMapIso e))) hhom hinv

/-- Postcomposition with the identity is the identity functor. -/
theorem coherentEquivariantMapsPostcomp_id
    (Q : Mod (Over S) G.X) :
    coherentEquivariantMapsPostcomp G (Pseudofunctor.StrongTrans.id A.action) Q =
      𝟭 _ := by
  apply eq_of_comp_fiberInclusion
  have hcomp : coherentEquivariantMapsPostcomp G
        (Pseudofunctor.StrongTrans.id A.action) Q ⋙
        Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙
        (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
          (Pseudofunctor.Grothendieck.map
            (Pseudofunctor.StrongTrans.id A.action)) :=
    coherentEquivariantMapsPostcomp_comp_fiberInclusion G _ Q
  rw [hcomp]
  have hmapid : Pseudofunctor.Grothendieck.map
      (Pseudofunctor.StrongTrans.id A.action) = 𝟭 _ :=
    Pseudofunctor.Grothendieck.map_id_eq A.action
  rw [hmapid, show (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
      (𝟭 A.action.Grothendieck) = 𝟭 _ from rfl]
  simp only [CategoryTheory.Functor.comp_id, CategoryTheory.Functor.id_comp]

/-- Postcomposition with an equivariant map whose components are equivalences
induces an equivalence of equivariant map categories. -/
theorem coherentEquivariantMapsPostcomp_isEquivalence
    (α : A.action ⟶ B.action)
    (hα : ∀ x, (α.app x).toFunctor.IsEquivalence) (Q : Mod (Over S) G.X) :
    (coherentEquivariantMapsPostcomp G α Q).IsEquivalence := by
  haveI : ∀ x, (α.app x).toFunctor.IsEquivalence := hα
  let E := α.equivalenceOfIsEquivalence
  have iso1 : coherentEquivariantMapsPostcomp G α Q ⋙
        coherentEquivariantMapsPostcomp G E.inv Q ≅ 𝟭 _ :=
    (coherentEquivariantMapsPostcomp_comp_iso G α E.inv Q) ≪≫
      (coherentEquivariantMapsPostcomp_iso G E.unit.symm Q).trans
        (eqToIso (coherentEquivariantMapsPostcomp_id G Q))
  have iso2 : coherentEquivariantMapsPostcomp G E.inv Q ⋙
        coherentEquivariantMapsPostcomp G α Q ≅ 𝟭 _ :=
    (coherentEquivariantMapsPostcomp_comp_iso G E.inv α Q) ≪≫
      (coherentEquivariantMapsPostcomp_iso G E.counit Q).trans
        (eqToIso (coherentEquivariantMapsPostcomp_id G Q))
  exact (CategoryTheory.Equivalence.mk (coherentEquivariantMapsPostcomp G α Q)
    (coherentEquivariantMapsPostcomp G E.inv Q) iso1.symm iso2).isEquivalence_functor

end HodgeAtoms.Stack
