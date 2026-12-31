module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api

public section

open CategoryTheory CategoryTheory.Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe v u v₂ u₂ w

namespace HodgeAtoms.Stack

/-- Isomorphic strong transformations induce isomorphic functors of Grothendieck
constructions, by an isomorphism lying over identities. -/
theorem grothendieck_map_iso {C : Type u} [Category.{v} C]
    {P Q : LocallyDiscrete C ⥤ᵖ Cat.{v₂, u₂}} {a b : P ⟶ Q} (σ : a ≅ b) :
    ∃ ρ : Pseudofunctor.Grothendieck.map a ≅ Pseudofunctor.Grothendieck.map b,
      ∀ x, (ρ.hom.app x).base = 𝟙 x.base := by
  let j {s : C} {y z : Q.obj ⟨s⟩} (w : y ⟶ z) :
      (⟨s, y⟩ : Pseudofunctor.Grothendieck Q) ⟶ ⟨s, z⟩ :=
    { base := 𝟙 s
      fiber := (Q.mapId ⟨s⟩).hom.toNatTrans.app y ≫ w }
  have post : ∀ {X : Pseudofunctor.Grothendieck Q} {s : C} {y z : Q.obj ⟨s⟩}
      (f : X ⟶ ⟨s, y⟩) (w : y ⟶ z),
      f ≫ j w = { base := f.base, fiber := f.fiber ≫ w } := by
    intro X s y z f w
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ (Category.comp_id _) ?_
    simp [j, Q.mapComp_id_right_hom_app, Strict.rightUnitor_eqToIso,
      ← reassoc_of% Cat.Hom₂.comp_app, PrelaxFunctor.map₂_eqToHom]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have pre : ∀ {Y : Pseudofunctor.Grothendieck Q} {s : C} {x y : Q.obj ⟨s⟩}
      (w : x ⟶ y) (f : (⟨s, y⟩ : Pseudofunctor.Grothendieck Q) ⟶ Y),
      j w ≫ f = { base := f.base, fiber := (Q.map f.base.toLoc).toFunctor.map w ≫ f.fiber } := by
    intro Y s x y w f
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ (Category.id_comp _) ?_
    change eqToHom _ ≫ ((Q.mapComp (𝟙 (⟨s⟩ : LocallyDiscrete C)) f.base.toLoc).hom.toNatTrans.app x ≫
      (Q.map f.base.toLoc).toFunctor.map ((Q.mapId ⟨s⟩).hom.toNatTrans.app x ≫ w) ≫ f.fiber) = _
    erw [Q.mapComp_id_left_hom_app, Category.assoc, ← Functor.map_comp_assoc,
      Cat.Hom.inv_hom_id_toNatTrans_app_assoc]
    simp [Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom, Cat.Hom₂.eqToHom_toNatTrans]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have one : ∀ (s : C) (y : Q.obj ⟨s⟩), j (𝟙 y) = 𝟙 _ := by
    intro s y
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    refine (Category.id_comp _).trans ?_
    exact Category.comp_id _
  have comp : ∀ (s : C) (x y z : Q.obj ⟨s⟩) (w : x ⟶ y) (w' : y ⟶ z),
      j w ≫ j w' = j (w ≫ w') := by
    intro s x y z w w'
    rw [post (j w) w']
    exact Pseudofunctor.Grothendieck.Hom.ext _ _ rfl
      ((Category.id_comp _).trans (Category.assoc _ _ _))
  have nat : ∀ (m : a ⟶ b) {x y : Pseudofunctor.Grothendieck P} (f : x ⟶ y),
      (Pseudofunctor.Grothendieck.map a).map f ≫ j ((m.as.app ⟨y.base⟩).toNatTrans.app y.fiber) =
        j ((m.as.app ⟨x.base⟩).toNatTrans.app x.fiber) ≫
          (Pseudofunctor.Grothendieck.map b).map f := by
    intro m x y f
    have h := congrArg (fun η => η.toNatTrans.app x.fiber) (m.as.naturality f.base.toLoc)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
    have h' : (a.naturality f.base.toLoc).inv.toNatTrans.app x.fiber ≫
          (m.as.app ⟨y.base⟩).toNatTrans.app ((P.map f.base.toLoc).toFunctor.obj x.fiber) =
        (Q.map f.base.toLoc).toFunctor.map ((m.as.app ⟨x.base⟩).toNatTrans.app x.fiber) ≫
          (b.naturality f.base.toLoc).inv.toNatTrans.app x.fiber := by
      rw [← cancel_epi ((a.naturality f.base.toLoc).hom.toNatTrans.app x.fiber),
        ← cancel_mono ((b.naturality f.base.toLoc).hom.toNatTrans.app x.fiber)]
      simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app_assoc,
        Cat.Hom.inv_hom_id_toNatTrans_app, Category.comp_id]
      erw [Category.comp_id]
      exact h
    refine (post ((Pseudofunctor.Grothendieck.map a).map f) _).trans
      (Eq.trans ?_ (pre _ ((Pseudofunctor.Grothendieck.map b).map f)).symm)
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    refine (Category.id_comp _).trans ?_
    change ((a.naturality f.base.toLoc).inv.toNatTrans.app x.fiber ≫
        (a.app ⟨y.base⟩).toFunctor.map f.fiber) ≫ (m.as.app ⟨y.base⟩).toNatTrans.app y.fiber =
      (Q.map f.base.toLoc).toFunctor.map ((m.as.app ⟨x.base⟩).toNatTrans.app x.fiber) ≫
        (b.naturality f.base.toLoc).inv.toNatTrans.app x.fiber ≫
          (b.app ⟨y.base⟩).toFunctor.map f.fiber
    rw [Category.assoc, (m.as.app ⟨y.base⟩).toNatTrans.naturality f.fiber, ← Category.assoc, h',
      Category.assoc]
  have inv : ∀ (s : C) (y : P.obj ⟨s⟩),
      (σ.hom.as.app ⟨s⟩).toNatTrans.app y ≫ (σ.inv.as.app ⟨s⟩).toNatTrans.app y = 𝟙 _ ∧
      (σ.inv.as.app ⟨s⟩).toNatTrans.app y ≫ (σ.hom.as.app ⟨s⟩).toNatTrans.app y = 𝟙 _ := by
    intro s y
    refine ⟨?_, ?_⟩
    · have h := congrArg (fun m => (m.as.app ⟨s⟩).toNatTrans.app y) σ.hom_inv_id
      exact h
    · have h := congrArg (fun m => (m.as.app ⟨s⟩).toNatTrans.app y) σ.inv_hom_id
      exact h
  refine ⟨NatIso.ofComponents (fun x =>
    { hom := j ((σ.hom.as.app ⟨x.base⟩).toNatTrans.app x.fiber)
      inv := j ((σ.inv.as.app ⟨x.base⟩).toNatTrans.app x.fiber)
      hom_inv_id := by
        refine (comp _ _ _ _ _ _).trans ?_
        rw [(inv _ _).1]
        exact one _ _
      inv_hom_id := by
        refine (comp _ _ _ _ _ _).trans ?_
        rw [(inv _ _).2]
        exact one _ _ }) (fun f => nat σ.hom f), fun x => rfl⟩

/-- The naturality comparisons of the identity pseudofunctor of `Cat` are transports. -/
theorem idCat_isoMapOfCommSq_hom_app {X₁ X₂ Y₁ Y₂ : LocallyDiscrete Cat.{v₂, u₂}}
    {t : X₁ ⟶ Y₁} {l : X₁ ⟶ X₂} {r : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂} (sq : CommSq t l r b)
    (x : ((𝟭 Cat.{v₂, u₂}).toPseudofunctor'.obj X₁)) :
    ∃ h, (((𝟭 Cat.{v₂, u₂}).toPseudofunctor'.isoMapOfCommSq sq).hom.toNatTrans.app x) =
      eqToHom h := by
  obtain ⟨⟨t⟩⟩ := t
  obtain ⟨⟨l⟩⟩ := l
  obtain ⟨⟨r⟩⟩ := r
  obtain ⟨⟨b⟩⟩ := b
  rw [Pseudofunctor.isoMapOfCommSq_eq _ sq _ rfl]
  simp only [Pseudofunctor.mapComp', Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Cat.Hom₂.comp_app, Iso.refl_hom, Iso.refl_inv, PrelaxFunctor.map₂Iso_hom, eqToIso.hom,
    PrelaxFunctor.map₂_eqToHom, Cat.Hom₂.eqToHom_toNatTrans, Cat.Hom₂.id_app, eqToHom_app]
  erw [Category.id_comp, Category.id_comp, Category.comp_id]
  refine ⟨?_, rfl⟩
  exact congrArg (fun m => ((𝟭 Cat.{v₂, u₂}).toPseudofunctor'.map m).toFunctor.obj x) sq.w

/-- Composable natural transformations of category-valued functors give, on the total
categories, composable functors whose composite is the functor of the composite, by an
isomorphism over identities. -/
theorem exists_coGrothendieck_mapNatTrans_comp_iso {C : Type u} [Category.{v} C]
    {f g h : Cᵒᵖ ⥤ Cat.{v₂, u₂}} (a : f ⟶ g) (b : g ⟶ h) (c : f ⟶ h) (hc : c = a ≫ b) :
    ∃ θ : Pseudofunctor.CoGrothendieck.map ((𝟭 Cat.{v₂, u₂}).toPseudofunctor'.mapNatTrans a) ⋙
          Pseudofunctor.CoGrothendieck.map ((𝟭 Cat.{v₂, u₂}).toPseudofunctor'.mapNatTrans b) ≅
        Pseudofunctor.CoGrothendieck.map ((𝟭 Cat.{v₂, u₂}).toPseudofunctor'.mapNatTrans c),
      ∀ x, ∃ h, (Pseudofunctor.CoGrothendieck.forget _).map (θ.hom.app x) = eqToHom h := by
  subst hc
  let I := (𝟭 Cat.{v₂, u₂}).toPseudofunctor'
  let σ := (I.mapNatTransComp a b).symm
  refine ⟨(Pseudofunctor.CoGrothendieck.mapCompIso (I.mapNatTrans a) (I.mapNatTrans b)).symm ≪≫
    NatIso.ofComponents (fun x => totalModificationComponent σ x)
      (fun k => totalModificationComponent_naturality σ k), fun x => ⟨rfl, ?_⟩⟩
  change (Pseudofunctor.CoGrothendieck.forget _).map
    ((Pseudofunctor.CoGrothendieck.mapCompIso (I.mapNatTrans a) (I.mapNatTrans b)).inv.app x ≫
      (totalModificationComponent σ x).hom) = 𝟙 _
  have h2 : (Pseudofunctor.CoGrothendieck.forget _).map (totalModificationComponent σ x).hom =
      𝟙 _ := by
    rw [totalModificationComponent_hom]
    rfl
  rw [Functor.map_comp]
  erw [h2, Category.comp_id]
  rfl

/-- Natural transformations of category-valued functors which are isomorphic objectwise,
compatibly with the transition functors, induce isomorphic functors of total categories, by an
isomorphism over identities. -/
theorem exists_coGrothendieck_mapNatTrans_iso {C : Type u} [Category.{v} C]
    {f g : Cᵒᵖ ⥤ Cat.{v₂, u₂}} (a b : f ⟶ g) (κ : ∀ x, a.app x ≅ b.app x)
    (hκ : ∀ {x y : Cᵒᵖ} (t : x ⟶ y) (P : f.obj x), ∃ h₁ h₂,
      (κ y).hom.toNatTrans.app ((f.map t).toFunctor.obj P) =
        eqToHom h₁ ≫ (g.map t).toFunctor.map ((κ x).hom.toNatTrans.app P) ≫ eqToHom h₂) :
    ∃ θ : Pseudofunctor.CoGrothendieck.map ((𝟭 Cat.{v₂, u₂}).toPseudofunctor'.mapNatTrans a) ≅
        Pseudofunctor.CoGrothendieck.map ((𝟭 Cat.{v₂, u₂}).toPseudofunctor'.mapNatTrans b),
      ∀ x, ∃ h, (Pseudofunctor.CoGrothendieck.forget _).map (θ.hom.app x) = eqToHom h := by
  let I := (𝟭 Cat.{v₂, u₂}).toPseudofunctor'
  have σ : Nonempty (I.mapNatTrans a ≅ I.mapNatTrans b) := by
    refine ⟨Pseudofunctor.StrongTrans.isoMk (fun x => κ x.as) (fun {x y} t => ?_)⟩
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext P
    rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Pseudofunctor.mapNatTrans_naturality, Pseudofunctor.mapNatTrans_naturality]
    obtain ⟨h1, e1⟩ := idCat_isoMapOfCommSq_hom_app (CommSq.mk (a.naturality t.as)).toLoc P
    obtain ⟨h2, e2⟩ := idCat_isoMapOfCommSq_hom_app (CommSq.mk (b.naturality t.as)).toLoc P
    obtain ⟨k1, k2, e3⟩ := hκ t.as P
    erw [e1, e2, e3]
    erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl
  obtain ⟨σ⟩ := σ
  refine ⟨NatIso.ofComponents (fun x => totalModificationComponent σ x)
    (fun k => totalModificationComponent_naturality σ k), fun x => ⟨rfl, ?_⟩⟩
  change (Pseudofunctor.CoGrothendieck.forget _).map (totalModificationComponent σ x).hom = 𝟙 _
  rw [totalModificationComponent_hom]
  rfl

end HodgeAtoms.Stack
