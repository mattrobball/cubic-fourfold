module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_trivialPullbackIso.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

/-- The transition isomorphism of the pullbacks of one sheaf along compatible scheme maps. -/
def schemeMapsTrans {B T' T : Scheme.{u}} (L : FiniteLocallyFreeSheaf B) (f : T' ⟶ T)
    (g : T ⟶ B) (g' : T' ⟶ B) (h : f ≫ g = g') :
    (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback g).obj L) ≅
      (FiniteLocallyFreeSheaf.pullback g').obj L :=
  (FiniteLocallyFreeSheaf.pullbackComp f g).app L ≪≫
    eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj L) h)

/-- The transition isomorphism of the pullbacks of one sheaf along compatible scheme maps is
the composite of the pullback compatibility of the maps with the change-of-base isomorphism of
the sheaf along the proof that the first map followed by the second equals the third. -/
theorem schemeMapsTrans_eq {B T' T : Scheme.{u}} (L : FiniteLocallyFreeSheaf B)
    (f : T' ⟶ T) (g : T ⟶ B) (g' : T' ⟶ B) (h : f ≫ g = g') :
    schemeMapsTrans L f g g' h =
      (FiniteLocallyFreeSheaf.pullbackComp f g).app L ≪≫
        eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj L) h) := by
  simp only [schemeMapsTrans]

theorem schemeMapsTrans_id {B T : Scheme.{u}} (L : FiniteLocallyFreeSheaf B)
    (g : T ⟶ B) (h : 𝟙 T ≫ g = g) :
    schemeMapsTrans L (𝟙 T) g g h =
      (FiniteLocallyFreeSheaf.pullbackId T).app ((FiniteLocallyFreeSheaf.pullback g).obj L) := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  have key : ∀ (E : B.Modules) (h' : 𝟙 T ≫ g = g),
      (Scheme.Modules.pullbackComp (𝟙 T) g).hom.app E ≫
          eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj E) h') =
        (Scheme.Modules.pullbackId T).hom.app ((Scheme.Modules.pullback g).obj E) := by
    intro E h'
    have h := congrArg (fun α => α.app E)
      (Scheme.Modules.pseudofunctor_right_unitality (f := g))
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
      eqToHom_app] at h
    erw [Category.comp_id] at h
    rw [← cancel_epi ((Scheme.Modules.pullbackComp (𝟙 T) g).inv.app E), Iso.inv_hom_id_app_assoc]
    exact h.symm
  simp only [schemeMapsTrans, Iso.trans_hom, Iso.app_hom, eqToIso.hom,
    ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
    FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, ObjectProperty.eqToHom_hom, Category.assoc,
    eqToHom_trans]
  have key' : ∀ (F : T.Modules) (_ : (Scheme.Modules.pullback g).obj L.obj = F)
      {X : T.Modules} (p : X = (Scheme.Modules.pullback (𝟙 T)).obj F)
      (q : X = (Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback (𝟙 T)).obj L.obj)
      (r : (Scheme.Modules.pullback (𝟙 T ≫ g)).obj L.obj = F),
      eqToHom q ≫ (Scheme.Modules.pullbackComp (𝟙 T) g).hom.app L.obj ≫ eqToHom r =
        eqToHom p ≫ (Scheme.Modules.pullbackId T).hom.app F := by
    intro F hF X p q r
    subst hF p
    erw [key L.obj h, eqToHom_refl]
    exact (Category.id_comp _).symm
  exact key' _ (FiniteLocallyFreeSheaf.pullback_obj_obj g L).symm _ _ _

theorem schemeMapsTrans_comp {B T'' T' T : Scheme.{u}} (L : FiniteLocallyFreeSheaf B)
    (f : T'' ⟶ T') (f' : T' ⟶ T) (g : T ⟶ B) (g1 : T' ⟶ B) (g2 : T'' ⟶ B)
    (h1 : f' ≫ g = g1) (h2 : f ≫ g1 = g2) (h : (f ≫ f') ≫ g = g2) :
    schemeMapsTrans L (f ≫ f') g g2 h =
      ((FiniteLocallyFreeSheaf.pullbackComp f f').symm.app
          ((FiniteLocallyFreeSheaf.pullback g).obj L) ≪≫
        (FiniteLocallyFreeSheaf.pullback f).mapIso (schemeMapsTrans L f' g g1 h1)) ≪≫
        schemeMapsTrans L f g1 g2 h2 := by
  subst h1
  subst h2
  have key : ∀ (E : B.Modules),
      (Scheme.Modules.pullbackComp (f ≫ f') g).hom.app E =
        (Scheme.Modules.pullbackComp f f').inv.app ((Scheme.Modules.pullback g).obj E) ≫
          (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp f' g).hom.app E) ≫
          (Scheme.Modules.pullbackComp f (f' ≫ g)).hom.app E ≫
          eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj E)
            (Category.assoc f f' g).symm) := by
    intro E
    have h := congrArg (fun α => α.app E)
      (Scheme.Modules.pseudofunctor_associativity (f := f) (g := f') (h := g))
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, eqToHom_app, Category.id_comp] at h
    have h2 := congrArg (fun z =>
      (Scheme.Modules.pullbackComp f f').inv.app ((Scheme.Modules.pullback g).obj E) ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp f' g).hom.app E) ≫
        (Scheme.Modules.pullbackComp f (f' ≫ g)).hom.app E ≫ z) h
    simp only [Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app] at h2
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc] at h2
    exact h2
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp only [schemeMapsTrans, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
    Functor.mapIso_hom, eqToIso.hom, ObjectProperty.FullSubcategory.comp_hom,
    FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
    FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    ObjectProperty.eqToHom_hom, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [key L.obj]
  simp only [Category.assoc, eqToHom_trans]
  have key' : ∀ (F : T.Modules) (_ : (Scheme.Modules.pullback g).obj L.obj = F)
      {W Y : T''.Modules}
      (p1 : W = (Scheme.Modules.pullback (f ≫ f')).obj ((Scheme.Modules.pullback g).obj L.obj))
      (p2 : W = (Scheme.Modules.pullback (f ≫ f')).obj F)
      (q : (Scheme.Modules.pullback f' ⋙ Scheme.Modules.pullback f).obj F =
        (Scheme.Modules.pullback f).obj
          ((Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f').obj L.obj))
      (t : (Scheme.Modules.pullback f).obj
          ((Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f').obj L.obj) ⟶ Y),
      eqToHom p1 ≫ (Scheme.Modules.pullbackComp f f').inv.app
          ((Scheme.Modules.pullback g).obj L.obj) ≫ t =
        eqToHom p2 ≫ (Scheme.Modules.pullbackComp f f').inv.app F ≫ eqToHom q ≫ t := by
    intro F hF W Y p1 p2 q t
    subst hF p2
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp]
  exact key' _ (FiniteLocallyFreeSheaf.pullback_obj_obj g L).symm _ _ _ _

variable {Z : StackInGroupoids.{u}}

/-- The module on a stack obtained by pulling one finite locally free sheaf on a scheme back along
a compatible family of maps from the test schemes. -/
@[blueprint "stack_locally_free_of_scheme_maps"]
def stackFiniteLocallyFree_ofSchemeMaps {B : Scheme.{u}} (L : FiniteLocallyFreeSheaf B)
    (c : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, y.base ⟶ B)
    (hc : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y), f.base ≫ c y = c y') :
    StackFiniteLocallyFreeModule Z :=
  stackFiniteLocallyFree_ofTrans
    (fun y => (FiniteLocallyFreeSheaf.pullback (c y)).obj L)
    (fun {y' y} f => schemeMapsTrans L f.base (c y) (c y') (hc f))
    (fun y => schemeMapsTrans_id L (c y) (hc (𝟙 y)))
    (fun {_ _ _} f g => schemeMapsTrans_comp L f.base g.base _ _ _ (hc g) (hc f) (hc (f ≫ g)))

/-- The test-point sheaves of `stackFiniteLocallyFree_ofSchemeMaps` have the pulled-back ranks. -/
@[blueprint "stack_locally_free_of_scheme_maps_rank"]
theorem stackFiniteLocallyFree_ofSchemeMaps_rank {B : Scheme.{u}} (L : FiniteLocallyFreeSheaf B)
    (c : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, y.base ⟶ B)
    (hc : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y), f.base ≫ c y = c y')
    (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
    ((stackFiniteLocallyFree_ofSchemeMaps L c hc).pullback x).rank t =
      ((FiniteLocallyFreeSheaf.pullback (c x)).obj L).rank t := by
  rfl

/-- Pulling back along a morphism of stacks composes the family of scheme maps. -/
@[blueprint "stack_locally_free_of_scheme_maps_pullback"]
theorem stackFiniteLocallyFree_ofSchemeMaps_pullback {W : StackInGroupoids.{u}} {B : Scheme.{u}}
    (p : StackInGroupoids.Hom W Z) (L : FiniteLocallyFreeSheaf B)
    (c : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, y.base ⟶ B)
    (hc : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y), f.base ≫ c y = c y')
    (c' : ∀ w : W.toSchPseudofunctor.CoGrothendieck, w.base ⟶ B)
    (hc' : ∀ {w' w : W.toSchPseudofunctor.CoGrothendieck} (f : w' ⟶ w), f.base ≫ c' w = c' w')
    (h : ∀ w, c' w = c ((Pseudofunctor.CoGrothendieck.map p).obj w)) :
    Nonempty ((stackFiniteLocallyFree_pullback p
        (stackFiniteLocallyFree_ofSchemeMaps L c hc)).carrier ≅
      (stackFiniteLocallyFree_ofSchemeMaps L c' hc').carrier) := by
  obtain rfl : c' = fun w => c ((Pseudofunctor.CoGrothendieck.map p).obj w) := funext h
  exact ⟨Iso.refl _⟩

/-- A pulled-back module of rank zero everywhere has zero identity. -/
@[blueprint "stack_locally_free_of_scheme_maps_zero"]
theorem stackFiniteLocallyFree_ofSchemeMaps_id_eq_zero {B : Scheme.{u}}
    (L : FiniteLocallyFreeSheaf B)
    (c : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, y.base ⟶ B)
    (hc : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y), f.base ≫ c y = c y')
    (h : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((FiniteLocallyFreeSheaf.pullback (c x)).obj L).rank t = 0) :
    𝟙 (stackFiniteLocallyFree_ofSchemeMaps L c hc).carrier = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro y
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  have hz : IsZero ((FiniteLocallyFreeSheaf.pullback (c y.unop)).obj L).obj :=
    (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mpr (h y.unop)
  have h0 := (IsZero.iff_id_eq_zero _).mp hz
  exact congrArg (fun φ : ((FiniteLocallyFreeSheaf.pullback (c y.unop)).obj L).obj ⟶
      ((FiniteLocallyFreeSheaf.pullback (c y.unop)).obj L).obj => (φ.val.app (op ⊤)) s) h0

/-- Compatible test-point isomorphisms give an isomorphism of the assembled modules. -/
theorem ofTrans_carrier_iso
    (obj₁ obj₂ : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (trans₁ : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (obj₁ y) ≅ obj₁ y')
    (trans₂ : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (obj₂ y) ≅ obj₂ y')
    (id₁ comp₁ id₂ comp₂)
    (φ : ∀ y, obj₁ y ≅ obj₂ y)
    (hφ : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (trans₁ f).hom ≫ (φ y').hom =
        (FiniteLocallyFreeSheaf.pullback f.base).map (φ y).hom ≫ (trans₂ f).hom) :
    Nonempty ((stackFiniteLocallyFree_ofTrans obj₁ trans₁ id₁ comp₁).carrier ≅
      (stackFiniteLocallyFree_ofTrans obj₂ trans₂ id₂ comp₂).carrier) := by
  refine ⟨(SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun y =>
      { hom := (φ y.unop).hom.hom.val.app (op ⊤)
        inv := (φ y.unop).inv.hom.val.app (op ⊤)
        hom_inv_id := by
          have h := congrArg (fun q => q.hom.val.app (op ⊤)) (φ y.unop).hom_inv_id
          exact h
        inv_hom_id := by
          have h := congrArg (fun q => q.hom.val.app (op ⊤)) (φ y.unop).inv_hom_id
          exact h }) (fun {y y'} f => ?_))⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  change (φ y'.unop).hom.hom.app ⊤
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base (obj₁ y.unop)).symm ≫
        (trans₁ f.unop).hom.hom).app ⊤ (f.unop.base.pullbackSections (obj₁ y.unop).obj ⊤ s)) =
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base (obj₂ y.unop)).symm ≫
        (trans₂ f.unop).hom.hom).app ⊤
      (f.unop.base.pullbackSections (obj₂ y.unop).obj ⊤ ((φ y.unop).hom.hom.app ⊤ s))
  have hsec : f.unop.base.pullbackSections (obj₂ y.unop).obj ⊤ ((φ y.unop).hom.hom.app ⊤ s) =
      ((Scheme.Modules.pullback f.unop.base).map (φ y.unop).hom.hom).app ⊤
        (f.unop.base.pullbackSections (obj₁ y.unop).obj ⊤ s) := by
    erw [Scheme.Hom.pullbackSections_apply, Scheme.Hom.pullbackSections_apply]
    have h := (Scheme.Modules.pullbackPushforwardAdjunction f.unop.base).unit.naturality
      (φ y.unop).hom.hom
    exact congrArg (fun q => (q.app ⊤) s) h
  have hmor : (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base (obj₁ y.unop)).symm ≫
        (trans₁ f.unop).hom.hom) ≫ (φ y'.unop).hom.hom =
      (Scheme.Modules.pullback f.unop.base).map (φ y.unop).hom.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base (obj₂ y.unop)).symm ≫
          (trans₂ f.unop).hom.hom := by
    have h := congrArg (fun q => q.hom) (hφ f.unop)
    simp only [ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom, Category.assoc] at h
    rw [Category.assoc, h, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hsec]
  exact congrArg (fun q => (q.app ⊤) (f.unop.base.pullbackSections (obj₁ y.unop).obj ⊤ s)) hmor

/-- If the family of maps factors through a scheme on which the sheaf is trivial, the module is the
unit module. -/
@[blueprint "stack_locally_free_of_scheme_maps_unit"]
theorem stackFiniteLocallyFree_ofSchemeMaps_iso_unit {B S0 : Scheme.{u}}
    (L : FiniteLocallyFreeSheaf B) (j : S0 ⟶ B)
    (e : (FiniteLocallyFreeSheaf.pullback j).obj L ≅
      (InvertibleSheaf.toFiniteLocallyFree S0).obj (InvertibleSheaf.trivial S0))
    (c : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, y.base ⟶ B)
    (hc : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y), f.base ≫ c y = c y')
    (a : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, y.base ⟶ S0)
    (ha : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y), f.base ≫ a y = a y')
    (h : ∀ y, a y ≫ j = c y) :
    Nonempty ((stackFiniteLocallyFree_ofSchemeMaps L c hc).carrier ≅
      (stackFiniteLocallyFree_unit Z).carrier) := by
  have key : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (a : T ⟶ S0) (a' : T' ⟶ S0)
      (g : T ⟶ B) (g' : T' ⟶ B) (ha : f ≫ a = a') (hg : a ≫ j = g) (hg' : a' ≫ j = g')
      (h : f ≫ g = g'),
      (schemeMapsTrans L f g g' h).hom ≫
          (eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj L) hg'.symm) ≪≫
            (FiniteLocallyFreeSheaf.pullbackComp a' j).symm.app L ≪≫
            (FiniteLocallyFreeSheaf.pullback a').mapIso e ≪≫
            finiteLocallyFree_trivialPullbackIso a').hom =
        (FiniteLocallyFreeSheaf.pullback f).map
            (eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj L) hg.symm) ≪≫
              (FiniteLocallyFreeSheaf.pullbackComp a j).symm.app L ≪≫
              (FiniteLocallyFreeSheaf.pullback a).mapIso e ≪≫
              finiteLocallyFree_trivialPullbackIso a).hom ≫
          (finiteLocallyFree_trivialPullbackIso f).hom := by
    intro T' T f a a' g g' ha hg hg' h
    subst ha hg hg'
    have htriv := congrArg Iso.hom (finiteLocallyFree_trivialPullbackIso_comp f a)
    have hcomp := congrArg Iso.hom
      (schemeMapsTrans_comp L f a j (a ≫ j) ((f ≫ a) ≫ j) rfl (by rw [Category.assoc])
        (by rfl))
    have hnat := (FiniteLocallyFreeSheaf.pullbackComp f a).inv.naturality e.hom
    have hA : (schemeMapsTrans L a j (a ≫ j) rfl).hom =
        (FiniteLocallyFreeSheaf.pullbackComp a j).hom.app L := by
      simp [schemeMapsTrans]
    have hB : (schemeMapsTrans L (f ≫ a) j ((f ≫ a) ≫ j) rfl).hom =
        (FiniteLocallyFreeSheaf.pullbackComp (f ≫ a) j).hom.app L := by
      simp [schemeMapsTrans]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom,
      Category.assoc] at htriv hcomp
    rw [hA, hB] at hcomp
    have hIso : (FiniteLocallyFreeSheaf.pullbackComp (f ≫ a) j).app L =
        ((FiniteLocallyFreeSheaf.pullbackComp f a).app
            ((FiniteLocallyFreeSheaf.pullback j).obj L)).symm ≪≫
          (FiniteLocallyFreeSheaf.pullback f).mapIso
            ((FiniteLocallyFreeSheaf.pullbackComp a j).app L) ≪≫
          schemeMapsTrans L f (a ≫ j) ((f ≫ a) ≫ j) h := by
      apply Iso.ext
      simpa only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
        Functor.mapIso_hom] using hcomp
    have hinv := congrArg Iso.inv hIso
    simp only [Iso.trans_inv, Iso.symm_inv, Iso.app_inv, Iso.app_hom, Functor.mapIso_inv,
      Category.assoc] at hinv
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom,
      eqToIso.hom, eqToHom_refl, Category.id_comp, Functor.map_comp, Category.assoc]
    rw [htriv, reassoc_of% hnat, hinv]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_assoc]
  exact ofTrans_carrier_iso _ _ _ _ _ _ _ _
    (fun y => eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj L) (h y).symm) ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp (a y) j).symm.app L ≪≫
      (FiniteLocallyFreeSheaf.pullback (a y)).mapIso e ≪≫
      finiteLocallyFree_trivialPullbackIso (a y))
    (fun {y' y} f => key f.base (a y) (a y') (c y) (c y') (ha f) (h y) (h y') (hc f))

end HodgeAtoms.Stack
