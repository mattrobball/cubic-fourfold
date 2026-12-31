module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.is_etale_chart_germ_at
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import StacksFrontier.CategoryTheory.Limits.FilteredColimitCatTwoFibreProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.is_etale_chart_germ_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_etale_stalk_iso_of_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.birational_principal_divisor_pushforward.germ_point_transport

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Evaluation at the identity of the pullback of a global function along a morphism
of schemes: it is the pullback of the evaluation at the identity. -/
theorem etaleChartPullback_globalFunctionsMap_eval {WU WV : Scheme.{u}} (f' : WV ⟶ WU)
    (sUg : globalFunctions (yoneda.obj WU)) (σU : ↥(Scheme.Γ.obj (op WU)))
    (hσU : sUg.1 ((yoneda.obj WU).elementsMk (op WU) (𝟙 WU)) = σU) :
    (globalFunctionsMap (yoneda.map f') sUg).1
        ((yoneda.obj WV).elementsMk (op WV) (𝟙 WV)) =
      (Scheme.Γ.map f'.op).hom σU := by
  have hflat : (Scheme.Γ.map f'.op).hom σU =
      sUg.1 ((yoneda.obj WU).elementsMk (op WV) f') := by
    have h := sUg.2 (j := (yoneda.obj WU).elementsMk (op WU) (𝟙 WU))
      (j' := (yoneda.obj WU).elementsMk (op WV) f')
      { hom := f'.op, map_val := by simp }
    rw [hσU] at h
    exact h
  calc (globalFunctionsMap (yoneda.map f') sUg).1
        ((yoneda.obj WV).elementsMk (op WV) (𝟙 WV))
      = sUg.1 ((NatTrans.mapElements (yoneda.map f')).obj
          ((yoneda.obj WV).elementsMk (op WV) (𝟙 WV))) :=
        globalFunctionsMap_apply_val _ _ _
    _ = sUg.1 ((yoneda.obj WU).elementsMk (op WV) f') := by
        congr 1
    _ = (Scheme.Γ.map f'.op).hom σU := hflat.symm

/-- Component at one object of the inverse associator for strong transformations of scheme pseudofunctors, as an eqToHom of functor compositions. -/
theorem etaleChartPullback_associator_inv_app : ∀ {F G H I : SchPseudofunctor.{u}} (η : F ⟶ G) (θ : G ⟶ H)
    (ι : H ⟶ I) (a : Scheme.{u}ᵒᵖ) (x : ↥(F.obj ⟨a⟩)),
    ((Bicategory.associator η θ ι).inv.as.app ⟨a⟩).toNatTrans.app x =
      eqToHom (show ((η.app ⟨a⟩).toFunctor ⋙ (θ.app ⟨a⟩).toFunctor ⋙
          (ι.app ⟨a⟩).toFunctor).obj x =
        (((η.app ⟨a⟩).toFunctor ⋙ (θ.app ⟨a⟩).toFunctor) ⋙
          (ι.app ⟨a⟩).toFunctor).obj x from rfl) := by
  intro F G H I η θ ι a x
  simp only [Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.associator_inv_app]
  rfl
/-- Component at one object of the associator for strong transformations of scheme pseudofunctors, as an eqToHom of functor compositions. -/
theorem etaleChartPullback_associator_hom_app : ∀ {F G H I : SchPseudofunctor.{u}} (η : F ⟶ G) (θ : G ⟶ H)
    (ι : H ⟶ I) (a : Scheme.{u}ᵒᵖ) (x : ↥(F.obj ⟨a⟩)),
    ((Bicategory.associator η θ ι).hom.as.app ⟨a⟩).toNatTrans.app x =
      eqToHom (show (((η.app ⟨a⟩).toFunctor ⋙ (θ.app ⟨a⟩).toFunctor) ⋙
          (ι.app ⟨a⟩).toFunctor).obj x =
        ((η.app ⟨a⟩).toFunctor ⋙ (θ.app ⟨a⟩).toFunctor ⋙
          (ι.app ⟨a⟩).toFunctor).obj x from rfl) := by
  intro F G H I η θ ι a x
  simp only [Pseudofunctor.StrongTrans.associator_hom_as_app, Cat.associator_hom_app]
  rfl
/-- Component at one object of a left-whiskered modification of strong transformations, as the original modification component at the whiskering functor's value. -/
theorem etaleChartPullback_whiskerLeft_app : ∀ {F G H : SchPseudofunctor.{u}} (κ : F ⟶ G) {θ ι : G ⟶ H}
    (Γ : θ ⟶ ι) (a : Scheme.{u}ᵒᵖ) (x : ↥(F.obj ⟨a⟩)),
    ((Bicategory.whiskerLeft κ Γ).as.app ⟨a⟩).toNatTrans.app x =
      (Γ.as.app ⟨a⟩).toNatTrans.app ((κ.app ⟨a⟩).toFunctor.obj x) := by
  intro F G H κ θ ι Γ a x
  simp only [Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app]
  rfl
/-- Applying the strong transformation of a scheme morphism sends a test arrow to
postcomposition with that morphism. -/
private theorem etaleChartPullback_ofPresheafHom_obj {WV WU : Scheme.{u}} (j : WV ⟶ WU)
    {T : Scheme.{u}} (h : T ⟶ WV) :
    ((ofPresheafHom (yoneda.map j)).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk h)) =
      ULift.up (Discrete.mk (h ≫ j)) :=
  rfl

/-- Composition of the strong transformations of scheme morphisms is the strong
transformation of the composite morphism. -/
private theorem etaleChartPullback_ofPresheafHom_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    ofPresheafHom (yoneda.map f) ≫ ofPresheafHom (yoneda.map g) =
      ofPresheafHom (yoneda.map (f ≫ g)) :=
  rfl

/-- Scheme-morphism associativity used by the chart square is definitional. -/
private theorem etaleChartPullback_morphism_assoc
    {A B C D : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C) (r : C ⟶ D) :
    (p ≫ q) ≫ r = p ≫ (q ≫ r) :=
  rfl

/-- `eqToHom` does not depend on which proof of the endpoint equality is chosen. -/
private theorem etaleChartPullback_eqToHom_proof_irrel
    {C : Type*} [Category C] {x y : C} (h₁ h₂ : x = y) :
    eqToHom h₁ = eqToHom h₂ := by
  cases h₁
  cases h₂
  rfl

/-- Precomposing the chart-square factorization with a test arrow. -/
private theorem etaleChartPullback_factor_arrow
    {T WV WU V U : Scheme.{u}} (h : T ⟶ WV) (f' : WV ⟶ WU) (jU : WU ⟶ U)
    (jV : WV ⟶ V) (f : V ⟶ U) (hfac : f' ≫ jU = jV ≫ f) :
    (h ≫ f') ≫ jU = (h ≫ jV) ≫ f := by
  rw [etaleChartPullback_morphism_assoc, hfac, ← etaleChartPullback_morphism_assoc]

/-- Postcomposing the open-immersion square with the chart is the same on both paths. -/
private theorem etaleChartPullback_postcomp_eq
    {X : StackInGroupoids.{u}} {U V WU WV : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack U) X)
    (f : V ⟶ U) (jU : WU ⟶ U) (jV : WV ⟶ V) (f' : WV ⟶ WU)
    (hfac : f' ≫ jU = jV ≫ f) :
    (ofPresheafHom (yoneda.map f') ≫ ofPresheafHom (yoneda.map jU)) ≫ a =
      (ofPresheafHom (yoneda.map jV) ≫ ofPresheafHom (yoneda.map f)) ≫ a := by
  have hcomp1 : ofPresheafHom (yoneda.map f') ≫ ofPresheafHom (yoneda.map jU) =
      ofPresheafHom (yoneda.map (f' ≫ jU)) :=
    etaleChartPullback_ofPresheafHom_comp f' jU
  have hcomp2 : ofPresheafHom (yoneda.map jV) ≫ ofPresheafHom (yoneda.map f) =
      ofPresheafHom (yoneda.map (jV ≫ f)) :=
    etaleChartPullback_ofPresheafHom_comp jV f
  have hmid : ofPresheafHom (yoneda.map (f' ≫ jU)) =
      ofPresheafHom (yoneda.map (jV ≫ f)) :=
    congrArg (fun ψ => ofPresheafHom (yoneda.map ψ)) hfac
  have h1 : (ofPresheafHom (yoneda.map f') ≫ ofPresheafHom (yoneda.map jU)) ≫ a =
      ofPresheafHom (yoneda.map (f' ≫ jU)) ≫ a :=
    congrArg (fun ψ => ψ ≫ a) hcomp1
  have h2 : ofPresheafHom (yoneda.map (f' ≫ jU)) ≫ a =
      ofPresheafHom (yoneda.map (jV ≫ f)) ≫ a :=
    congrArg (fun ψ => ψ ≫ a) hmid
  have h3 : ofPresheafHom (yoneda.map (jV ≫ f)) ≫ a =
      (ofPresheafHom (yoneda.map jV) ≫ ofPresheafHom (yoneda.map f)) ≫ a :=
    congrArg (fun ψ => ψ ≫ a) hcomp2.symm
  exact h1.trans (h2.trans h3)

/-- The `eqToHom` for the chart-square factorization, at one test arrow, is the image
under the chart of the `eqToHom` for the underlying scheme-morphism equality. -/
private theorem etaleChartPullback_e1_component
    {X : StackInGroupoids.{u}} {U V WU WV : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack U) X)
    (f : V ⟶ U) (jU : WU ⟶ U) (jV : WV ⟶ V) (f' : WV ⟶ WU)
    (hfac : f' ≫ jU = jV ≫ f) (c : Scheme.{u}ᵒᵖ) (h : c.unop ⟶ WV) :
    eqToHom (congrArg
        (fun φ : (schemeStack WV).toSchPseudofunctor ⟶ X.toSchPseudofunctor =>
          (φ.app ⟨c⟩).toFunctor.obj (ULift.up (Discrete.mk h)))
        (etaleChartPullback_postcomp_eq a f jU jV f' hfac)) =
      (a.app ⟨c⟩).toFunctor.map
        (eqToHom (congrArg (fun w : c.unop ⟶ U => ULift.up (Discrete.mk w))
          (etaleChartPullback_factor_arrow h f' jU jV f hfac))) := by
  have e1p := etaleChartPullback_postcomp_eq a f jU jV f' hfac
  have hcell :
      (((ofPresheafHom (yoneda.map f') ≫ ofPresheafHom (yoneda.map jU)) ≫ a).app ⟨c⟩).toFunctor.obj
          (ULift.up (Discrete.mk h)) =
        (((ofPresheafHom (yoneda.map jV) ≫ ofPresheafHom (yoneda.map f)) ≫ a).app ⟨c⟩).toFunctor.obj
          (ULift.up (Discrete.mk h)) :=
    congrArg
      (fun φ : (schemeStack WV).toSchPseudofunctor ⟶ X.toSchPseudofunctor =>
        (φ.app ⟨c⟩).toFunctor.obj (ULift.up (Discrete.mk h)))
      e1p
  have hArrow := etaleChartPullback_factor_arrow h f' jU jV f hfac
  have h₂ :
      (a.app ⟨c⟩).toFunctor.obj (ULift.up (Discrete.mk ((h ≫ f') ≫ jU))) =
        (a.app ⟨c⟩).toFunctor.obj (ULift.up (Discrete.mk ((h ≫ jV) ≫ f))) :=
    congrArg ((a.app ⟨c⟩).toFunctor.obj)
      (congrArg (fun w : c.unop ⟶ U => ULift.up (Discrete.mk w)) hArrow)
  have hobjL :
      (((ofPresheafHom (yoneda.map f') ≫ ofPresheafHom (yoneda.map jU)) ≫ a).app ⟨c⟩).toFunctor.obj
          (ULift.up (Discrete.mk h)) =
        (a.app ⟨c⟩).toFunctor.obj (ULift.up (Discrete.mk ((h ≫ f') ≫ jU))) :=
    rfl
  have hobjR :
      (((ofPresheafHom (yoneda.map jV) ≫ ofPresheafHom (yoneda.map f)) ≫ a).app ⟨c⟩).toFunctor.obj
          (ULift.up (Discrete.mk h)) =
        (a.app ⟨c⟩).toFunctor.obj (ULift.up (Discrete.mk ((h ≫ jV) ≫ f))) :=
    rfl
  have hcell' := hobjL.symm.trans (hcell.trans hobjR)
  have hmap := (eqToHom_map ((a.app ⟨c⟩).toFunctor)
      (congrArg (fun w : c.unop ⟶ U => ULift.up (Discrete.mk w)) hArrow)).symm
  exact (etaleChartPullback_eqToHom_proof_irrel hcell hcell').trans
    ((etaleChartPullback_eqToHom_proof_irrel hcell' h₂).trans hmap)

/-- Component of a composite modification, as the composite of the components. -/
private theorem etaleChartPullback_comp_hom_app
    {F G : SchPseudofunctor.{u}} {η θ ι : F ⟶ G}
    (Γ : η ⟶ θ) (Δ : θ ⟶ ι) (a : Scheme.{u}ᵒᵖ) (x : ↥(F.obj ⟨a⟩)) :
    (((Γ ≫ Δ).as.app ⟨a⟩).toNatTrans).app x =
      ((Γ.as.app ⟨a⟩).toNatTrans).app x ≫ ((Δ.as.app ⟨a⟩).toNatTrans).app x := by
  have hmod := Pseudofunctor.StrongTrans.homCategory_comp_as_app Γ Δ ⟨a⟩
  rw [hmod]
  have ht := Cat.Hom.toNatTrans_comp (Γ.as.app ⟨a⟩) (Δ.as.app ⟨a⟩)
  rw [ht]
  exact NatTrans.comp_app ((Γ.as.app ⟨a⟩).toNatTrans) ((Δ.as.app ⟨a⟩).toNatTrans) x

/-- Component of a composite isomorphism of strong transformations. -/
private theorem etaleChartPullback_trans_hom_app
    {F G : SchPseudofunctor.{u}} {η θ ι : F ⟶ G}
    (e₁ : η ≅ θ) (e₂ : θ ≅ ι) (a : Scheme.{u}ᵒᵖ) (x : ↥(F.obj ⟨a⟩)) :
    (((e₁ ≪≫ e₂).hom.as.app ⟨a⟩).toNatTrans).app x =
      (((e₁.hom.as.app ⟨a⟩).toNatTrans).app x) ≫
        (((e₂.hom.as.app ⟨a⟩).toNatTrans).app x) := by
  have hsplit := Iso.trans_hom e₁ e₂
  rw [hsplit]
  exact etaleChartPullback_comp_hom_app e₁.hom e₂.hom a x

/-- The inverse associator is the identity on components, because the two associations agree. -/
private theorem etaleChartPullback_associator_inv_app_id
    {F G H I : SchPseudofunctor.{u}} (η : F ⟶ G) (θ : G ⟶ H) (ι : H ⟶ I)
    (a : Scheme.{u}ᵒᵖ) (x : ↥(F.obj ⟨a⟩)) :
    ((Bicategory.associator η θ ι).inv.as.app ⟨a⟩).toNatTrans.app x = 𝟙 _ := by
  rw [etaleChartPullback_associator_inv_app]
  exact CategoryTheory.eqToHom_refl _ _

/-- The associator is the identity on components, because the two associations agree. -/
private theorem etaleChartPullback_associator_hom_app_id
    {F G H I : SchPseudofunctor.{u}} (η : F ⟶ G) (θ : G ⟶ H) (ι : H ⟶ I)
    (a : Scheme.{u}ᵒᵖ) (x : ↥(F.obj ⟨a⟩)) :
    ((Bicategory.associator η θ ι).hom.as.app ⟨a⟩).toNatTrans.app x = 𝟙 _ := by
  rw [etaleChartPullback_associator_hom_app]
  exact CategoryTheory.eqToHom_refl _ _

/-- Project a strong-transformation isomorphism to the underlying natural-transformation component. -/
private theorem etaleChartPullback_proj_hom
    {F G : SchPseudofunctor.{u}} {η θ : F ⟶ G} (e : η ≅ θ)
    (a : Scheme.{u}ᵒᵖ) (x : ↥(F.obj ⟨a⟩)) :
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨a⟩)).app x).hom =
      ((e.hom.as.app ⟨a⟩).toNatTrans).app x :=
  (Iso.app_hom (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨a⟩)) x).trans
    ((congrArg (fun t => t.app x)
        (Cat.Hom.toNatIso_hom (Pseudofunctor.StrongTrans.isoApp e ⟨a⟩))).trans
      (congrArg (fun t => t.toNatTrans.app x)
        (Pseudofunctor.StrongTrans.isoApp_hom e ⟨a⟩)))

/-- Equal isomorphisms of strong transformations have equal hom components. -/
private theorem etaleChartPullback_hom_app_congr
    {F G : SchPseudofunctor.{u}} {η θ : F ⟶ G} {e e' : η ≅ θ}
    (h : e = e') (a : Scheme.{u}ᵒᵖ) (x : ↥(F.obj ⟨a⟩)) :
    ((e.hom.as.app ⟨a⟩).toNatTrans).app x =
      ((e'.hom.as.app ⟨a⟩).toNatTrans).app x :=
  congrArg (fun i => ((i.hom.as.app ⟨a⟩).toNatTrans).app x) h

/-- Rewrite the right factor of a composition. -/
private theorem etaleChartPullback_comp_congr_right
    {C : Type*} [Category C] {X Y Z : C} (g : X ⟶ Y) {f f' : Y ⟶ Z} (h : f = f') :
    g ≫ f = g ≫ f' :=
  congrArg (fun t => g ≫ t) h

/-- Rewrite the left factor of a composition. -/
private theorem etaleChartPullback_comp_congr_left
    {C : Type*} [Category C] {X Y Z : C} {f f' : X ⟶ Y} (h : f = f') (g : Y ⟶ Z) :
    f ≫ g = f' ≫ g :=
  congrArg (fun t => t ≫ g) h

/-- Hom component of a right-associated composite of three isomorphisms. -/
private theorem etaleChartPullback_three_hom_app
    {F G : SchPseudofunctor.{u}} {η θ κ ρ : F ⟶ G}
    (e01 : η ≅ θ) (e12 : θ ≅ κ) (e23 : κ ≅ ρ)
    (a : Scheme.{u}ᵒᵖ) (x : ↥(F.obj ⟨a⟩)) :
    (((e01 ≪≫ (e12 ≪≫ e23)).hom.as.app ⟨a⟩).toNatTrans).app x =
      (((e01.hom.as.app ⟨a⟩).toNatTrans).app x) ≫
        ((((e12.hom.as.app ⟨a⟩).toNatTrans).app x) ≫
          (((e23.hom.as.app ⟨a⟩).toNatTrans).app x)) :=
  (etaleChartPullback_trans_hom_app e01 (e12 ≪≫ e23) a x).trans
    (etaleChartPullback_comp_congr_right
      (((e01.hom.as.app ⟨a⟩).toNatTrans).app x)
      (etaleChartPullback_trans_hom_app e12 e23 a x))

/-- Equal modification components agree after evaluation. -/
private theorem etaleChartPullback_cell_app_congr
    {F G : SchPseudofunctor.{u}} {η θ : F ⟶ G} {Γ Γ' : η ⟶ θ}
    (h : Γ = Γ') (a : Scheme.{u}ᵒᵖ) (x : ↥(F.obj ⟨a⟩)) :
    ((Γ.as.app ⟨a⟩).toNatTrans).app x = ((Γ'.as.app ⟨a⟩).toNatTrans).app x :=
  congrArg (fun m => ((m.as.app ⟨a⟩).toNatTrans).app x) h

/-- Cancel the identity factors around the two surviving chart-square components. -/
private theorem etaleChartPullback_cancel_ids
    {C : Type*} [Category C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (𝟙 X ≫ (f ≫ 𝟙 Y)) ≫ (g ≫ 𝟙 Z) = f ≫ g := by
  rw [Category.comp_id, Category.comp_id, Category.id_comp]

/-- Source part of the generic square: from an equality of the two triple composites
through `a`, an isomorphism between the right-associated composites whose components
are the `eqToHom` of that equality. -/
private theorem etaleChartPullback_generic_source
    {A B C D G : SchPseudofunctor.{u}} (k : A ⟶ B) (l : B ⟶ C) (a : C ⟶ G)
    (j : A ⟶ D) (f : D ⟶ C) (E : (k ≫ l) ≫ a = (j ≫ f) ≫ a) :
    ∃ S : k ≫ (l ≫ a) ≅ j ≫ (f ≫ a), ∀ (c : Scheme.{u}ᵒᵖ) (x : ↥(A.obj ⟨c⟩)),
      ((S.hom.as.app ⟨c⟩).toNatTrans).app x =
        eqToHom (congrArg (fun φ : A ⟶ G => (φ.app ⟨c⟩).toFunctor.obj x) E) := by
  refine ⟨(Bicategory.associator k l a).symm ≪≫ eqToIso E ≪≫
      Bicategory.associator j f a, ?_⟩
  intro c x
  rw [etaleChartPullback_three_hom_app, Iso.symm_hom, eqToIso.hom,
    etaleChartPullback_associator_inv_app_id,
    Pseudofunctor.StrongTrans.eqToHom_as_app, Cat.eqToHom_app,
    etaleChartPullback_associator_hom_app_id]
  erw [Category.comp_id, Category.id_comp]

/-- Target part of the generic square: whiskering `η` on the left by `j` and
reassociating gives an isomorphism whose components are those of `η` at the values
of `j`. -/
private theorem etaleChartPullback_generic_target
    {A C D H G : SchPseudofunctor.{u}} (a : C ⟶ G) (j : A ⟶ D) (f : D ⟶ C)
    (b : D ⟶ H) (g : H ⟶ G) (η : f ≫ a ≅ b ≫ g) :
    ∃ T : j ≫ (f ≫ a) ≅ (j ≫ b) ≫ g, ∀ (c : Scheme.{u}ᵒᵖ) (x : ↥(A.obj ⟨c⟩)),
      ((T.hom.as.app ⟨c⟩).toNatTrans).app x =
        ((η.hom.as.app ⟨c⟩).toNatTrans).app ((j.app ⟨c⟩).toFunctor.obj x) := by
  refine ⟨Bicategory.whiskerLeftIso j η ≪≫ (Bicategory.associator j b g).symm, ?_⟩
  intro c x
  rw [etaleChartPullback_trans_hom_app, Bicategory.whiskerLeftIso_hom, Iso.symm_hom,
    etaleChartPullback_whiskerLeft_app, etaleChartPullback_associator_inv_app_id]
  erw [Category.comp_id]

/-- Generic square of strong transformations: an equality of the two triple composites
through `a` and an isomorphism `η : f ≫ a ≅ b ≫ g` give an isomorphism
`k ≫ (l ≫ a) ≅ (j ≫ b) ≫ g` whose components are the `eqToHom` of the equality
followed by the component of `η` at the value of `j`. -/
private theorem etaleChartPullback_generic_square
    {A B C D H G : SchPseudofunctor.{u}} (k : A ⟶ B) (l : B ⟶ C) (a : C ⟶ G)
    (j : A ⟶ D) (f : D ⟶ C) (b : D ⟶ H) (g : H ⟶ G)
    (E : (k ≫ l) ≫ a = (j ≫ f) ≫ a) (η : f ≫ a ≅ b ≫ g) :
    ∃ I : k ≫ (l ≫ a) ≅ (j ≫ b) ≫ g, ∀ (c : Scheme.{u}ᵒᵖ) (x : ↥(A.obj ⟨c⟩)),
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp I ⟨c⟩)).app x).hom =
        eqToHom (congrArg (fun φ : A ⟶ G => (φ.app ⟨c⟩).toFunctor.obj x) E) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨c⟩)).app
            ((j.app ⟨c⟩).toFunctor.obj x)).hom := by
  obtain ⟨S, hS⟩ := etaleChartPullback_generic_source k l a j f E
  obtain ⟨T, hT⟩ := etaleChartPullback_generic_target a j f b g η
  refine ⟨S ≪≫ T, ?_⟩
  intro c x
  rw [etaleChartPullback_proj_hom, etaleChartPullback_proj_hom,
    etaleChartPullback_trans_hom_app, hS, hT]
  rfl

/-- Concrete component of the generic-square isomorphism at a test arrow over
`WV`: the `eqToHom` factor is the image under `a` of the factored arrow equality,
and the second factor is the chart-square component at the postcomposed arrow. -/
private theorem etaleChartPullback_sectionPair_component
    {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    {U V WU WV : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (b : StackInGroupoids.Hom (schemeStack V) X') (f : V ⟶ U)
    (ηf : @Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (yoneda.map f)) a)
      (Pseudofunctor.StrongTrans.vcomp b g))
    (jU : WU ⟶ U) (jV : WV ⟶ V) (f' : WV ⟶ WU) (hfac : f' ≫ jU = jV ≫ f)
    (I : (ofPresheafHom (yoneda.map f') ≫ ((ofPresheafHom (yoneda.map jU)) ≫ a)) ≅
      (((ofPresheafHom (yoneda.map jV)) ≫ b) ≫ g))
    (hI : ∀ (c : Scheme.{u}ᵒᵖ)
        (x : ↥((schemeStack WV).toSchPseudofunctor.obj ⟨c⟩)),
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp I ⟨c⟩)).app x).hom =
        eqToHom (congrArg
            (fun φ : (schemeStack WV).toSchPseudofunctor ⟶ X.toSchPseudofunctor =>
              (φ.app ⟨c⟩).toFunctor.obj x)
            (etaleChartPullback_postcomp_eq a f jU jV f' hfac)) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηf ⟨c⟩)).app
            (((ofPresheafHom (yoneda.map jV)).app ⟨c⟩).toFunctor.obj x)).hom) :
    ∀ (c : Scheme.{u}ᵒᵖ) (h : c.unop ⟶ WV),
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp I ⟨c⟩)).app
          (ULift.up (Discrete.mk h))).hom ≍
        (a.app ⟨c⟩).toFunctor.map
            (eqToHom (congrArg (fun w : c.unop ⟶ U => ULift.up (Discrete.mk w))
              (etaleChartPullback_factor_arrow h f' jU jV f hfac))) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηf ⟨c⟩)).app
            (ULift.up (Discrete.mk (h ≫ jV)))).hom := by
  intro c h
  have hcomp := hI c (ULift.up (Discrete.mk h))
  have he1 := etaleChartPullback_e1_component a f jU jV f' hfac c h
  -- The point `((ofPresheafHom (yoneda.map jV)).app ⟨c⟩).toFunctor.obj x` is
  -- definitionally `ULift.up (Discrete.mk (h ≫ jV))`
  -- (`etaleChartPullback_ofPresheafHom_obj` is `rfl`), so no transport is needed.
  rw [he1] at hcomp
  exact heq_of_eq hcomp

/-- The section pair over a restricted chart, from the chart-square 2-cell whiskered
along the open immersion, with its component formula. -/
private theorem etaleChartPullback_sectionPair {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {U V WU WV : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (b : StackInGroupoids.Hom (schemeStack V) X') (f : V ⟶ U)
    (ηf : @Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (yoneda.map f)) a)
      (Pseudofunctor.StrongTrans.vcomp b g))
    (jU : WU ⟶ U) (jV : WV ⟶ V) (f' : WV ⟶ WU) (hfac : f' ≫ jU = jV ≫ f)
    (hWU : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map jU)).vcomp a))
    (hWV : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map jV)).vcomp b)) :
    ∃ sp : ((sectionPairFunctor g hX hX').obj
        ⟨AlgSpace.ofScheme.obj WU, (ofPresheafHom (yoneda.map jU)).vcomp a, hWU⟩).obj.obj
        (op ⟨AlgSpace.ofScheme.obj WV, (ofPresheafHom (yoneda.map jV)).vcomp b, hWV⟩),
      ∃ _hsp1 : sp.1 = AlgSpace.ofScheme.map f',
      ∀ (c : Scheme.{u}ᵒᵖ) (h : c.unop ⟶ WV),
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨c⟩)).app
            (ULift.up (Discrete.mk h))).hom ≍
          (a.app ⟨c⟩).toFunctor.map
              (eqToHom (congrArg (fun w : c.unop ⟶ U => ULift.up (Discrete.mk w))
                (etaleChartPullback_factor_arrow h f' jU jV f hfac))) ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηf ⟨c⟩)).app
              (ULift.up (Discrete.mk (h ≫ jV)))).hom := by
  obtain ⟨I, hI⟩ := etaleChartPullback_generic_square
    (ofPresheafHom (yoneda.map f')) (ofPresheafHom (yoneda.map jU)) a
    (ofPresheafHom (yoneda.map jV)) (ofPresheafHom (yoneda.map f)) b g
    (etaleChartPullback_postcomp_eq a f jU jV f' hfac) ηf
  refine ⟨⟨AlgSpace.ofScheme.map f', I⟩, rfl, ?_⟩
  intro c h
  exact etaleChartPullback_sectionPair_component g a b f ηf jU jV f' hfac I hI c h

/-- Evaluating the pullback of the represented global function of a section over `O`
at the identity of the preimage open is the image of that section under `f`, read
through the preimage top isomorphism. The restriction square
`(f ∣_ O) ≫ O.ι = (f ⁻¹ᵁ O).ι ≫ f` is `morphismRestrict_ι`. -/
theorem etaleChartPullback_restrict_topIso_eval {V U : Scheme.{u}} (f : V ⟶ U)
    (O : U.Opens) (σ : ↥(U.presheaf.obj (op O))) :
    (globalFunctionsMap (yoneda.map (f ∣_ O))
        ((representedGlobalSectionsEvaluation O.toScheme).symm
          (O.topIso.inv.hom σ))).1
      ((yoneda.obj (f ⁻¹ᵁ O).toScheme).elementsMk
        (op (f ⁻¹ᵁ O).toScheme) (𝟙 (f ⁻¹ᵁ O).toScheme)) =
      ((f ⁻¹ᵁ O).topIso.inv).hom ((f.app O).hom σ) := by
  have _hfac : (f ∣_ O) ≫ O.ι = (f ⁻¹ᵁ O).ι ≫ f := morphismRestrict_ι f O
  have hσU :
      ((representedGlobalSectionsEvaluation O.toScheme).symm (O.topIso.inv.hom σ)).1
        ((yoneda.obj O.toScheme).elementsMk (op O.toScheme) (𝟙 O.toScheme)) =
        O.topIso.inv.hom σ := by
    rw [← representedGlobalSectionsEvaluation_apply]
    exact RingEquiv.apply_symm_apply _ _
  have hsquare : (f ∣_ O).appTop ≫ (f ⁻¹ᵁ O).topIso.hom = O.topIso.hom ≫ f.app O := by
    rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Scheme.Hom.appLE_eq_app]
  have h : O.topIso.inv ≫ (f ∣_ O).appTop = f.app O ≫ (f ⁻¹ᵁ O).topIso.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hsquare, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have happ : ((f ∣_ O).appTop).hom (O.topIso.inv.hom σ) =
      ((f ⁻¹ᵁ O).topIso.inv).hom ((f.app O).hom σ) :=
    ConcreteCategory.congr_hom h σ
  -- The chart square uses `hfac`; the section comparison is `happ`.
  rw [← representedGlobalSectionsEvaluation_apply]
  rw [representedGlobalSectionsEvaluation_apply,
    etaleChartPullback_globalFunctionsMap_eval (f ∣_ O) _ (O.topIso.inv.hom σ) hσU,
    Scheme.Γ_map_op]
  exact happ

/-- The stalk map of the preimage open inclusion sends the image of a germ under
`f.stalkMap` to the germ of the pulled-back represented function. -/
theorem etaleChartPullback_preimage_germ_premise {V U : Scheme.{u}} (f : V ⟶ U)
    (O : U.Opens) {y : ↥V} (hy : f y ∈ O) (σ : ↥(U.presheaf.obj (op O)))
    (a : ↥(U.presheaf.stalk (f y)))
    (hgerm : (U.presheaf.germ O (f y) hy).hom σ = a)
    (pt : ↥(f ⁻¹ᵁ O).toScheme) (hpt : (f ⁻¹ᵁ O).ι pt = y) :
    ((f ⁻¹ᵁ O).ι.stalkMap pt).hom
        (cast (congrArg (fun v : ↥V => ↥(V.presheaf.stalk v)) hpt.symm)
          ((f.stalkMap y).hom a)) =
      ((f ⁻¹ᵁ O).toScheme.presheaf.germ ⊤ pt (by trivial)).hom
        ((globalFunctionsMap (yoneda.map (f ∣_ O))
            ((representedGlobalSectionsEvaluation O.toScheme).symm
              (O.topIso.inv.hom σ))).1
          ((yoneda.obj (f ⁻¹ᵁ O).toScheme).elementsMk
            (op (f ⁻¹ᵁ O).toScheme) (𝟙 (f ⁻¹ᵁ O).toScheme))) := by
  set τ : ↥(V.presheaf.obj (op (f ⁻¹ᵁ O))) := (f.app O).hom σ
  have hga : (f.stalkMap y).hom a =
      (V.presheaf.germ (f ⁻¹ᵁ O) y hy).hom τ := by
    rw [← hgerm]
    exact Scheme.Hom.germ_stalkMap_apply f O y hy σ
  have hptmem : (f ⁻¹ᵁ O).ι pt ∈ f ⁻¹ᵁ O := pt.2
  have hcast :
      (V.presheaf.germ (f ⁻¹ᵁ O) ((f ⁻¹ᵁ O).ι pt) hptmem).hom τ =
        cast (congrArg (fun v : ↥V => ↥(V.presheaf.stalk v)) hpt.symm)
          ((V.presheaf.germ (f ⁻¹ᵁ O) y hy).hom τ) := by
    -- germ_(ι pt) = (germ_y ≫ eqToIso.inv).hom = cast germ_y via germ_point_transport
    refine Eq.trans ?_ (Eq.trans (congrArg (fun g => g.hom τ)
        (HodgeAtoms.germ_point_transport (C := CommRingCat.{u}) V.presheaf (f ⁻¹ᵁ O) y
          ((f ⁻¹ᵁ O).ι pt) hpt hy).symm) ?_)
    · rfl
    · rw [ConcreteCategory.comp_apply]
      subst hpt
      rfl
  let WV := (f ⁻¹ᵁ O).toScheme
  let e : (⊤ : WV.Opens) ≤ (f ⁻¹ᵁ O).ι ⁻¹ᵁ (f ⁻¹ᵁ O) := (f ⁻¹ᵁ O).ι_preimage_self.ge
  have hstalkOpen :
      ((f ⁻¹ᵁ O).ι.stalkMap pt).hom
          ((V.presheaf.germ (f ⁻¹ᵁ O) ((f ⁻¹ᵁ O).ι pt) hptmem).hom τ) =
        (WV.presheaf.germ ⊤ pt (by trivial)).hom ((f ⁻¹ᵁ O).topIso.inv.hom τ) := by
    calc ((f ⁻¹ᵁ O).ι.stalkMap pt).hom
          ((V.presheaf.germ (f ⁻¹ᵁ O) ((f ⁻¹ᵁ O).ι pt) hptmem).hom τ)
        = (WV.presheaf.germ ((f ⁻¹ᵁ O).ι ⁻¹ᵁ (f ⁻¹ᵁ O)) pt hptmem).hom
            (((f ⁻¹ᵁ O).ι.app (f ⁻¹ᵁ O)).hom τ) :=
          Scheme.Hom.germ_stalkMap_apply (f ⁻¹ᵁ O).ι (f ⁻¹ᵁ O) pt hptmem τ
      _ = (WV.presheaf.germ ⊤ pt (by trivial)).hom
            ((WV.presheaf.map (homOfLE e).op).hom (((f ⁻¹ᵁ O).ι.app (f ⁻¹ᵁ O)).hom τ)) :=
          (TopCat.Presheaf.germ_res_apply WV.presheaf (homOfLE e) pt (by trivial)
            (((f ⁻¹ᵁ O).ι.app (f ⁻¹ᵁ O)).hom τ)).symm
      _ = (WV.presheaf.germ ⊤ pt (by trivial)).hom ((f ⁻¹ᵁ O).topIso.inv.hom τ) := by
          congr 1
          have happ : (((f ⁻¹ᵁ O).ι.appLE (f ⁻¹ᵁ O) ⊤ e).hom τ) =
              ((WV.presheaf.map (homOfLE e).op).hom (((f ⁻¹ᵁ O).ι.app (f ⁻¹ᵁ O)).hom τ)) := by
            rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply]
          rw [← happ]
          have hι : (f ⁻¹ᵁ O).ι.appLE (f ⁻¹ᵁ O) ⊤ e = (f ⁻¹ᵁ O).topIso.inv := by
            rw [Scheme.Opens.ι_appLE]
            simp only [Scheme.Opens.topIso]
            congr 1
          rw [hι]
  have hsec := etaleChartPullback_restrict_topIso_eval f O σ
  calc (((f ⁻¹ᵁ O).ι.stalkMap pt).hom
        (cast (congrArg (fun v : ↥V => ↥(V.presheaf.stalk v)) hpt.symm)
          ((f.stalkMap y).hom a)))
      = ((f ⁻¹ᵁ O).ι.stalkMap pt).hom
          ((V.presheaf.germ (f ⁻¹ᵁ O) ((f ⁻¹ᵁ O).ι pt) hptmem).hom τ) := by
        congr 1
        rw [hga, ← hcast]
    _ = (WV.presheaf.germ ⊤ pt (by trivial)).hom ((f ⁻¹ᵁ O).topIso.inv.hom τ) := hstalkOpen
    _ = ((f ⁻¹ᵁ O).toScheme.presheaf.germ ⊤ pt (by trivial)).hom
          ((globalFunctionsMap (yoneda.map (f ∣_ O))
              ((representedGlobalSectionsEvaluation O.toScheme).symm
                (O.topIso.inv.hom σ))).1
            ((yoneda.obj (f ⁻¹ᵁ O).toScheme).elementsMk
              (op (f ⁻¹ᵁ O).toScheme) (𝟙 (f ⁻¹ᵁ O).toScheme))) := by
        congr 1
        exact hsec.symm

/-- A functor sends the `eqToIso` of a self-equality to the identity. -/
private theorem etaleChartPullback_mapIso_eqToIso_rfl {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {x : C} (h : x = x) : (F.mapIso (eqToIso h)).hom = 𝟙 (F.obj x) := by
  simp

/-- A functor sends an `eqToHom` followed by the `eqToIso` back to the identity. -/
private theorem etaleChartPullback_map_eqToHom_mapIso {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {x y : C} (h : x = y) (h' : y = x) :
    F.map (eqToHom h) ≫ (F.mapIso (eqToIso h')).hom = 𝟙 (F.obj x) := by
  subst h
  simp

/-- An element is the inverse image of its image under a natural isomorphism of
functors to types. -/
private theorem etaleChartPullback_eq_inv_app {C : Type*} [Category C]
    {F G : C ⥤ Type (u + 1)} (e : F ≅ G) (W : C) (a : F.obj W) (b : G.obj W)
    (h : e.hom.app W a = b) : a = e.inv.app W b := by
  subst h
  simp

/-- An element whose cast is `b` is the cast back of `b`. -/
private theorem etaleChartPullback_eq_cast_symm {α β : Type (u + 1)} (h : α = β) (a : α) (b : β)
    (hab : cast h a = b) : a = cast h.symm b := by
  subst h
  exact hab

/-- The inverse of the component of a strong-transformation isomorphism is the component
of the inverse isomorphism. -/
private theorem etaleChartPullback_symm_hom_eq_inv
    {F G : SchPseudofunctor.{u}} {η θ : F ⟶ G} (e : η ≅ θ)
    (c : Scheme.{u}ᵒᵖ) (z : ↥(F.obj ⟨c⟩)) :
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e.symm ⟨c⟩)).app z).hom =
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨c⟩)).app z).inv := by
  rw [etaleChartPullback_proj_hom, Iso.app_inv, Cat.Hom.toNatIso_inv,
    Pseudofunctor.StrongTrans.isoApp_inv]
  rfl

/-- The isomorphism identity behind the point comparison, in an arbitrary pair of
categories: the identity-like factors drop out, the section-pair component is the
factor-arrow map followed by the inverse of `K`, and `ηS` factors through `K`. -/
private theorem etaleChartPullback_point_iso_eq {𝒳' 𝒳 : Type*} [Category 𝒳'] [Category 𝒳]
    (G : 𝒳' ⥤ 𝒳) {x0 y : 𝒳'} {Q R : 𝒳}
    (ηT : y ≅ x0) (i1 i2 : y ≅ y) (hi1 : i1.hom = 𝟙 y) (hi2 : i2.hom = 𝟙 y)
    (J : Q ≅ G.obj y) (m3 : Q ⟶ Q) (hm3 : m3 = 𝟙 Q)
    (ηS : R ≅ G.obj x0) (i4 : R ≅ Q) (K : G.obj y ≅ R) (A : Q ⟶ R)
    (hA : A ≫ i4.hom = 𝟙 Q) (hJ : J.hom = A ≫ K.inv)
    (hS : ηS.inv = (G.mapIso ηT).inv ≫ K.hom) :
    (G.mapIso ((ηT.symm ≪≫ i1) ≪≫ i2) ≪≫ J.symm).hom ≫ m3 = (ηS.symm ≪≫ i4).hom := by
  have hJinv : J.inv = K.hom ≫ i4.hom := Iso.inv_ext (by
    rw [hJ, Category.assoc, Iso.inv_hom_id_assoc, hA])
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, hi1, hi2, hm3, hJinv, hS,
    Functor.mapIso_inv, Category.comp_id,
    Category.assoc]

/-- The section-pair germ of the pointed `V`-chart lift is the pointed `U`-chart lift,
when the `U` lift is the `V` lift followed by the restriction `f'`. -/
private theorem etaleChartPullback_point_transport {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {U V WU WV : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (b : StackInGroupoids.Hom (schemeStack V) X') (f : V ⟶ U)
    (ηsq : Iso (C := (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (b ≫ g) (ofPresheafHom (yoneda.map f) ≫ a))
    (jU : WU ⟶ U) (jV : WV ⟶ V) (f' : WV ⟶ WU) (hfac : f' ≫ jU = jV ≫ f)
    (hWU : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map jU)).vcomp a))
    (hWV : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map jV)).vcomp b))
    (s : Spec (CommRingCat.of x.K) ⟶ U) (t : Spec (CommRingCat.of x.K) ⟶ V)
    (htf : t ≫ f = s)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (ηS : (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk s)) ≅
        (g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          ((x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))))
    (hcompatSq :
      ((g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map ηT.hom) ≫ ηS.inv =
        ((ηsq.hom.as.app ⟨op (Spec (CommRingCat.of x.K))⟩).toNatTrans.app
          (ULift.up (Discrete.mk t))) ≫
          (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
            (eqToHom ((etaleChartPullback_ofPresheafHom_obj f t).trans
              (congrArg (fun w => ULift.up (Discrete.mk w)) htf))))
    (lV : Spec (CommRingCat.of x.K) ⟶ WV) (hlV : lV ≫ jV = t) (hlU : (lV ≫ f') ≫ jU = s)
    (q : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor))
    (eq : q.fiber ≅ geometricPointEtaleFiber
      ({ K := x.K, point := x.point.vcomp g } : GeometricPoint X).point)
    (hq : q.fiber = sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1)))
    (hEqVal : ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (z : p.fiber.obj W')
      (sp : ((sectionPairFunctor g hX hX').obj W).obj.obj (op W')),
      cast (congrArg (fun F => F.obj W) (geometricPointEtaleFiber_eq_functor (x.point.vcomp g)))
          (eq.hom.app W (cast (congrArg (fun F => F.obj W) hq.symm)
            (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))) =
        { fst := Discrete.mk ()
          snd := ULift.up (Discrete.mk (sp.1.hom.app (op (Spec (CommRingCat.of x.K)))
            ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point)) (e.hom.app W' z)).snd.down.as)))
          iso := (g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
              ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point)) (e.hom.app W' z)).iso ≪≫ (W'.v.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
                (eqToIso (ULift.up_down ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point)) (e.hom.app W' z)).snd)).symm)) ≪≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2
                ⟨op (Spec (CommRingCat.of x.K))⟩)).app
              (ULift.up (Discrete.mk ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point)) (e.hom.app W' z)).snd.down.as)))).symm })
    (sp : ((sectionPairFunctor g hX hX').obj
        ⟨AlgSpace.ofScheme.obj WU, (ofPresheafHom (yoneda.map jU)).vcomp a, hWU⟩).obj.obj
        (op ⟨AlgSpace.ofScheme.obj WV, (ofPresheafHom (yoneda.map jV)).vcomp b, hWV⟩))
    (hsp1 : sp.1 = AlgSpace.ofScheme.map f')
    (hspc : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2
          ⟨op (Spec (CommRingCat.of x.K))⟩)).app (ULift.up (Discrete.mk lV))).hom ≍
        (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
            (eqToHom (congrArg (fun w => ULift.up (Discrete.mk w))
              (etaleChartPullback_factor_arrow lV f' jU jV f hfac))) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηsq.symm
            ⟨op (Spec (CommRingCat.of x.K))⟩)).app
              (ULift.up (Discrete.mk (lV ≫ jV)))).hom) :
    cast (congrArg (fun F => F.obj
        ⟨AlgSpace.ofScheme.obj WU, (ofPresheafHom (yoneda.map jU)).vcomp a, hWU⟩) hq.symm)
        (p.toPresheafFiber
          ⟨AlgSpace.ofScheme.obj WV, (ofPresheafHom (yoneda.map jV)).vcomp b, hWV⟩
          (e.inv.app _ (cast (congrArg (fun F => F.obj
              ⟨AlgSpace.ofScheme.obj WV, (ofPresheafHom (yoneda.map jV)).vcomp b, hWV⟩)
              (geometricPointEtaleFiber_eq_functor x.point)).symm
            ({ fst := Discrete.mk ()
               snd := ULift.up (Discrete.mk lV)
               iso := ηT.symm ≪≫ (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
                 (eqToIso (congrArg (fun k => ULift.up (Discrete.mk k)) hlV.symm)) } :
              geometricPointEtaleFiberValue x.point
                ⟨AlgSpace.ofScheme.obj WV, (ofPresheafHom (yoneda.map jV)).vcomp b, hWV⟩)))
          ((sectionPairFunctor g hX hX').obj
            ⟨AlgSpace.ofScheme.obj WU, (ofPresheafHom (yoneda.map jU)).vcomp a, hWU⟩).obj sp) =
      eq.inv.app _ (cast (congrArg (fun F => F.obj
          ⟨AlgSpace.ofScheme.obj WU, (ofPresheafHom (yoneda.map jU)).vcomp a, hWU⟩)
          (geometricPointEtaleFiber_eq_functor (x.point.vcomp g))).symm
        ({ fst := Discrete.mk ()
           snd := ULift.up (Discrete.mk (lV ≫ f'))
           iso := ηS.symm ≪≫ (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
             (eqToIso (congrArg (fun k => ULift.up (Discrete.mk k)) hlU.symm)) } :
          geometricPointEtaleFiberValue (x.point.vcomp g)
            ⟨AlgSpace.ofScheme.obj WU, (ofPresheafHom (yoneda.map jU)).vcomp a, hWU⟩)) := by
  subst hlV htf
  obtain ⟨k, I⟩ := sp
  dsimp only at hsp1
  subst hsp1
  have hJ := eq_of_heq hspc
  apply etaleChartPullback_eq_inv_app
  apply etaleChartPullback_eq_cast_symm (congrArg (fun F => F.obj
    ⟨AlgSpace.ofScheme.obj WU, (ofPresheafHom (yoneda.map jU)).vcomp a, hWU⟩)
    (geometricPointEtaleFiber_eq_functor (x.point.vcomp g)))
  refine (hEqVal _ _ _ _).trans ?_
  generalize hw : cast (congrArg (fun F => F.obj
    ⟨AlgSpace.ofScheme.obj WV, (ofPresheafHom (yoneda.map jV)).vcomp b, hWV⟩)
    (geometricPointEtaleFiber_eq_functor x.point)) (e.hom.app _ (e.inv.app _ _)) = w
  have hw' := hw
  simp only [Iso.inv_hom_id_app_apply, cast_cast, cast_eq] at hw'
  subst hw'
  refine Stacks.CategoryTheory.Cat.categoricalPullback_obj_ext rfl rfl ?_
  simp only [eqToHom_refl, Category.id_comp]
  refine Eq.trans ?_ (Category.comp_id _).symm
  refine (Category.comp_id _).symm.trans ?_
  have hsym : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηsq.symm
      ⟨op (Spec (CommRingCat.of x.K))⟩)).app (ULift.up (Discrete.mk (lV ≫ jV)))).hom =
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηsq
        ⟨op (Spec (CommRingCat.of x.K))⟩)).app (ULift.up (Discrete.mk (lV ≫ jV)))).inv :=
    etaleChartPullback_symm_hom_eq_inv ηsq _ _
  rw [hsym] at hJ
  have hK := etaleChartPullback_proj_hom ηsq (op (Spec (CommRingCat.of x.K)))
    (ULift.up (Discrete.mk (lV ≫ jV)))
  have hE0 : (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
      (eqToHom (etaleChartPullback_ofPresheafHom_obj f (lV ≫ jV))) = 𝟙 _ :=
    (congrArg _ (CategoryTheory.eqToHom_refl _ _)).trans (CategoryTheory.Functor.map_id _ _)
  have h0 := hcompatSq.trans ((etaleChartPullback_comp_congr_right _ hE0).trans
    ((Category.comp_id _).trans hK.symm))
  have hS := (Iso.eq_inv_comp ((g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso ηT)).mpr h0
  refine etaleChartPullback_point_iso_eq (g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor
    ηT _ _ ?_ ?_ _ _ ?_ ηS _ _ _ ?_ hJ hS
  · exact etaleChartPullback_mapIso_eqToIso_rfl _ _
  · exact etaleChartPullback_mapIso_eqToIso_rfl _ _
  · rfl
  · exact etaleChartPullback_map_eqToHom_mapIso _ _ _

/-- The germ square across a chart square: with the transported point `q`, its
identifications with the composite geometric fiber and with the fiber of the
ringed inverse image, and the one-chart germ map at `q`, the stalk of the
structure morphism intertwines the two germ maps along the chart stalk map. -/
@[blueprint "etale_chart_pullback_germ_square"]
theorem etaleChartPullback_germ_square {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    (U : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack U) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (V : Scheme.{u}) (b : StackInGroupoids.Hom (schemeStack V) X')
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (f : V ⟶ U)
    (φs : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (hφs : ∀ (T : Scheme.{u}) (w : T ⟶ V),
      (φs.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk w)) =
        ULift.up (Discrete.mk (w ≫ f)))
    (hφeq : φs = ofPresheafHom (yoneda.map f))
    (ηsq : Iso (C := (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (b ≫ g) (φs ≫ a))
    (s : Spec (CommRingCat.of x.K) ⟶ U) (t : Spec (CommRingCat.of x.K) ⟶ V)
    (htf : t ≫ f = s)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (ηS : (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk s)) ≅
        (g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          ((x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))))
    (hcompatSq :
      ((g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map ηT.hom) ≫ ηS.inv =
        ((ηsq.hom.as.app ⟨op (Spec (CommRingCat.of x.K))⟩).toNatTrans.app
          (ULift.up (Discrete.mk t))) ≫
          (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
            (eqToHom ((hφs (Spec (CommRingCat.of x.K)) t).trans
              (congrArg (fun w => ULift.up (Discrete.mk w)) htf))))
    (ξ : ↥(Spec (CommRingCat.of x.K))) (y : ↥V) (hy : t ξ = y)
    (ιV : ↥(V.presheaf.stalk y) →+*
        ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing X'.toSchPseudofunctor)))
    (hgermV : IsEtaleChartGermAt p x e V b t ηT ξ y ιV)
    (q : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor))
    (eq : q.fiber ≅ geometricPointEtaleFiber
      ({ K := x.K, point := x.point.vcomp g } : GeometricPoint X).point)
    (E : q.sheafFiber (A := CommRingCat.{u + 1}) ≅
      Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism g hX hX').geometric ⋙
        p.sheafFiber (A := CommRingCat.{u + 1}))
    (hq : q.fiber = sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1)))
    (hEqVal : ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (z : p.fiber.obj W')
      (sp : ((sectionPairFunctor g hX hX').obj W).obj.obj (op W')),
      cast (congrArg (fun F => F.obj W) (geometricPointEtaleFiber_eq_functor (x.point.vcomp g)))
          (eq.hom.app W (cast (congrArg (fun F => F.obj W) hq.symm)
            (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))) =
        { fst := Discrete.mk ()
          snd := ULift.up (Discrete.mk (sp.1.hom.app (op (Spec (CommRingCat.of x.K)))
            ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point)) (e.hom.app W' z)).snd.down.as)))
          iso := (g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
              ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point)) (e.hom.app W' z)).iso ≪≫ (W'.v.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
                (eqToIso (ULift.up_down ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point)) (e.hom.app W' z)).snd)).symm)) ≪≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2
                ⟨op (Spec (CommRingCat.of x.K))⟩)).app
              (ULift.up (Discrete.mk ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point)) (e.hom.app W' z)).snd.down.as)))).symm })
    (hθE : ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (z : p.fiber.obj W')
      (sp : ((sectionPairFunctor g hX hX').obj W).obj.obj (op W'))
      (r : (structurePresheaf X.toSchPseudofunctor).obj (op W)),
      (((p.sheafFiber (A := CommRingCat.{u + 1})).map
          (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom)
        ((E.hom.app (structureSheafCommRing X.toSchPseudofunctor)).hom
          (q.toPresheafFiber W
            (cast (congrArg (fun F => F.obj W) hq.symm)
              (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))
            (structureSheafCommRing X.toSchPseudofunctor).obj
            (((CategoryTheory.toSheafify (etaleTopology X.toSchPseudofunctor)
              (structurePresheaf X.toSchPseudofunctor)).app (op W)).hom r))) =
        (p.toPresheafFiber W' z (structureSheafCommRing X'.toSchPseudofunctor).obj).hom
          ((sectionwiseValue g hX hX' W r).hom.app (op W') sp))
    (ιraw : ↥(U.presheaf.stalk (f y)) →+*
        ↥((q.sheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing X.toSchPseudofunctor)))
    (hgermU : IsEtaleChartGermAt q ({ K := x.K, point := x.point.vcomp g } : GeometricPoint X)
      eq U a s ηS ξ (f y) ιraw) :
    (((p.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom).comp
        ((E.hom.app (structureSheafCommRing X.toSchPseudofunctor)).hom.comp ιraw) =
      ιV.comp (f.stalkMap y).hom := by
  subst hφeq
  have hRep : ∀ {Y : StackInGroupoids.{u}} {V W : Scheme.{u}}
      (b : StackInGroupoids.Hom (schemeStack V) Y)
      (_hb : IsRepresentableWith (HoldsViaSome @Etale) b) (j : W ⟶ V) [IsOpenImmersion j],
      IsRepresentableWith (HoldsViaSome @Etale) ((ofPresheafHom (yoneda.map j)).vcomp b) := by
    intro Y V W b hb j _
    exact compositionRepresentableEtale _ b
      (((isEtaleSpaceHom_iff _).1 ((schemeYoneda_morphism_isEtale_iff V W j).1 inferInstance))) hb
  have hgermU2 := Eq.mp (IsEtaleChartGermAt_def q _ eq U a s ηS ξ (f y) ιraw) hgermU
  have hgermV2 := Eq.mp (IsEtaleChartGermAt_def p x e V b t ηT ξ y ιV) hgermV
  refine RingHom.ext fun aU => ?_
  obtain ⟨O, hfO, σ, hσ⟩ : ∃ (O : U.Opens) (hfO : f y ∈ O) (σ : ↥(U.presheaf.obj (op O))),
      (U.presheaf.germ O (f y) hfO).hom σ = aU := U.presheaf.exists_germ_eq aU
  have hyO : y ∈ f ⁻¹ᵁ O := hfO
  have hrange : Set.range ⇑t ⊆ Set.range ⇑(f ⁻¹ᵁ O).ι := by
    intro z hz
    obtain ⟨ξ', rfl⟩ := hz
    have hξ' : ξ' = ξ := Subsingleton.elim ξ' ξ
    subst hξ'
    refine ⟨⟨y, hyO⟩, ?_⟩
    rw [hy]
    rfl
  set lV : Spec (CommRingCat.of x.K) ⟶ (f ⁻¹ᵁ O).toScheme :=
    IsOpenImmersion.lift (f ⁻¹ᵁ O).ι t hrange with hlVdef
  have hlV : lV ≫ (f ⁻¹ᵁ O).ι = t := IsOpenImmersion.lift_fac _ _ _
  have hyV : (f ⁻¹ᵁ O).ι (lV ξ) = y := by
    have h1 : (lV ≫ (f ⁻¹ᵁ O).ι) ξ = t ξ := by rw [hlV]
    exact h1.trans hy
  have hfac : (f ∣_ O) ≫ O.ι = (f ⁻¹ᵁ O).ι ≫ f := morphismRestrict_ι f O
  have hlU : (lV ≫ (f ∣_ O)) ≫ O.ι = s := by
    rw [Category.assoc, hfac, ← Category.assoc, hlV, htf]
  have hyU : O.ι ((lV ≫ (f ∣_ O)) ξ) = f y := by
    have h1 : ((lV ≫ (f ∣_ O)) ≫ O.ι) ξ = (t ≫ f) ξ := by rw [hlU, htf]
    refine h1.trans ?_
    rw [Scheme.Hom.comp_apply, hy]
  have hWU := hRep a ha O.ι
  have hWV := hRep b hb (f ⁻¹ᵁ O).ι
  obtain ⟨sp, hsp1, hspc⟩ := etaleChartPullback_sectionPair g hX hX' a b f ηsq.symm
    O.ι (f ⁻¹ᵁ O).ι (f ∣_ O) hfac hWU hWV
  have hpt := etaleChartPullback_point_transport g hX hX' p x e a b f ηsq O.ι (f ⁻¹ᵁ O).ι
    (f ∣_ O) hfac hWU hWV s t htf ηT ηS hcompatSq lV hlV hlU q eq hq hEqVal sp hsp1
    (hspc _ lV)
  have HU := chartGermOpensGermCondition O hfO σ aU hσ ((lV ≫ (f ∣_ O)) ξ) hyU
  have hιU := hgermU2 O.toScheme O.ι (lV ≫ (f ∣_ O)) hlU hyU hWU
    ((representedGlobalSectionsEvaluation O.toScheme).symm (O.topIso.inv.hom σ)) aU HU
  have HV := etaleChartPullback_preimage_germ_premise f O hfO σ aU hσ (lV ξ) hyV
  have hιV := hgermV2 (f ⁻¹ᵁ O).toScheme (f ⁻¹ᵁ O).ι lV hlV hyV hWV
    (globalFunctionsMap (yoneda.map (f ∣_ O))
      ((representedGlobalSectionsEvaluation O.toScheme).symm (O.topIso.inv.hom σ)))
    ((f.stalkMap y).hom aU) HV
  let CU : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj O.toScheme, (ofPresheafHom (yoneda.map O.ι)).vcomp a, hWU⟩
  have hιU' := hιU.trans (congrArg (fun z => (q.toPresheafFiber CU z
    (structureSheafCommRing X.toSchPseudofunctor).obj).hom
      (((CategoryTheory.toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app (op CU)).hom
        ((representedGlobalSectionsEvaluation O.toScheme).symm (O.topIso.inv.hom σ)))) hpt.symm)
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hιU']
  refine (hθE _ _ _ _ _).trans ?_
  rw [hιV]
  congr 1
  refine (sectionwiseValue_hom_app_apply _ _ _ _ _ _ _).trans ?_
  rw [hsp1, AlgSpace.ofScheme_map_hom]
  rfl
end HodgeAtoms.Stack
