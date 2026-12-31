module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules

import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.smooth_target_iso

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)

/-- A source change before a functor and an inverse source change after it
combine to an isomorphism of the composite arrows. -/
theorem exists_iso_map_comp_of_iso {C D : Type*} [Category* C] [Category* D]
    (J : C ⥤ D) {A A₁ B : C} {A' B' : D}
    (d : A ⟶ B) (d₁ : A₁ ⟶ B) (d' : A' ⟶ B') (c : J.obj B ⟶ B')
    (m : A ≅ A₁) (hm : m.hom ≫ d₁ = d)
    (r : A' ≅ J.obj A₁) (hr : r.hom ≫ (J.map d₁ ≫ c) = d') :
    ∃ l : J.obj A ≅ A', l.hom ≫ d' = J.map d ≫ c := by
  refine ⟨J.mapIso m ≪≫ r.symm, ?_⟩
  change (J.map m.hom ≫ r.inv) ≫ d' = J.map d ≫ c
  rw [Category.assoc, ← hr, Iso.inv_hom_id_assoc, ← Category.assoc, ← J.map_comp, hm]

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the differential for a simultaneous change of smooth
target by isomorphism and pullback along a square of stacks. -/
theorem smoothTargetRelativeDifferential_targetIso_square
    {Y Y' B : Scheme.{u}} (p : Y ⟶ B) (p' : Y' ⟶ B)
    [hSmooth : Smooth p] [hSmooth' : Smooth p']
    (i : Y ≅ Y') (hi : i.hom ≫ p' = p)
    (hY : IsDeligneMumford (schemeStack Y)) (hY' : IsDeligneMumford (schemeStack Y'))
    (hB : IsDeligneMumford (schemeStack B))
    (b : SmoothAtlas (schemeStack B).toSchPseudofunctor)
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (f : St X ⟶ St S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (h : St S ⟶ St (schemeStack B)) (F : St X ⟶ St (schemeStack Y))
    (e : F ≫ StMap p ≅ f ≫ h)
    {X' S' : StackInGroupoids.{u}} (hX' : IsDeligneMumford X') (hS' : IsAlgebraicStack S')
    (f' : St X' ⟶ St S') (hf' : IsRepresentableWith (fun _ _ _ => True) f')
    (a' : SmoothAtlas S'.toSchPseudofunctor)
    (k : St S' ⟶ St S) (g : St X' ⟶ St X)
    (q : g ≫ f ≅ f' ≫ k)
    (h' : St S' ⟶ St (schemeStack B)) (βh : k ≫ h ≅ h')
    (e' : (g ≫ F ≫ schemeStackMap i.hom) ≫ StMap p' ≅ f' ≫ h')
    [locY : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing (schemeStack Y))))]
    [locY' : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing (schemeStack Y'))))]
    [locX : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing X)))]
    [locX' : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing X')))] :
    let F' : St X' ⟶ St (schemeStack Y') := g ≫ F ≫ schemeStackMap i.hom
    let P : St (schemeStack Y) ⟶ St (schemeStack B) := StMap p
    let P' : St (schemeStack Y') ⟶ St (schemeStack B) := StMap p'
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism P hB hY).structureMap).1
    let Ω' := (sheafDifferentialPair (inducedEtaleRingedToposMorphism P' hB hY').structureMap).1
    let d := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB b X S hX hS f hf a h F e locY locX).val
    let d' := (@smoothTargetRelativeDifferential Y' B p' hSmooth' hY' hB b X' S'
      hX' hS' f' hf' a' h' F' e' locY' locX').val
    let J := @dmStackDerivedPullback X X' g hX hX' locX locX'
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f') hX' hS' a'
    let c := (@RelativeDmCotangentDescent X S X' S' hX hX' hS hS' f f' g k q A A' locX locX').val
    ∃ m : J.obj ((DerivedCategory.singleFunctor (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing X))) 0).obj
        ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism F hY hX)).obj Ω)) ≅
        (DerivedCategory.singleFunctor (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing X'))) 0).obj
        ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism F' hY' hX')).obj Ω'),
      m.hom ≫ d' = J.map d ≫ c := by
  intro F' P P' Ω Ω' d d' J A A' c
  obtain ⟨w, _⟩ := smoothTargetIso_comparison p p' i hi hY hY' hB.isAlgebraicStack
  let H : St X ⟶ St (schemeStack Y') := F ≫ schemeStackMap i.hom
  let eH : H ≫ P' ≅ f ≫ h := associator F _ P' ≪≫
    whiskerLeftIso F (w ≪≫ rightUnitor P) ≪≫ e
  obtain ⟨m, hm⟩ := smoothTargetRelativeDifferential_targetIso_of_cell p p' i hi hY hY' hB b
    hX hS f hf a h F e eH
  obtain ⟨r, hr⟩ := smoothTargetRelativeDifferential_pullback_along_square p' hY' hB b
    hX hS f hf a h H eH hX' hS' f' hf' a' k g q h' βh e'
  let dH := (@smoothTargetRelativeDifferential Y' B p' hSmooth' hY' hB b X S
    hX hS f hf a h H eH locY' locX).val
  exact exists_iso_map_comp_of_iso J d dH d' c m hm r hr

end HodgeAtoms.Stack
