module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.descent_postcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.smooth_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.cotangent_target_iso
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)

set_option backward.isDefEq.respectTransparency false in
/-- The cotangent comparison of the two smooth targets can use the
presheaf maps appearing in the smooth-target differential. -/
theorem smoothTargetIso_comparison
    {Y Y' B : Scheme.{u}} (p : Y ⟶ B) (p' : Y' ⟶ B)
    (i : Y ≅ Y') (hi : i.hom ≫ p' = p)
    (hY : IsDeligneMumford (schemeStack Y)) (hY' : IsDeligneMumford (schemeStack Y'))
    (hB : IsAlgebraicStack (schemeStack B))
    [HasDerivedCategory.{u+1} (DifferentialStackModules (schemeStack Y))]
    [HasDerivedCategory.{u+1} (DifferentialStackModules (schemeStack Y'))] :
    let E : St (schemeStack Y) ⟶ St (schemeStack Y') := schemeStackMap i.hom
    ∃ w : E ≫ StMap p' ≅ StMap p ≫ 𝟙 (St (schemeStack B)),
      ∀ (A' : RelativeDmCotangentPresentation (X := schemeStack Y') (S := schemeStack B) (StMap p'))
        (A : RelativeDmCotangentPresentation (X := schemeStack Y) (S := schemeStack B) (StMap p)),
        IsIso (RelativeDmCotangentDescent hY' hY hB hB (StMap p') (StMap p)
          E (𝟙 _) w A' A).val := by
  intro E
  have aux : ∀ (f : St (schemeStack Y) ⟶ St (schemeStack B))
      (f' : St (schemeStack Y') ⟶ St (schemeStack B)),
      f = schemeStackMap p → f' = schemeStackMap p' →
      ∃ w : E ≫ f' ≅ f ≫ 𝟙 (St (schemeStack B)),
        ∀ (A' : RelativeDmCotangentPresentation f') (A : RelativeDmCotangentPresentation f),
          IsIso (RelativeDmCotangentDescent hY' hY hB hB f' f E (𝟙 _) w A' A).val := by
    intro f f' hf hf'
    subst f f'
    have w : (schemeStackMap i.hom).vcomp (schemeStackMap p') =
        (schemeStackMap p).vcomp (Pseudofunctor.StrongTrans.id (St (schemeStack B))) := by
      rw [← schemeStackMap_id_eq, ← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq,
        Category.comp_id, hi]
    refine ⟨eqToIso w, fun A' A => ?_⟩
    exact relativeDmCotangentDescent_targetIso p p' i hi hY hY' hB A' A w
  exact aux _ _ (schemeStackMap_def p).symm (schemeStackMap_def p').symm

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition with an isomorphism of smooth targets over a common
base identifies the two smooth relative differentials. -/
theorem smoothTargetRelativeDifferential_targetIso_of_cell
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
    (e' : (F ≫ schemeStackMap i.hom) ≫ StMap p' ≅ f ≫ h)
    [locY : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing (schemeStack Y))))]
    [locY' : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing (schemeStack Y'))))]
    [locX : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing X)))] :
    let F' : St X ⟶ St (schemeStack Y') := F ≫ schemeStackMap i.hom
    let P : St (schemeStack Y) ⟶ St (schemeStack B) := StMap p
    let P' : St (schemeStack Y') ⟶ St (schemeStack B) := StMap p'
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism P hB hY).structureMap).1
    let Ω' := (sheafDifferentialPair (inducedEtaleRingedToposMorphism P' hB hY').structureMap).1
    let d := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB b X S hX hS f hf a h F e locY locX).val
    let d' := (@smoothTargetRelativeDifferential Y' B p' hSmooth' hY' hB b X S hX hS f hf a h F' e' locY' locX).val
    ∃ m : (DerivedCategory.singleFunctor (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing X))) 0).obj
        ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism F hY hX)).obj Ω) ≅
        (DerivedCategory.singleFunctor (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing X))) 0).obj
        ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism F' hY' hX)).obj Ω'),
      m.hom ≫ d' = d := by
  intro F' P P' Ω Ω' d d'
  obtain ⟨w, hw⟩ := smoothTargetIso_comparison p p' i hi hY hY' hB.isAlgebraicStack
  let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := P) hY hB.isAlgebraicStack b
  let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := P') hY' hB.isAlgebraicStack b
  let D := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a
  obtain ⟨t, ht⟩ := relativeDmCotangentDescent_postcomp hY hY' hB.isAlgebraicStack
    hX hS (StMap p) (StMap p') (schemeStackMap i.hom) w f F h h rfl e e' A A' D (hw A' A)
  obtain ⟨l, hl⟩ := smoothTargetRelativeDifferential_factor p hY hB b hX hS f hf a h F e
  obtain ⟨r, hr⟩ := smoothTargetRelativeDifferential_factor p' hY' hB b hX hS f hf a h F' e'
  refine ⟨l ≪≫ t.symm ≪≫ r.symm, ?_⟩
  have changeSrc : t.hom ≫ _ = _ := ht
  have hr' : r.hom ≫ _ = d' := hr
  rw [← hr', ← changeSrc, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  exact hl

end HodgeAtoms.Stack
