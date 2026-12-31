module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.scheme_aut_fiberwise
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_etale
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_comp
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition_child2
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)


set_option backward.isDefEq.respectTransparency false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
/-- Post-composing the target map `F : X ⟶ schemeStack Y` with a `B`-automorphism `α : Y ≅ Y`
induces an isomorphism between the degree-zero pulled-back differential sheaves intertwining
the smooth-target relative differentials, for any `F' ≅ F ≫ schemeStackMap α.hom`. -/
theorem smoothTargetRelativeDifferential_comp_aut
    {Y B : Scheme.{u}} (p : Y ⟶ B) [hSmooth : Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    (aS : SmoothAtlas (schemeStack B).toSchPseudofunctor)
    (α : Y ≅ Y) (hα : α.hom ≫ p = p)
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (f : St X ⟶ St S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a' : SmoothAtlas S.toSchPseudofunctor)
    (h : St S ⟶ St (schemeStack B))
    (F F' : St X ⟶ St (schemeStack Y))
    (eF : Cell(X, schemeStack Y; F', F ≫ schemeStackMap α.hom))
    (e : F ≫ StMap p ≅ f ≫ h)
    (e' : F' ≫ StMap p ≅ f ≫ h)
    [locY : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (Ring[schemeStack Y])))]
    [locX : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (Ring[X])))] :
    let pStack : St (schemeStack Y) ⟶ St (schemeStack B) := StMap p
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism pStack hB hY).structureMap).1
    let d := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB aS X S
      hX hS f hf a' h F e locY locX).val
    let d' := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB aS X S
      hX hS f hf a' h F' e' locY locX).val
    ∃ ι : (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (Ring[X]))) 0).obj
          ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism F hY hX)).obj Ω) ≅
        (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (Ring[X]))) 0).obj
          ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism F' hY hX)).obj Ω),
      ι.hom ≫ d' = d := by
  intro pStack Ω d d'
  let idY : St (schemeStack Y) ⟶ St (schemeStack Y) := 𝟙 (St (schemeStack Y))
  let idB : St (schemeStack B) ⟶ St (schemeStack B) := 𝟙 (St (schemeStack B))
  let αStack : St (schemeStack Y) ⟶ St (schemeStack Y) := schemeStackMap α.hom
  have hp : IsRepresentableWith (fun _ _ _ => True) pStack :=
    scheme_to_DMStack_representable hB Y pStack
  have hα_et : IsRepresentableWith (HoldsViaSome @Etale) αStack :=
    isRepresentableEtale_of_isFiberwiseEquiv αStack (isFiberwiseEquiv_schemeStackMap_of_iso α)
  have hα_comp : αStack.vcomp pStack = pStack :=
    (congrArg (αStack.vcomp ·) (schemeStackMap_def p).symm).trans
      ((schemeStackMap_comp_eq α.hom p).symm.trans
        ((congrArg schemeStackMap hα).trans (schemeStackMap_def p)))
  have hid_comp : idY.vcomp pStack = pStack :=
    hom_schemeStack_eq_of_iso (X := schemeStack Y) (S := B) (Bicategory.leftUnitor pStack)
  have hid_et : IsRepresentableWith (HoldsViaSome @Etale) idY :=
    isRepresentableEtale_of_isFiberwiseEquiv idY
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff idY).mpr fun _ =>
        show (𝟭 _).IsEquivalence from inferInstance)
  let e_id : idY ≫ pStack ≅ pStack ≫ idB :=
    Bicategory.leftUnitor pStack ≪≫ (Bicategory.rightUnitor pStack).symm
  let e_α : αStack ≫ pStack ≅ pStack ≫ idB :=
    eqToIso hα_comp ≪≫ (Bicategory.rightUnitor pStack).symm
  have hd_id_iso := isIso_smoothTargetRelativeDifferential_of_etale p hY hB aS idY
    hid_et hid_comp e_id
  have hd_α_iso := isIso_smoothTargetRelativeDifferential_of_etale p hY hB aS αStack
    hα_et hα_comp e_α
  let d_id := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB aS
    (schemeStack Y) (schemeStack B) hY hB.isAlgebraicStack pStack hp aS idB idY e_id locY locY).val
  let d_α := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB aS
    (schemeStack Y) (schemeStack B) hY hB.isAlgebraicStack pStack hp aS idB αStack e_α locY locY).val
  let mY : _ ≅ _ := (asIso d_id) ≪≫ (asIso d_α).symm
  have hmY : mY.hom ≫ d_α = d_id := by
    simp only [mY, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨ι₁, hι₁⟩ := @smoothTargetDiff_comp_pullback_aux Y B p hSmooth hY hB aS
    X S hX hS f hf a' h idY e_id F F (Bicategory.rightUnitor F).symm e e locY locX
  obtain ⟨ι₂, hι₂⟩ := @smoothTargetDiff_comp_pullback_aux Y B p hSmooth hY hB aS
    X S hX hS f hf a' h αStack e_α F F' eF e e' locY locX
  let JF := @dmStackDerivedPullback (schemeStack Y) X F hY hX locY locX
  let cF := (@RelativeDmCotangentDescent (schemeStack Y) (schemeStack B) X S
    hY hX hB.isAlgebraicStack hS pStack f F h e
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := pStack) hY hB.isAlgebraicStack aS)
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a') locY locX).val
  refine ⟨ι₁ ≪≫ JF.mapIso mY ≪≫ ι₂.symm, ?_⟩
  calc
    (ι₁ ≪≫ JF.mapIso mY ≪≫ ι₂.symm).hom ≫ d'
      = ι₁.hom ≫ JF.map mY.hom ≫ (ι₂.inv ≫ (ι₂.hom ≫ (JF.map d_α ≫ cF))) := by
          have hh : ι₂.hom ≫ JF.map d_α ≫ cF = d' := hι₂
          rw [← hh]
          simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    _ = ι₁.hom ≫ ((JF.map mY.hom ≫ JF.map d_α) ≫ cF) := by
          rw [Iso.inv_hom_id_assoc]; simp only [Category.assoc]
    _ = ι₁.hom ≫ (JF.map d_id ≫ cF) := by
          rw [← Functor.map_comp, hmY]
    _ = d := hι₁

end HodgeAtoms.Stack
