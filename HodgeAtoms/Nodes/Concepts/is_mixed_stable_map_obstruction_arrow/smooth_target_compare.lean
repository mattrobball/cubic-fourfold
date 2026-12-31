module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_square
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_congr
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_aut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.smooth_target_differential_change
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_atlas
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack



local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)


set_option backward.isDefEq.respectTransparency false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
universe u

set_option cleanup.letToHave false in
theorem smoothTargetRelativeDifferential_compare
    {Y B : Scheme.{u}} (p : Y ⟶ B) [hSmooth : Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB₀ : IsDeligneMumford (schemeStack B))
    {CC U₁ U₂ : StackInGroupoids.{u}}
    (hC : IsAlgebraicStack CC) (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂)
    (ρ₁ : St U₁ ⟶ St CC) (ρ₂ : St U₂ ⟶ St CC)
    (hρ₁ : IsRepresentableWith (fun _ _ _ => True) ρ₁)
    (hρ₂ : IsRepresentableWith (fun _ _ _ => True) ρ₂)
    (θ : St U₁ ⟶ St U₂)
    (eρ : Cell(U₁, CC; θ ≫ ρ₂, ρ₁))
    (aS₁ aS₂ : SmoothAtlas (schemeStack B).toSchPseudofunctor)
    (a₁' a₂' : SmoothAtlas CC.toSchPseudofunctor)
    (h₁ h₂ : St CC ⟶ St (schemeStack B))
    (h12 : Cell(CC, schemeStack B; h₁, h₂))
    (F₁ : St U₁ ⟶ St (schemeStack Y))
    (F₂ : St U₂ ⟶ St (schemeStack Y))
    (eF₁ : F₁ ≫ StMap p ≅ ρ₁ ≫ h₁)
    (eF₂ : F₂ ≫ StMap p ≅ ρ₂ ≫ h₂)
    (αY : Y ≅ Y) (hα : αY.hom ≫ p = p)
    (eTarget : Cell(U₁, schemeStack Y; θ ≫ F₂, F₁ ≫ schemeStackMap αY.hom))
    [locY : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (Ring[schemeStack Y])))]
    [locU₁ : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (Ring[U₁])))]
    [locU₂ : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (Ring[U₂])))] :
    let pStack : St (schemeStack Y) ⟶ St (schemeStack B) := StMap p
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism pStack hB₀ hY).structureMap).1
    let A₁ := (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (Ring[U₁]))) 0).obj ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism F₁ hY hU₁)).obj Ω)
    let A₂ := (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (Ring[U₂]))) 0).obj ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism F₂ hY hU₂)).obj Ω)
    let J := @dmStackDerivedPullback U₂ U₁ θ hU₂ hU₁ locU₂ locU₁
    let pV : St U₁ ⟶ St CC := θ ≫ ρ₂
    let I₁' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₁) hU₁ hC a₁'
    let I₂' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₂) hU₂ hC a₂'
    let PV := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pV) hU₁ hC a₁'
    let e_ρ : (𝟙 (St U₁)) ≫ ρ₁ ≅ pV ≫ (𝟙 (St CC)) :=
      Bicategory.leftUnitor (B := SchPseudofunctor.{u}) ρ₁ ≪≫ eρ.symm ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) pV).symm
    let l_raw := (@RelativeDmCotangentDescent U₁ CC U₁ CC hU₁ hU₁ hC hC ρ₁ pV (𝟙 (St U₁))
      (𝟙 (St CC)) e_ρ I₁' PV locU₁ locU₁).val
    let jV := (@RelativeDmCotangentDescent U₂ CC U₁ CC hU₂ hU₁ hC hC ρ₂ pV θ (𝟙 (St CC))
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) pV).symm I₂' PV locU₂ locU₁).val
    let d₁ := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB₀ aS₁ U₁ CC
      hU₁ hC ρ₁ hρ₁ a₁' h₁ F₁ eF₁ locY locU₁).val
    let d₂ := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB₀ aS₂ U₂ CC
      hU₂ hC ρ₂ hρ₂ a₂' h₂ F₂ eF₂ locY locU₂).val
    ∃ α_diff : A₁ ≅ J.obj A₂,
      α_diff.hom ≫ (J.map d₂ ≫ jV) =
        d₁ ≫ (@dmDerivedPullbackIdentityIso U₁ hU₁ locU₁).inv.app (I₁'.cotangentObject hU₁ hC) ≫
          l_raw := by
  intro pStack Ω A₁ A₂ J pV I₁' I₂' PV e_ρ l_raw jV d₁ d₂
  let uU := @dmDerivedPullbackIdentityIso U₁ hU₁ locU₁
  have hpV_rep : IsRepresentableWith (fun _ _ _ => True) pV :=
    isRepresentableWith_of_iso eρ.symm hρ₁
  let e_θF2 : (θ ≫ F₂) ≫ StMap p ≅ pV ≫ h₂ :=
    Bicategory.associator θ F₂ (StMap p) ≪≫
      Bicategory.whiskerLeftIso θ eF₂ ≪≫
      (Bicategory.associator θ ρ₂ h₂).symm
  let e_F1pV : F₁ ≫ StMap p ≅ pV ≫ h₁ :=
    eF₁ ≪≫ Bicategory.whiskerRightIso eρ.symm h₁
  let e_idF1 : ((𝟙 (St U₁)) ≫ F₁) ≫ StMap p ≅ pV ≫ h₁ :=
    Bicategory.whiskerRightIso (Bicategory.leftUnitor F₁) (StMap p) ≪≫ e_F1pV
  let e_θF2_h1 : (θ ≫ F₂) ≫ StMap p ≅ pV ≫ h₁ :=
    e_θF2 ≪≫ Bicategory.whiskerLeftIso pV h12.symm
  have hi₂ := @smoothTargetRelativeDifferential_pullback_along_square Y B p hSmooth
    hY hB₀ aS₂ U₂ CC hU₂ hC ρ₂ hρ₂ a₂' h₂ F₂ eF₂ U₁ CC hU₁ hC pV hpV_rep a₁'
    (𝟙 (St CC)) θ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) pV).symm h₂
    (Bicategory.leftUnitor h₂) e_θF2 locY locU₂ locU₁
  have hi₁ := @smoothTargetRelativeDifferential_pullback_along_square Y B p hSmooth
    hY hB₀ aS₁ U₁ CC hU₁ hC ρ₁ hρ₁ a₁' h₁ F₁ eF₁ U₁ CC hU₁ hC pV hpV_rep a₁'
    (𝟙 (St CC)) (𝟙 (St U₁)) e_ρ h₁ (Bicategory.leftUnitor h₁) e_idF1 locY locU₁ locU₁
  have haut := @smoothTargetRelativeDifferential_comp_aut Y B p hSmooth
    hY hB₀ aS₁ αY hα U₁ CC hU₁ hC pV hpV_rep a₁' h₁ F₁ (θ ≫ F₂)
    eTarget e_F1pV e_θF2_h1 locY locU₁
  have hcongr_h : (@smoothTargetRelativeDifferential Y B p hSmooth hY hB₀ aS₂ U₁ CC
      hU₁ hC pV hpV_rep a₁' h₁ (θ ≫ F₂) e_θF2_h1 locY locU₁).val =
    (@smoothTargetRelativeDifferential Y B p hSmooth hY hB₀ aS₂ U₁ CC
      hU₁ hC pV hpV_rep a₁' h₂ (θ ≫ F₂) e_θF2 locY locU₁).val :=
    @smoothTargetRelativeDifferential_congr_h Y B p hSmooth hY hB₀ aS₂ U₁ CC
      hU₁ hC pV hpV_rep a₁' h₁ h₂ h12 (θ ≫ F₂) e_θF2_h1 e_θF2 locY locU₁
  have hleft := smoothTargetRelativeDifferential_source_iso p hY hB₀ aS₁ aS₁ hU₁ hC
    pV hpV_rep a₁' h₁ ((𝟙 (St U₁)) ≫ F₁) F₁ e_idF1 e_F1pV (Bicategory.leftUnitor F₁)
  have hright := smoothTargetRelativeDifferential_source_iso p hY hB₀ aS₁ aS₂ hU₁ hC
    pV hpV_rep a₁' h₁ (θ ≫ F₂) (θ ≫ F₂) e_θF2_h1 e_θF2_h1 (Iso.refl _)
  exact smoothTargetComparison_assemble uU d₁ l_raw (J.map d₂ ≫ jV)
    hi₁ hleft haut hright hcongr_h hi₂

end HodgeAtoms.Stack
