module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.smooth_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.smooth_cotangent

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

public noncomputable section
namespace HodgeAtoms.Stack

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

attribute [local irreducible] instCategoryDerivedCategory
attribute [local instance_reducible] schemeStack AlgSpace.ofScheme
attribute [local instance] _root_.Child1
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- The differential of a universal map to a smooth family commutes with every base change of the target, up to
an isomorphism of its source. The base change need not be flat, because the family is smooth. -/
@[blueprint "HodgeAtoms.Stack.smoothTargetRelativeDifferential_smoothBaseChange"]
theorem smoothTargetRelativeDifferential_smoothBaseChange
    {Y B Z D : Scheme.{0}} (p : Y ⟶ B) (q : Z ⟶ D) [Smooth p] [Smooth q]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    (hZ : IsDeligneMumford (schemeStack Z)) (hD : IsDeligneMumford (schemeStack D))
    (aS₁ : SmoothAtlas (St (schemeStack B))) (aS₂ : SmoothAtlas (St (schemeStack D)))
    (u : St (schemeStack Z) ⟶ St (schemeStack Y))
    (v : St (schemeStack D) ⟶ St (schemeStack B))
    (sq : TwoCartesianSquareAt (schemeStackMap p) v u (schemeStackMap q))
    {U₁ U₂ C₁ C₂ : StackInGroupoids.{0}} (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (ρ₁ : St U₁ ⟶ St C₁) (hρ₁ : IsRepresentableWith (fun _ _ _ => True) ρ₁)
    (ρ₂ : St U₂ ⟶ St C₂) (hρ₂ : IsRepresentableWith (fun _ _ _ => True) ρ₂)
    (a₁ : SmoothAtlas C₁.toSchPseudofunctor) (a₂ : SmoothAtlas C₂.toSchPseudofunctor)
    (h₁ : St C₁ ⟶ St (schemeStack B)) (h₂ : St C₂ ⟶ St (schemeStack D))
    (F₁ : St U₁ ⟶ St (schemeStack Y)) (F₂ : St U₂ ⟶ St (schemeStack Z))
    (eF₁ : F₁ ≫ schemeStackMap p ≅ ρ₁ ≫ h₁) (eF₂ : F₂ ≫ schemeStackMap q ≅ ρ₂ ≫ h₂)
    (θ : St U₂ ⟶ St U₁) (iC : St C₂ ⟶ St C₁) (eρ : θ ≫ ρ₁ ≅ ρ₂ ≫ iC)
    (hh : iC ≫ h₁ ≅ h₂ ≫ v) (eTarget : θ ≫ F₁ ≅ F₂ ≫ u) :
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap p) hB hY).structureMap).1
    let Ω' := (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap q) hD hZ).structureMap).1
    let J := dmStackDerivedPullback θ hU₁ hU₂
    let A₁ := (DerivedCategory.singleFunctor (DifferentialStackModules U₁) 0).obj
      (dmModulePullbackObj hY hU₁ F₁ Ω)
    let A₂ := (DerivedCategory.singleFunctor (DifferentialStackModules U₂) 0).obj
      (dmModulePullbackObj hZ hU₂ F₂ Ω')
    let d₁ := (smoothTargetRelativeDifferential p hY hB aS₁ hU₁ hC₁ ρ₁ hρ₁ a₁ h₁ F₁ eF₁).val
    let d₂ := (smoothTargetRelativeDifferential q hZ hD aS₂ hU₂ hC₂ ρ₂ hρ₂ a₂ h₂ F₂ eF₂).val
    let cmp := (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ iC eρ
            (RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₁) hU₁ hC₁ a₁)
            (RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₂) hU₂ hC₂ a₂)).val
    ∃ α : J.obj A₁ ≅ A₂, α.hom ≫ d₂ = J.map d₁ ≫ cmp := by
  intro Ω Ω' J A₁ A₂ d₁ d₂ cmp
  obtain ⟨a, ha⟩ := smoothTargetRelativeDifferential_factor p hY hB aS₁ hU₁ hC₁
    ρ₁ hρ₁ a₁ h₁ F₁ eF₁
  obtain ⟨b, hb⟩ := smoothTargetRelativeDifferential_factor q hZ hD aS₂ hU₂ hC₂
    ρ₂ hρ₂ a₂ h₂ F₂ eF₂
  let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap p) hY hB.isAlgebraicStack aS₁
  let Q := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap q) hZ hD.isAlgebraicStack aS₂
  let R := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₁) hU₁ hC₁ a₁
  let T := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₂) hU₂ hC₂ a₂
  let K := P.cotangentObject hY hB.isAlgebraicStack
  let m := (RelativeDmCotangentDescent hY hZ hB.isAlgebraicStack hD.isAlgebraicStack
    (schemeStackMap p) (schemeStackMap q) u v (cartesianSquareCell sq) P Q).val
  have hm : IsIso m := isIso_cotangentDescent_of_smooth p q hY hB hZ hD u v sq P Q
  let l := (dmDerivedPullbackCompIso F₁ θ hY hU₁ hU₂).app K
  let r := (dmEtaleDerivedTwoMorphism hY hU₂ eTarget).app K ≪≫
    (dmDerivedPullbackCompIso u F₂ hY hZ hU₂).app K
  let L := dmStackDerivedPullback F₂ hZ hU₂
  have paste := relativeDmCotangentDescent_comp_eq_comp
    hY hU₁ hZ hU₂ hB.isAlgebraicStack hC₁ hD.isAlgebraicStack hC₂
    (f := schemeStackMap p) (f₁ := ρ₁) (f₂ := schemeStackMap q) (f₃ := ρ₂)
    (g₁ := F₁) (h₁ := h₁) (k₁ := θ) (l₁ := iC)
    (g₂ := u) (h₂ := v) (k₂ := F₂) (l₂ := h₂)
    (e₁ := eF₁) (e₁' := eρ) (e₂ := cartesianSquareCell sq) (e₂' := eF₂)
    eTarget hh (iso_to_schemeStack_eq _ _) P R Q T
  refine ⟨J.mapIso a ≪≫ l.symm ≪≫ r ≪≫ L.mapIso (asIso m) ≪≫ b.symm, ?_⟩
  change a.hom ≫ _ = d₁ at ha
  change b.hom ≫ _ = d₂ at hb
  rw [← hb, ← ha, Functor.map_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  apply congrArg (fun z => J.map a.hom ≫ z)
  apply (cancel_epi l.hom).mp
  rw [Iso.hom_inv_id_assoc]
  simp only [r, Iso.trans_hom, Category.assoc]
  exact paste.symm

end HodgeAtoms.Stack
