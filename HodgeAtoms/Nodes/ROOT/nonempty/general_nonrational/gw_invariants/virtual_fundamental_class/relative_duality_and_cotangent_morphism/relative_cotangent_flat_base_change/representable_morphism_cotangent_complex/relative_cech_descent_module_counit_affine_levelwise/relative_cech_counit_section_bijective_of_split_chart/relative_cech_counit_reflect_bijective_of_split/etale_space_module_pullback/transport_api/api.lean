module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackIdIso

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- Unfolding formula for `spaceModulePullbackCompIso` after transporting its source and target
along `spaceModulePullback_eq`. -/
theorem spaceModulePullbackCompIso_eq {A B C : AlgSpace.{u}} (q : A ⟶ B) (r : B ⟶ C) :
    eqToIso (spaceModulePullback_eq (q ≫ r)).symm ≪≫
      spaceModulePullbackCompIso q r ≪≫
      eqToIso (congrArg₂ Functor.comp (spaceModulePullback_eq r) (spaceModulePullback_eq q)) =
    Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposTwoCellIso (algebraicSpace_isDeligneMumford C)
          (algebraicSpace_isDeligneMumford A)
          (CategoryTheory.Pseudofunctor.ofPresheafMapComp q.hom r.hom)) ≪≫
      Sheaf.modulePullbackTwoIso.{u + 1}
        (@etaleRingedToposCompositionIso (ofAlgSpace C) (ofAlgSpace B) (ofAlgSpace A)
          (CategoryTheory.Pseudofunctor.ofPresheafMap r.hom)
          (CategoryTheory.Pseudofunctor.ofPresheafMap q.hom)
          (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford B)
          (algebraicSpace_isDeligneMumford A)) ≪≫
      Sheaf.modulePullbackCompIso.{u + 1} _ _ := by
  have hEnds : ∀ {𝒞 : Type _} [Category 𝒞] {X Y : 𝒞} (pL : X = X) (pR : Y = Y) (e : X ≅ Y),
      eqToIso pL ≪≫ e ≪≫ eqToIso pR = e := fun pL pR e => by
    rw [eqToIso_refl, eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
  have hTrans4 : ∀ {𝒞 : Type _} [Category 𝒞] {X₁ X₂ X₃ X₄ : 𝒞}
      (a : X₁ ≅ X₁) (b : X₁ ≅ X₂) (c : X₂ ≅ X₃) (d d' : X₃ ≅ X₄),
      a = Iso.refl X₁ → d = d' → a.trans (b.trans (c.trans d)) = b ≪≫ c ≪≫ d' := by
    intro 𝒞 _ X₁ X₂ X₃ X₄ a b c d d' ha hd
    subst ha; subst hd; exact Iso.refl_trans _
  have hMprIso : ∀ {𝒞 : Type _} [Category 𝒞] {X : 𝒞}
      (p1 : (X ≅ X) = (X ≅ X)) (p2 : X = X),
      Eq.mpr p1 (eqToIso p2) = Iso.refl X := by
    intro 𝒞 _ X p1 p2; cases p1; exact eqToIso_refl p2
  have hMpr2 : ∀ {α : Sort _} (p1 p2 : α = α) (x : α),
      Eq.mpr p1 (Eq.mpr p2 x) = x := by
    intro α p1 p2 x; cases p1; cases p2; rfl
  refine (hEnds _ _ (spaceModulePullbackCompIso q r)).trans ?_
  unfold spaceModulePullbackCompIso
  dsimp only
  exact hTrans4 _ _ _ _ _ (hMprIso _ _) (hMpr2 _ _ _)

/-- Unfolding formula for `spaceModulePullbackIdIso` after transporting its source
along `spaceModulePullback_eq`. -/
theorem spaceModulePullbackIdIso_eq (A : AlgSpace.{u}) :
    eqToIso (spaceModulePullback_eq (𝟙 A)).symm ≪≫ spaceModulePullbackIdIso A =
    Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposTwoCellIso (algebraicSpace_isDeligneMumford A)
          (algebraicSpace_isDeligneMumford A)
          (Pseudofunctor.ofPresheafMapId A.obj)) ≪≫
      Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposIdentityIso (ofAlgSpace A)
          (algebraicSpace_isDeligneMumford A)) ≪≫
      Sheaf.modulePullbackIdIso.{u + 1} _ := by
  change Iso.refl _ ≪≫
    (Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposTwoCellIso (algebraicSpace_isDeligneMumford A)
          (algebraicSpace_isDeligneMumford A)
          (Pseudofunctor.ofPresheafMapId A.obj)) ≪≫
      Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposIdentityIso (ofAlgSpace A)
          (algebraicSpace_isDeligneMumford A)) ≪≫
      Sheaf.modulePullbackIdIso.{u + 1} _) = _
  exact Iso.refl_trans _

end HodgeAtoms.Stack
