module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.base_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_unit_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api.relative_dm_cotangent_identity_descent_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_iso_naturality_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.api.val
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_eqToIso_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor


theorem compositeEqAbstract {𝒳 𝒮 : Type*} [Category 𝒳] [Category 𝒮]
    [MonoidalCategory 𝒳] [MonoidalCategory 𝒮] [BraidedCategory 𝒳] [BraidedCategory 𝒮]
    (R : 𝒳 ⥤ 𝒮) (Lp : 𝒮 ⥤ 𝒳) (A H Kp Kp₂ : 𝒳) (K₁ K₂ : 𝒮)
    (d₁ : A ⟶ Kp) (d₂ : A ⟶ Kp₂) (c₁ : Lp.obj K₁ ⟶ Kp) (c₂ : Lp.obj K₂ ⟶ Kp₂)
    [IsIso c₁] [IsIso c₂] (g : K₁ ⟶ K₂)
    (γ₁ : R.obj H ⊗ K₁ ⟶ R.obj (H ⊗ Lp.obj K₁))
    (γ₂ : R.obj H ⊗ K₂ ⟶ R.obj (H ⊗ Lp.obj K₂)) [IsIso γ₁] [IsIso γ₂]
    (γnat : γ₁ ≫ R.map (tensorHom (𝟙 H) (Lp.map g)) =
      tensorHom (𝟙 (R.obj H)) g ≫ γ₂)
    (trace : R.obj H ⟶ 𝟙_ 𝒮)
    (hd_eq : (d₁ ≫ inv c₁) ≫ Lp.map g = d₂ ≫ inv c₂) :
    (R.map ((β_ A H).hom ≫ (H ◁ (d₁ ≫ inv c₁))) ≫ inv γ₁ ≫
        ((trace ▷ K₁) ≫ (λ_ K₁).hom)) ≫ g =
      R.map ((β_ A H).hom ≫ (H ◁ (d₂ ≫ inv c₂))) ≫ inv γ₂ ≫
        ((trace ▷ K₂) ≫ (λ_ K₂).hom) := by
  have hpair : (trace ▷ K₁) ≫ (𝟙_ 𝒮 ◁ g) =
      tensorHom (𝟙 (R.obj H)) g ≫ (trace ▷ K₂) := by
    have h1 : (trace ▷ K₁) ≫ (𝟙_ 𝒮 ◁ g) = tensorHom trace g := by
      rw [← tensorHom_id trace K₁, ← id_tensorHom (𝟙_ 𝒮) g, tensorHom_comp_tensorHom]; simp
    have h2 : tensorHom (𝟙 (R.obj H)) g ≫ (trace ▷ K₂) = tensorHom trace g := by
      rw [← tensorHom_id trace K₂, tensorHom_comp_tensorHom]; simp
    rw [h1, h2]
  have hstep3 : ((trace ▷ K₁) ≫ (λ_ K₁).hom) ≫ g =
      tensorHom (𝟙 (R.obj H)) g ≫ ((trace ▷ K₂) ≫ (λ_ K₂).hom) := by
    calc ((trace ▷ K₁) ≫ (λ_ K₁).hom) ≫ g
        = (trace ▷ K₁) ≫ ((λ_ K₁).hom ≫ g) := Category.assoc _ _ _
      _ = (trace ▷ K₁) ≫ ((𝟙_ 𝒮 ◁ g) ≫ (λ_ K₂).hom) := by
            rw [← leftUnitor_naturality g]
      _ = ((trace ▷ K₁) ≫ (𝟙_ 𝒮 ◁ g)) ≫ (λ_ K₂).hom :=
            (Category.assoc _ _ _).symm
      _ = (tensorHom (𝟙 (R.obj H)) g ≫ (trace ▷ K₂)) ≫ (λ_ K₂).hom := by
            rw [hpair]
      _ = tensorHom (𝟙 (R.obj H)) g ≫ ((trace ▷ K₂) ≫ (λ_ K₂).hom) :=
            Category.assoc _ _ _
  have hinv : inv γ₁ ≫ tensorHom (𝟙 (R.obj H)) g =
      R.map (tensorHom (𝟙 H) (Lp.map g)) ≫ inv γ₂ := by
    apply (cancel_mono γ₂).mp
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    apply (cancel_epi γ₁).mp
    simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    exact γnat.symm
  have hS : ((β_ A H).hom ≫ (H ◁ (d₁ ≫ inv c₁))) ≫
        tensorHom (𝟙 H) (Lp.map g) =
      (β_ A H).hom ≫ (H ◁ (d₂ ≫ inv c₂)) := by
    rw [Category.assoc, ← id_tensorHom H (d₁ ≫ inv c₁), ← id_tensorHom H (d₂ ≫ inv c₂),
      tensorHom_comp_tensorHom]
    simp only [Category.id_comp, hd_eq]
  calc (R.map ((β_ A H).hom ≫ (H ◁ (d₁ ≫ inv c₁))) ≫ inv γ₁ ≫
        ((trace ▷ K₁) ≫ (λ_ K₁).hom)) ≫ g
      = R.map ((β_ A H).hom ≫ (H ◁ (d₁ ≫ inv c₁))) ≫ inv γ₁ ≫
          (tensorHom (𝟙 (R.obj H)) g ≫ ((trace ▷ K₂) ≫ (λ_ K₂).hom)) := by
        rw [Category.assoc (R.map ((β_ A H).hom ≫ (H ◁ (d₁ ≫ inv c₁))))
            (inv γ₁ ≫ ((trace ▷ K₁) ≫ (λ_ K₁).hom)) g,
          Category.assoc (inv γ₁) ((trace ▷ K₁) ≫ (λ_ K₁).hom) g, hstep3]
    _ = R.map ((β_ A H).hom ≫ (H ◁ (d₁ ≫ inv c₁))) ≫
          (R.map (tensorHom (𝟙 H) (Lp.map g)) ≫ inv γ₂ ≫
            ((trace ▷ K₂) ≫ (λ_ K₂).hom)) := by
        rw [← Category.assoc (inv γ₁) (tensorHom (𝟙 (R.obj H)) g)
            ((trace ▷ K₂) ≫ (λ_ K₂).hom), hinv,
          Category.assoc (R.map (tensorHom (𝟙 H) (Lp.map g))) (inv γ₂)
            ((trace ▷ K₂) ≫ (λ_ K₂).hom)]
    _ = R.map ((β_ A H).hom ≫ (H ◁ (d₂ ≫ inv c₂))) ≫ inv γ₂ ≫
          ((trace ▷ K₂) ≫ (λ_ K₂).hom) := by
        rw [← Category.assoc (R.map ((β_ A H).hom ≫ (H ◁ (d₁ ≫ inv c₁))))
            (R.map (tensorHom (𝟙 H) (Lp.map g)))
            (inv γ₂ ≫ ((trace ▷ K₂) ≫ (λ_ K₂).hom)),
          ← Functor.map_comp, hS]

theorem sqCompositePostcomp : ∀ {U M : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (A H Kp Kp₂ : DerivedCategory (DifferentialStackModules U))
    (K₁ K₂ : DerivedCategory (DifferentialStackModules M))
    (d₁ : A ⟶ Kp) (d₂ : A ⟶ Kp₂)
    (c₁ : (dmStackDerivedPullback π hM hU).obj K₁ ⟶ Kp)
    (c₂ : (dmStackDerivedPullback π hM hU).obj K₂ ⟶ Kp₂)
    (g : K₁ ⟶ K₂) [IsIso c₁] [IsIso c₂]
    (hγ₁ : IsIso ((CategoryTheory.Sheaf.canonicalProjectionMorphism
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism π hM hU)).1 H K₁))
    (hγ₂ : IsIso ((CategoryTheory.Sheaf.canonicalProjectionMorphism
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism π hM hU)).1 H K₂))
    (trace : (unboundedTotalDirectImage
        (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶
      𝟙_ (DerivedCategory (DifferentialStackModules M)))
    (hd_eq : (d₁ ≫ inv c₁) ≫ (dmStackDerivedPullback π hM hU).map g = d₂ ≫ inv c₂),
    @universalCotangentMorphismComposite U M π hU hM A H Kp K₁ d₁ c₁ _ trace hγ₁ ≫ g =
      @universalCotangentMorphismComposite U M π hU hM A H Kp₂ K₂ d₂ c₂ _ trace hγ₂ := by
  intro U M π hU hM A H Kp Kp₂ K₁ K₂ d₁ d₂ c₁ c₂ g instc₁ instc₂ hγ₁ hγ₂ trace hd_eq
  let R : DerivedCategory (DifferentialStackModules U) ⥤
      DerivedCategory (DifferentialStackModules M) :=
    unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)
  let L : DerivedCategory (DifferentialStackModules M) ⥤
      DerivedCategory (DifferentialStackModules U) := dmStackDerivedPullback π hM hU
  let γ₁ := (CategoryTheory.Sheaf.canonicalProjectionMorphism
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism π hM hU)).1 H K₁
  let γ₂ := (CategoryTheory.Sheaf.canonicalProjectionMorphism
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism π hM hU)).1 H K₂
  have hγnat : γ₁ ≫ R.map (tensorHom (𝟙 H) (L.map g)) =
      tensorHom (𝟙 (R.obj H)) g ≫ γ₂ :=
    (CategoryTheory.Sheaf.canonicalProjectionMorphism
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism π hM hU)).2.2.2 H g
  letI := instc₁
  letI := instc₂
  have heq₁ := @universalCotangentMorphismComposite_eq U M π hU hM A H Kp K₁ d₁ c₁ instc₁ trace hγ₁
  have heq₂ := @universalCotangentMorphismComposite_eq U M π hU hM A H Kp₂ K₂ d₂ c₂ instc₂ trace hγ₂
  rw [heq₁, heq₂]
  exact @compositeEqAbstract _ _ _ _ _ _ _ _ R L A H Kp Kp₂ K₁ K₂ d₁ d₂ c₁ c₂ instc₁ instc₂ g
    γ₁ γ₂ hγ₁ hγ₂ hγnat trace hd_eq

end HodgeAtoms.Stack
