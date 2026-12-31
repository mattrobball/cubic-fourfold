module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1_public.totalPullbackIdentityComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.right_unitor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5.api.totalPullbackTwoMorphismComparison_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.total_pullback_composition_right_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence_public.ringedToposTotalLeftPullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_cotangent_augmentation_cube

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] _root_.Child1

universe w

/-- If `ι ≅ id`, then the comparison of `Lη^*` with `Lη^*` followed by `Lι^*` is the inverse of the comparison
of `Lι^*` with the identity functor. -/
@[blueprint "HodgeAtoms.Stack.totalPullbackComparison_unit_app"]
theorem totalPullbackComparison_unit_app
    {C₁ C₂ : Type w} [SmallCategory C₁] [SmallCategory C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {R₁ : Sheaf J₁ CommRingCat.{w}} {R₂ : Sheaf J₂ CommRingCat.{w}}
    (η : RingedToposMorphism R₁ R₂) (ι : RingedToposMorphism R₂ R₂)
    (κ : RingedToposMorphism.Iso ι (RingedToposMorphism.id R₂))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₂))]
    [(modulePullback R₁ R₂ η).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₁ R₂ η).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R₂ R₂ ι).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₂ R₂ ι).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R₁ R₂ (η.comp ι)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₁ R₂ (η.comp ι)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R₂ R₂ (RingedToposMorphism.id R₂)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₂ R₂ (RingedToposMorphism.id R₂)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (M : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R₁))) :
    (totalPullbackTwoMorphismComparison.{w} (ringedToposIsoSymm
        ((ringedToposCompWhiskerSecondIso η κ).trans (RingedToposMorphism.rightUnitor η))) ≪≫
      totalPullbackCompositionComparison.{w} η ι).hom.app M =
    (totalPullbackTwoMorphismComparison.{w} κ ≪≫
      totalPullbackIdentityComparison.{w} R₂).inv.app
        ((ringedToposTotalLeftPullback R₁ R₂ η).obj M) := by
  have hA : ∀ {C D : Type w} [SmallCategory C] [SmallCategory D] {J : GrothendieckTopology C}
      {K : GrothendieckTopology D} {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
      (φ : RingedToposMorphism R S), (modulePullback R S φ).Additive :=
    fun φ => (modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  have hL : ∀ {C D : Type w} [SmallCategory C] [SmallCategory D] {J : GrothendieckTopology C}
      {K : GrothendieckTopology D} {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
      (φ : RingedToposMorphism R S), Functor.HasLeftDerivedFunctor
        ((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    fun φ => (modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose_spec.2
  set θ := totalPullbackTwoMorphismComparison.{w} κ ≪≫ totalPullbackIdentityComparison.{w} R₂ with hθ
  set β := (ringedToposCompWhiskerSecondIso η κ).trans (RingedToposMorphism.rightUnitor η) with hβ
  have hunit : totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.rightUnitor η) =
      totalPullbackCompositionComparison.{w} η (RingedToposMorphism.id R₂) ≪≫
        Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R₁ R₂ η)
          (totalPullbackIdentityComparison.{w} R₂) ≪≫
        Functor.rightUnitor (ringedToposTotalLeftPullback R₁ R₂ η) := by
    have h := totalPullbackTwoMorphismComparison_eq_coherence.{w}
      (RingedToposMorphism.rightUnitor η)
    rw [h]
    exact ((((ringedToposTotalLeftPullback_coherence.{w}.2.2).choose_spec).choose_spec).choose_spec.2.2.2.2
      η).2.symm
  have hnat := totalPullbackCompositionComparison_right_naturality.{w} η κ
    (ringedToposCompWhiskerSecondIso η κ) (ringedToposCompWhiskerSecondIso_alpha η κ)
  have hβ' : totalPullbackTwoMorphismComparison.{w} β =
      totalPullbackCompositionComparison.{w} η ι ≪≫
        Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R₁ R₂ η) θ ≪≫
        Functor.rightUnitor (ringedToposTotalLeftPullback R₁ R₂ η) := by
    have htr := totalPullbackTwoMorphismComparison_trans.{w}
      (ringedToposCompWhiskerSecondIso η κ) (RingedToposMorphism.rightUnitor η)
    refine htr.trans ((congrArg (totalPullbackTwoMorphismComparison.{w}
      (ringedToposCompWhiskerSecondIso η κ) ≪≫ ·) hunit).trans
        ((Iso.trans_assoc _ _ _).symm.trans ((congrArg (· ≪≫ _) hnat).trans ?_)))
    exact (Iso.trans_assoc _ _ _).trans (congrArg (totalPullbackCompositionComparison.{w} η ι ≪≫ ·)
      ((Iso.trans_assoc _ _ _).symm.trans
        (congrArg (· ≪≫ Functor.rightUnitor (ringedToposTotalLeftPullback R₁ R₂ η))
          (Functor.isoWhiskerLeft_trans _ _ _).symm)))
  have happ : (totalPullbackTwoMorphismComparison.{w} β).hom.app M =
      (totalPullbackCompositionComparison.{w} η ι).hom.app M ≫
        θ.hom.app ((ringedToposTotalLeftPullback R₁ R₂ η).obj M) :=
    (congrArg (fun z => z.hom.app M) hβ').trans
      (congrArg ((totalPullbackCompositionComparison.{w} η ι).hom.app M ≫ ·) (Category.comp_id _))
  have hsym := totalPullbackTwoMorphismComparison_symm.{w} β
  rw [Iso.trans_hom, NatTrans.comp_app, hsym]
  have h1 : (totalPullbackTwoMorphismComparison.{w} β).inv.app M ≫
      (totalPullbackTwoMorphismComparison.{w} β).hom.app M = 𝟙 _ := Iso.inv_hom_id_app _ M
  rw [happ, ← Category.assoc] at h1
  exact ((θ.app ((ringedToposTotalLeftPullback R₁ R₂ η).obj M)).comp_hom_eq_id).mp h1

end HodgeAtoms.Stack
