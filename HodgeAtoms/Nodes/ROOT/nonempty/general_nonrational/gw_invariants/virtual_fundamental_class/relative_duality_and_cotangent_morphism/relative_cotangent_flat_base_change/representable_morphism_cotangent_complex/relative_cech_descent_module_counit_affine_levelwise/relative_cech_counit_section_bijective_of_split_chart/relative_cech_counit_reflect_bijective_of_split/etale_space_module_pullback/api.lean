module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackIdIso

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

theorem spaceModulePullback_eq {A B : AlgSpace.{u}} (q : A ⟶ B) :
    spaceModulePullback q =
      Sheaf.modulePullback.{u + 1}
        (structureSheafCommRing (ofAlgSpace B).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (CategoryTheory.Pseudofunctor.ofPresheafMap q.hom)
          (algebraicSpace_isDeligneMumford B) (algebraicSpace_isDeligneMumford A)) := by
  rw [spaceModulePullback]

/-- Composition comparison for `spaceModulePullback`: pullback along a composite
identifies with the composite of the pullbacks in reverse order. -/
noncomputable def spaceModulePullbackCompIso {A B C : AlgSpace.{u}} (q : A ⟶ B) (r : B ⟶ C) :
    spaceModulePullback (q ≫ r) ≅ spaceModulePullback r ⋙ spaceModulePullback q := by
  have hqr : (q ≫ r).hom = q.hom ≫ r.hom := rfl
  have h1 : spaceModulePullback (q ≫ r) ≅
      Sheaf.modulePullback.{u + 1}
        (structureSheafCommRing (ofAlgSpace C).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism
          (CategoryTheory.Pseudofunctor.ofPresheafMap (q.hom ≫ r.hom))
          (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford A)) := by
    rw [spaceModulePullback_eq]
    exact eqToIso (congrArg (fun α =>
      Sheaf.modulePullback.{u + 1}
        (structureSheafCommRing (ofAlgSpace C).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (CategoryTheory.Pseudofunctor.ofPresheafMap α)
          (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford A))) hqr)
  have h2 : Sheaf.modulePullback.{u + 1}
        (structureSheafCommRing (ofAlgSpace C).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism
          (CategoryTheory.Pseudofunctor.ofPresheafMap (q.hom ≫ r.hom))
          (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford A)) ≅
      Sheaf.modulePullback.{u + 1}
        (structureSheafCommRing (ofAlgSpace C).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism
          ((CategoryTheory.Pseudofunctor.ofPresheafMap q.hom).vcomp
            (CategoryTheory.Pseudofunctor.ofPresheafMap r.hom))
          (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford A)) :=
    Sheaf.modulePullbackTwoIso.{u + 1}
      (etaleRingedToposTwoCellIso (algebraicSpace_isDeligneMumford C)
        (algebraicSpace_isDeligneMumford A)
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp q.hom r.hom))
  have h3 : Sheaf.modulePullback.{u + 1}
        (structureSheafCommRing (ofAlgSpace C).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism
          ((CategoryTheory.Pseudofunctor.ofPresheafMap q.hom).vcomp
            (CategoryTheory.Pseudofunctor.ofPresheafMap r.hom))
          (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford A)) ≅
      Sheaf.modulePullback.{u + 1}
        (structureSheafCommRing (ofAlgSpace C).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor)
        ((inducedEtaleRingedToposMorphism
            (CategoryTheory.Pseudofunctor.ofPresheafMap r.hom)
            (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford B)).comp
          (inducedEtaleRingedToposMorphism
            (CategoryTheory.Pseudofunctor.ofPresheafMap q.hom)
            (algebraicSpace_isDeligneMumford B) (algebraicSpace_isDeligneMumford A))) :=
    Sheaf.modulePullbackTwoIso.{u + 1}
      (@etaleRingedToposCompositionIso (ofAlgSpace C) (ofAlgSpace B) (ofAlgSpace A) (CategoryTheory.Pseudofunctor.ofPresheafMap r.hom)
        (CategoryTheory.Pseudofunctor.ofPresheafMap q.hom)
        (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford B)
        (algebraicSpace_isDeligneMumford A))
  have h4 : Sheaf.modulePullback.{u + 1}
        (structureSheafCommRing (ofAlgSpace C).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor)
        ((inducedEtaleRingedToposMorphism
            (CategoryTheory.Pseudofunctor.ofPresheafMap r.hom)
            (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford B)).comp
          (inducedEtaleRingedToposMorphism
            (CategoryTheory.Pseudofunctor.ofPresheafMap q.hom)
            (algebraicSpace_isDeligneMumford B) (algebraicSpace_isDeligneMumford A))) ≅
      spaceModulePullback r ⋙ spaceModulePullback q := by
    rw [spaceModulePullback_eq, spaceModulePullback_eq]
    exact Sheaf.modulePullbackCompIso.{u + 1} _ _
  exact h1.trans (h2.trans (h3.trans h4))

/-- The pullback along the identity identifies with the identity functor. -/
noncomputable def spaceModulePullbackIdIso (A : AlgSpace.{u}) :
    spaceModulePullback (𝟙 A) ≅
      𝟭 (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor))) := by
  rw [spaceModulePullback_eq]
  exact Sheaf.modulePullbackTwoIso.{u + 1}
      (etaleRingedToposTwoCellIso (algebraicSpace_isDeligneMumford A)
        (algebraicSpace_isDeligneMumford A)
        (Pseudofunctor.ofPresheafMapId A.obj)) ≪≫
    Sheaf.modulePullbackTwoIso.{u + 1}
      (etaleRingedToposIdentityIso (ofAlgSpace A)
        (algebraicSpace_isDeligneMumford A)) ≪≫
    Sheaf.modulePullbackIdIso.{u + 1} _

/-- Transport of `spaceModulePullback` along an equality of space morphisms. -/
noncomputable def spaceModulePullbackCongr {A B : AlgSpace.{u}} {q r : A ⟶ B} (h : q = r) :
    spaceModulePullback q ≅ spaceModulePullback r :=
  eqToIso (congrArg spaceModulePullback h)

end HodgeAtoms.Stack
