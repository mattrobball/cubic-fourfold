module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.top_sections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_isSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.finite_locally_free_etale_zariski_value_small
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_scheme_direct_image_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.zariski_finite_locally_free_of_etale

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- Retain the presheaf model of a term of the obstruction theory, along
with quasi-coherence on the étale side and projectivity on the affine side. -/
theorem regularSpecialization_termModel {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (Y : DifferentialStackModules X)
    (hY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Y)
    (T : Scheme.{0}) [IsAffine T] (f : StackInGroupoids.Hom (schemeStack T) X) :
    let M := (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism f hX (schemeStack_isDeligneMumford T))).obj Y
    M.IsQuasicoherent ∧ ∃ V : T.Modules,
      Scheme.Modules.isFiniteLocallyFree T V ∧ Module.Finite Γ(T, ⊤) Γ(V, ⊤) ∧
      Module.Projective Γ(T, ⊤) Γ(V, ⊤) ∧
      Nonempty (uliftModulePresheaf.{1} T.ringCatSheaf.obj V.val ≅ schemeEtaleZariskiModulePresheaf T M) := by
  intro M
  have hM := etalePullback_isFiniteLocallyFree hX Y hY T f
  have : M.IsLocallyFree := hM.1
  have : M.IsFinitePresentation := hM.2
  obtain ⟨V, ⟨b⟩⟩ := smoothSchemeDirectImageDescends T (schemeEtaleZariskiModulePresheaf T M)
    ⟨⟨_, schemeEtaleZariskiModulePresheaf_isSheaf M⟩, ⟨Iso.refl _⟩⟩
    (fun U => finiteLocallyFreeEtaleZariskiValueSmall hM U)
  have hv := zariskiFiniteLocallyFreeOfEtale hM V ⟨b⟩
  have : V.IsLocallyFree := hv.1
  have : V.IsFinitePresentation := hv.2
  obtain ⟨hfin, hproj⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen V).mp
    hv ⊤ (isAffineOpen_top T)
  exact ⟨inferInstance, V, hv, hfin, hproj, ⟨b⟩⟩

end HodgeAtoms.Stack
