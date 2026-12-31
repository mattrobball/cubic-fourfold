module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_is_iso
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_direct_image_preserves_qc
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_counit_bijective_on_opens
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_counit_iso_of_bijective_on_opens
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_pullback_isQuasicoherent

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- At a quasi-coherent module on the small étale site, the counit of the module
pullback–direct image adjunction for `etaleZariskiRingedToposMorphism` is invertible. -/
@[blueprint "etale_zariski_qc_counit_is_iso"]
theorem etaleZariskiQcCounitIsIso (P : Scheme.{u})
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))
    (hE : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)) E) :
    IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism P)).counit.app E) := by
  have hRqc := etaleZariskiQcDirectImagePreservesQc P E hE
  have hunit : IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism P)).unit.app
      ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E)) :=
    etaleZariskiQcUnitIsIso P _ hRqc
  have hcomp : IsIso (((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism P)).unit.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E)) ≫
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).map
        ((Sheaf.modulePullbackDirectImageAdjunction _ _
          (etaleZariskiRingedToposMorphism P)).counit.app E)) := by
    rw [(Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism P)).right_triangle_components]
    infer_instance
  haveI := hunit
  haveI := hcomp
  have hRmap : IsIso ((Sheaf.moduleDirectImage
      (etaleZariskiRingedToposMorphism P)).map
      ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism P)).counit.app E)) :=
    IsIso.of_isIso_comp_left
      ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism P)).unit.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E)) _
  have hbij := etaleZariskiCounitBijectiveOnOpens P E hRmap
  have hsrc := etaleZariskiPullbackIsQuasicoherent P _ hRqc
  exact etaleZariskiCounitIsoOfBijectiveOnOpens P E hE hsrc hbij

end HodgeAtoms.SchemeEtaleZariski
