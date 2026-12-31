module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.comparison_functor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_counit_affine_step
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_affine_chart_point_factors_affine_open
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import StacksFrontier.CategoryTheory.Sites.Modules.LocallyBijectiveCovering

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- At a quasi-coherent module `E` on the small étale site whose pullback of its direct
image is also quasi-coherent, if the counit at `E` is bijective on sections over every
open of `P`, read on the étale site through the open inclusion, then the counit at `E` is
an isomorphism. Quasi-coherence propagates bijectivity from the opens to the affine
étale objects covering every object of the site. -/
@[blueprint "etale_zariski_counit_iso_of_bijective_on_opens"]
theorem etaleZariskiCounitIsoOfBijectiveOnOpens (P : Scheme.{u})
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))
    (hE : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)) E)
    (hsrc : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))
      ((Sheaf.modulePullback _ _ (etaleZariskiRingedToposMorphism P)).obj
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E)))
    (hbij : ∀ W : P.Opens, Function.Bijective
      (((Sheaf.modulePullbackDirectImageAdjunction _ _
          (etaleZariskiRingedToposMorphism P)).counit.app E).val.app
        (Opposite.op
          ((zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P
            (((schemeEtaleComparisonFunctor P).obj
              (Scheme.Etale.mk (𝟙 P))).object.v)
            (((schemeEtaleComparisonFunctor P).obj
              (Scheme.Etale.mk (𝟙 P))).object.isEtale)).obj W)))) :
    IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism P)).counit.app E) := by
  refine Stacks.SheafOfModules.isIso_of_bijective_val_app_on _
    (fun Z => IsAffineEtaleObject Z ∧ ∃ W : P.Opens, IsAffineOpen W ∧
      Nonempty (Z ⟶ (zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P
        (((schemeEtaleComparisonFunctor P).obj
          (Scheme.Etale.mk (𝟙 P))).object.v)
        (((schemeEtaleComparisonFunctor P).obj
          (Scheme.Etale.mk (𝟙 P))).object.isEtale)).obj W)) ?_ ?_
  · intro V
    apply etaleTopology_sieve_mem_of_pointSurj
    · intro W f _
      exact etaleSiteHom_isEtale (schemeStack P) (schemeStack_isDeligneMumford P) f
    · intro x
      obtain ⟨Z, f, W, hZaff, hWaff, ⟨g⟩, y, hy⟩ :=
        etaleZariskiPointChartFactorsAffineOpen P V x
      exact ⟨Z, f, ⟨Z, 𝟙 Z, f, ⟨hZaff, W, hWaff, ⟨g⟩⟩, by simp⟩, y, hy⟩
  · intro Z hZ
    obtain ⟨hZaff, W, hWaff, ⟨g⟩⟩ := hZ
    refine etaleZariskiQcAffineStep P hsrc hE _ g hZaff ?_ (hbij W)
    exact ⟨(P.restrictFunctor ⋙ Over.forget P).obj W, hWaff, ⟨Iso.refl _⟩⟩

end HodgeAtoms.SchemeEtaleZariski
