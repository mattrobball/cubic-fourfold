module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.AlgebraicGeometry.Scheme
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_module_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.etale_reflects_bundle_epi
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import TauCeti.CategoryTheory.Adjunction.Additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.slice_top_cohomology_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_is_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_direct_image_preserves_qc

/-! # Transport of mono/epi along the etale-to-Zariski lift -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms

/-- A finite locally free sheaf of modules on the small etale site of a scheme stack is
quasi-coherent. -/
theorem schemeIndex_isQuasicoherent_of_isFiniteLocallyFree {X : Scheme.{0}}
    {M' : SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))}
    (h : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)) M') :
    SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)) M' := by
  haveI := h.2
  infer_instance

/-- If a map of finite locally free modules on a scheme, after the native Zariski lift,
is conjugate by the descent isomorphisms to the direct image of an epimorphism of
quasi-coherent etale sheaves, then it is an epimorphism. -/
theorem schemeIndex_epi_of_lift_conj {X : Scheme.{0}} {A B : X.Modules}
    (hA : Scheme.Modules.isFiniteLocallyFree X A)
    (hB : Scheme.Modules.isFiniteLocallyFree X B)
    {A' B' : SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))}
    (eA : (nativeZariskiModuleLift X).obj A ≅
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj A')
    (eB : (nativeZariskiModuleLift X).obj B ≅
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj B')
    (b : A' ⟶ B') (hb : Epi b)
    (hA' : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)) A')
    (hB' : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)) B')
    {g : A ⟶ B}
    (hg : (nativeZariskiModuleLift X).map g =
      eA.hom ≫ (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).map b ≫
        eB.inv) :
    Epi g := by
  apply epi_of_normalChartEtaleModule_map_epi g hA hB
  set adj := Sheaf.modulePullbackDirectImageAdjunction _ _
    (etaleZariskiRingedToposMorphism X) with hadj
  haveI : IsIso (adj.counit.app A') := etaleZariskiQcCounitIsIso X A' hA'
  haveI : IsIso (adj.counit.app B') := etaleZariskiQcCounitIsIso X B' hB'
  haveI : Epi (adj.counit.app A' ≫ b) := by infer_instance
  have hepiGFC : Epi (((zariskiLiftedCommRingSheaf X).fst.modulePullback
      (structureSheafCommRing (schemeStack X).toSchPseudofunctor)
      (etaleZariskiRingedToposMorphism X)).map
      ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).map b)) := by
    rw [← epi_comp_iff_of_isIso _ (adj.counit.app B')]
    have hnat := adj.counit.naturality b
    simp only [Functor.comp_map, Functor.id_map] at hnat
    rw [hnat]
    infer_instance
  haveI := hepiGFC
  show Epi (((nativeZariskiModuleLift X) ⋙
    ((zariskiLiftedCommRingSheaf X).fst.modulePullback
      (structureSheafCommRing (schemeStack X).toSchPseudofunctor)
      (etaleZariskiRingedToposMorphism X))).map g)
  rw [Functor.comp_map, hg]
  simp only [Functor.map_comp]
  infer_instance

/-- If a map of modules, after the native Zariski lift, is conjugate by isomorphisms to a
monomorphism, and the lift is fully faithful, then it is a monomorphism. -/
theorem schemeIndex_mono_of_lift_conj {X : Scheme.{0}} {A B : X.Modules}
    [((nativeZariskiModuleLift X).Full)]
    [((nativeZariskiModuleLift X).Faithful)]
    {A' B' : SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))}
    (eA : (nativeZariskiModuleLift X).obj A ≅
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj A')
    (eB : (nativeZariskiModuleLift X).obj B ≅
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj B')
    (b : A' ⟶ B')
    (hb : Mono ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).map b))
    {g : A ⟶ B}
    (hg : (nativeZariskiModuleLift X).map g =
      eA.hom ≫ (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).map b ≫
        eB.inv) :
    Mono g := by
  haveI : Mono ((nativeZariskiModuleLift X).map g) := by
    rw [hg]
    infer_instance
  refine ⟨?_⟩
  intro Z u v w
  apply (nativeZariskiModuleLift X).map_injective
  apply (cancel_mono ((nativeZariskiModuleLift X).map g)).mp
  rw [← Functor.map_comp, ← Functor.map_comp, w]





/-- If a short complex of modules on a scheme, after the native Zariski lift, is conjugate
by the descent isomorphisms to the direct image of a short exact complex of etale sheaves,
then it is exact. -/
theorem schemeIndex_exact_of_lift_conj {X : Scheme.{0}} {S : ShortComplex X.Modules}
    {S' : ShortComplex (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)))}
    (e₁ : (nativeZariskiModuleLift X).obj S.X₁ ≅
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj S'.X₁)
    (e₂ : (nativeZariskiModuleLift X).obj S.X₂ ≅
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj S'.X₂)
    (e₃ : (nativeZariskiModuleLift X).obj S.X₃ ≅
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj S'.X₃)
    (hf : (nativeZariskiModuleLift X).map S.f =
      e₁.hom ≫ (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).map S'.f ≫
        e₂.inv)
    (hg : (nativeZariskiModuleLift X).map S.g =
      e₂.hom ≫ (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).map S'.g ≫
        e₃.inv)
    (hS' : S'.ShortExact)
    [((nativeZariskiModuleLift X).Full)]
    [((nativeZariskiModuleLift X).Faithful)] :
    S.Exact := by
  haveI : (nativeZariskiModuleLift X).Additive :=
    (nativeZariskiModuleLift_exact X).1
  haveI : (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).IsRightAdjoint :=
    (Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism X)).isRightAdjoint
  haveI : (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).Additive := by
    infer_instance
  let F := nativeZariskiModuleLift X
  change F.map S.f = _ at hf
  change F.map S.g = _ at hg
  let G := Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)
  haveI : Mono S'.f := hS'.mono_f
  haveI : Mono S.f := schemeIndex_mono_of_lift_conj e₁ e₂ S'.f (by infer_instance) hf
  have hc := Limits.KernelFork.mapIsLimit (Limits.KernelFork.ofι S'.f S'.zero) hS'.fIsKernel G
  apply ShortComplex.exact_of_f_is_kernel
  refine Limits.KernelFork.IsLimit.ofι' S.f S.zero (fun {A} k hk => ?_)
  have hkF : F.map k ≫ F.map S.g = 0 := by
    rw [← Functor.map_comp, hk, Functor.map_zero]
  have hkG : (F.map k ≫ e₂.hom) ≫ G.map S'.g = 0 := by
    apply (cancel_mono e₃.inv).mp
    rw [Category.assoc, Category.assoc, ← hg, hkF, Limits.zero_comp]
  let c := Limits.KernelFork.ofι (F.map k ≫ e₂.hom) hkG
  have hl : hc.lift c ≫ G.map S'.f = F.map k ≫ e₂.hom :=
    Limits.Fork.IsLimit.lift_ι (t := c) hc
  refine ⟨F.preimage (hc.lift c ≫ e₁.inv), ?_⟩
  apply F.map_injective
  rw [Functor.map_comp, F.map_preimage, hf]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hl, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end HodgeAtoms
