module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_counit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_unit_preserves_qc
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_unit_is_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_adjunction.api
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

attribute [local instance] HasDerivedCategory.standard

universe u

/-- The unit of the derived change-of-topology adjunction is invertible on complexes with
quasi-coherent cohomology. -/
@[blueprint "etale_zariski_derived_unit_is_iso"]
theorem etaleZariskiDerivedUnitIsIso (X : Scheme.{u})
    (K : DerivedCategory (SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X)))
    (hK : ∀ i : ℤ, SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} X)
      ((DerivedCategory.homologyFunctor _ i).obj K)) :
    let A := etaleZariskiDerivedAdjunction X
    IsIso (A.2.2.unit.app K) := by
  let A := etaleZariskiDerivedAdjunction X
  let L := (etaleZariskiModuleAdjunction X).1
  letI : PreservesFiniteLimits L := etaleZariskiExactPullback X
  letI : PreservesColimitsOfSize.{0, 0} L :=
    (etaleZariskiModuleAdjunction X).2.2.leftAdjoint_preservesColimits
  letI : L.Additive := preservesFiniteLimits_le_additiveFunctor _ _ L inferInstance
  have hA : A.1 = L.mapDerivedCategory := etaleZariskiDerivedAdjunction_fst X
  change IsIso (A.2.2.unit.app K)
  have hLK : qcDerivedSubcategory (schemeStack X).toSchPseudofunctor (A.1.obj K) := by
    change qcDerivedSubcategory (schemeStack X).toSchPseudofunctor
      ((etaleZariskiDerivedAdjunction X).1.obj K)
    exact etaleZariskiDerivedUnitPreservesQC X K hK
  have hC := etaleZariskiDerivedCounit X (A.1.obj K) hLK
  change (∀ i : ℤ, SheafOfModules.isQuasicoherent
      (zariskiLiftedStructureSheaf.{u, u + 1} X)
      ((DerivedCategory.homologyFunctor _ i).obj (A.2.1.obj (A.1.obj K)))) ∧
    IsIso (A.2.2.counit.app (A.1.obj K)) at hC
  obtain ⟨hRLK, hc⟩ := hC
  let η := A.2.2.unit.app K
  have hGη : IsIso (A.1.map η) := by
    letI : IsIso (A.2.2.counit.app (A.1.obj K)) := hc
    have hmap_eq : A.1.map η = inv (A.2.2.counit.app (A.1.obj K)) := by
      rw [← cancel_mono (A.2.2.counit.app (A.1.obj K)), IsIso.inv_hom_id]
      exact A.2.2.left_triangle_components K
    rw [hmap_eq]
    infer_instance
  rw [DerivedCategory.isIso_iff]
  intro q
  have hGη' : IsIso (L.mapDerivedCategory.map η) :=
    (NatIso.isIso_map_iff (eqToIso hA) η).mp hGη
  have hmapZar : IsIso (L.map ((DerivedCategory.homologyFunctor _ q).map η)) := by
    letI : IsIso (L.mapDerivedCategory.map η) := hGη'
    have hmapEtale : IsIso ((DerivedCategory.homologyFunctor _ q).map
        (L.mapDerivedCategory.map η)) := Functor.map_isIso _ _
    have hmapEtale' : IsIso ((L.mapDerivedCategory ⋙
        DerivedCategory.homologyFunctor _ q).map η) := by
      simpa only [Functor.comp_map] using hmapEtale
    simpa only [Functor.comp_map] using
      (NatIso.isIso_map_iff ((Functor.mapDerivedCategoryCompHomologyFunctorIso L) q) η).mp
        hmapEtale'
  let g := (DerivedCategory.homologyFunctor _ q).map η
  let M := (DerivedCategory.homologyFunctor _ q).obj K
  let N := (DerivedCategory.homologyFunctor _ q).obj (A.2.1.obj (A.1.obj K))
  have hM : SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} X) M :=
    hK q
  have hN : SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} X) N :=
    hRLK q
  have hunitM : IsIso ((etaleZariskiModuleAdjunction X).2.2.unit.app M) :=
    isIso_etaleZariskiModuleAdjunction_unit_app X M hM
  have hunitN : IsIso ((etaleZariskiModuleAdjunction X).2.2.unit.app N) :=
    isIso_etaleZariskiModuleAdjunction_unit_app X N hN
  have hgL : IsIso ((etaleZariskiModuleAdjunction X).1.map g) := hmapZar
  let adj := (etaleZariskiModuleAdjunction X).2.2
  have hcomp : IsIso (g ≫ adj.unit.app N) := by
    change IsIso ((DerivedCategory.homologyFunctor _ q).map η ≫
      (etaleZariskiModuleAdjunction X).2.2.unit.app
        ((DerivedCategory.homologyFunctor _ q).obj (A.2.1.obj (A.1.obj K))))
    have hnat := (etaleZariskiModuleAdjunction X).2.2.unit.naturality
      ((DerivedCategory.homologyFunctor _ q).map η)
    simp only [Functor.id_map, Functor.comp_obj] at hnat
    rw [hnat]
    have hRL : IsIso (((etaleZariskiModuleAdjunction X).1 ⋙
        (etaleZariskiModuleAdjunction X).2.1).map
        ((DerivedCategory.homologyFunctor _ q).map η)) := by
      haveI : IsIso ((etaleZariskiModuleAdjunction X).1.map
          ((DerivedCategory.homologyFunctor _ q).map η)) := hgL
      change IsIso ((etaleZariskiModuleAdjunction X).2.1.map
        ((etaleZariskiModuleAdjunction X).1.map
          ((DerivedCategory.homologyFunctor _ q).map η)))
      exact Functor.map_isIso _ _
    exact IsIso.comp_isIso' (show IsIso (adj.unit.app M) from hunitM) hRL
  letI : IsIso (adj.unit.app N) := hunitN
  letI : IsIso (g ≫ adj.unit.app N) := hcomp
  change IsIso g
  exact IsIso.of_isIso_comp_right g (adj.unit.app N)

end HodgeAtoms.SchemeEtaleZariski
