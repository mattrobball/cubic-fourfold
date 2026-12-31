module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_adjunction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.qc_derived_subcategory_public.qcDerivedSubcategory

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_open_inclusion_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_comm_ring_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.representably_flat_pullback_quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.SchemeEtaleZariski

attribute [local instance] HasDerivedCategory.standard

universe u

/-- Derived pullback along the change from the Zariski site to the étale site preserves
quasi-coherent cohomology. -/
@[blueprint "etale_zariski_derived_unit_preserves_qc"]
theorem etaleZariskiDerivedUnitPreservesQC (X : Scheme.{u})
    (K : DerivedCategory (SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X)))
    (hK : ∀ i : ℤ, SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} X)
      ((DerivedCategory.homologyFunctor _ i).obj K)) :
    let A := etaleZariskiDerivedAdjunction X
    qcDerivedSubcategory (schemeStack X).toSchPseudofunctor (A.1.obj K) := by
  let L := (etaleZariskiModuleAdjunction X).1
  let : PreservesFiniteLimits L := etaleZariskiExactPullback X
  let : PreservesColimitsOfSize.{0, 0} L :=
    (etaleZariskiModuleAdjunction X).2.2.leftAdjoint_preservesColimits
  let : L.Additive := preservesFiniteLimits_le_additiveFunctor _ _ L inferInstance
  let Y := (schemeStack X).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
  let F := (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse ⋙
    zariskiRestrictionSiteFunctor Y X chart.v chart.isEtale
  have hqc (M : SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X))
      (hM : SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} X) M) :
      SheafOfModules.isQuasicoherent (structureSheaf Y) (L.obj M) := by
    have : RepresentablyFlat F := etaleZariskiOpenInclusion_flat X
    rw [show L = SheafOfModules.pullback (etaleZariskiRingMap X) from
      etaleZariskiModuleAdjunction_fst X]
    exact representablyFlatPullbackQuasicoherent F
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).2
      (structureSheafComparison (schemeStack X))
      (etaleZariskiRingMap X) M hM
  intro A
  rw [show A.1 = L.mapDerivedCategory from etaleZariskiDerivedAdjunction_fst X]
  intro i
  exact (SheafOfModules.isQuasicoherent (structureSheaf (schemeStack X).toSchPseudofunctor)).prop_of_iso
    (((Functor.mapDerivedCategoryCompHomologyFunctorIso L) i).app K).symm (hqc _ (hK i))

end HodgeAtoms.SchemeEtaleZariski
