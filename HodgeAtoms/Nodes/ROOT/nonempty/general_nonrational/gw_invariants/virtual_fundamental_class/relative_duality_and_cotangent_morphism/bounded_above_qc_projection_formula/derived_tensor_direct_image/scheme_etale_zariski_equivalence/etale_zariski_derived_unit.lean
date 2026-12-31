module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_unit_preserves_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_unit_is_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.qc_derived_subcategory_public.qcDerivedSubcategory

public section

open CategoryTheory AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.SchemeEtaleZariski

attribute [local instance] HasDerivedCategory.standard

universe u

/-- Derived change-of-topology pullback preserves quasi-coherent cohomology and its unit
is invertible on every Zariski complex with quasi-coherent cohomology. -/
@[blueprint "etale_zariski_derived_unit"]
theorem etaleZariskiDerivedUnit (X : Scheme.{u})
    (K : DerivedCategory (SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X)))
    (hK : ∀ i : ℤ, SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} X)
      ((DerivedCategory.homologyFunctor _ i).obj K)) :
    let A := etaleZariskiDerivedAdjunction X
    qcDerivedSubcategory (schemeStack X).toSchPseudofunctor (A.1.obj K) ∧
      IsIso (A.2.2.unit.app K) := by
  constructor
  · exact etaleZariskiDerivedUnitPreservesQC X K hK
  · exact etaleZariskiDerivedUnitIsIso X K hK

end HodgeAtoms.SchemeEtaleZariski
