module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_pushforward_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_counit_iso_of_qc_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.qc_derived_subcategory_public.qcDerivedSubcategory

public section

open CategoryTheory AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.SchemeEtaleZariski

attribute [local instance] HasDerivedCategory.standard

universe u

/-- Derived change-of-topology direct image preserves quasi-coherent cohomology and its
counit is invertible on every étale complex with quasi-coherent cohomology. -/
@[blueprint "etale_zariski_derived_counit"]
theorem etaleZariskiDerivedCounit (X : Scheme.{u})
    (K : DerivedCategory (SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor)))
    (hK : qcDerivedSubcategory (schemeStack X).toSchPseudofunctor K) :
    let A := etaleZariskiDerivedAdjunction X
    (∀ i : ℤ, SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} X)
      ((DerivedCategory.homologyFunctor _ i).obj (A.2.1.obj K))) ∧
        IsIso (A.2.2.counit.app K) := by
  dsimp only
  have hRK := etaleZariskiDerivedPushforwardQc X K hK
  exact ⟨hRK, etaleZariskiDerivedCounitIsoOfQcImage X K hK hRK⟩

end HodgeAtoms.SchemeEtaleZariski
