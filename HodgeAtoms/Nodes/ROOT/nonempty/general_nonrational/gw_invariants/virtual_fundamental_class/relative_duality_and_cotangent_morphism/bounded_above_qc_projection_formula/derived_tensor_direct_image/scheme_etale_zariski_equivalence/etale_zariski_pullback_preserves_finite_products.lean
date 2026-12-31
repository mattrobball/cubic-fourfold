module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_module_adjunction

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.SchemeEtaleZariski

/-- The étale-to-Zariski module pullback preserves finite products. -/
@[blueprint "etale_zariski_pullback_preserves_finite_products"]
theorem etaleZariskiPullback_preservesFiniteProducts (X : Scheme) :
    PreservesFiniteProducts (etaleZariskiModuleAdjunction X).1 := by
  have : ((etaleZariskiModuleAdjunction X).1).IsLeftAdjoint :=
    Adjunction.isLeftAdjoint (etaleZariskiModuleAdjunction X).2.2
  have : PreservesBinaryBiproducts ((etaleZariskiModuleAdjunction X).1) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : ((etaleZariskiModuleAdjunction X).1).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  infer_instance

end HodgeAtoms.SchemeEtaleZariski
