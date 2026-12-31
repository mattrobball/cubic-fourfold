module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_module_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_pullback_preserves_finite_products
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_pullback_preserves_equalizers
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

public section

open CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.SchemeEtaleZariski

/-- Pullback along the étale-to-Zariski change of topology preserves finite limits. -/
@[blueprint "etale_zariski_exact_pullback"]
theorem etaleZariskiExactPullback (X : Scheme) :
    PreservesFiniteLimits (etaleZariskiModuleAdjunction X).1 := by
  letI : PreservesFiniteProducts (etaleZariskiModuleAdjunction X).1 :=
    etaleZariskiPullback_preservesFiniteProducts X
  letI : PreservesLimitsOfShape WalkingParallelPair (etaleZariskiModuleAdjunction X).1 :=
    etaleZariskiPullback_preservesEqualizers X
  exact preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts
    (etaleZariskiModuleAdjunction X).1

end HodgeAtoms.SchemeEtaleZariski
