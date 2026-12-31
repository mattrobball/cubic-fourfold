module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_module_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_pullback_preserves_monomorphisms
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Preadditive.LeftExact
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.SchemeEtaleZariski

/-- The étale-to-Zariski module pullback preserves equalizers. -/
@[blueprint "etale_zariski_pullback_preserves_equalizers"]
theorem etaleZariskiPullback_preservesEqualizers (X : Scheme) :
    PreservesLimitsOfShape WalkingParallelPair (etaleZariskiModuleAdjunction X).1 := by
  haveI : (etaleZariskiModuleAdjunction X).1.IsLeftAdjoint :=
    (etaleZariskiModuleAdjunction X).2.2.isLeftAdjoint
  haveI := etaleZariskiPullback_preservesMonomorphisms X
  haveI : PreservesColimitsOfShape WalkingParallelPair (etaleZariskiModuleAdjunction X).1 :=
    (etaleZariskiModuleAdjunction X).2.2.leftAdjoint_preservesColimits.preservesColimitsOfShape
  haveI : CategoryTheory.Functor.PreservesHomology (etaleZariskiModuleAdjunction X).1 :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels _
  haveI : ∀ {A B} (f : A ⟶ B),
      PreservesLimit (parallelPair f 0) (etaleZariskiModuleAdjunction X).1 :=
    fun f => Functor.PreservesHomology.preservesKernel _ f
  exact Functor.preservesEqualizers_of_preservesKernels _

end HodgeAtoms.SchemeEtaleZariski
