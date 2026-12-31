module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_dual_pairing

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- **Pullback commutes with the dual of a pulled back perfect complex.** For maps
`N ⟶ P ⟶ M` of Deligne–Mumford stacks and a complex on `M` which is perfect locally for the
étale topology, the map from the pullback along `N ⟶ P` of the dual of its pullback to `P` to
the dual of the pullback is an isomorphism. -/
theorem bigJFixed_pulled_dualPullback {M P N : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hP : IsDeligneMumford P) (hN : IsDeligneMumford N) (h : StackInGroupoids.Hom P M)
    (g : StackInGroupoids.Hom N P) {X : D[M]}
    (hX : ∃ P' : (etaleLocallyPerfect M.toSchPseudofunctor).FullSubcategory,
      Nonempty (X ≅ (etaleDerivedModuleEquivalence M hM).functor.obj P'.obj.obj)) :
    IsIso (dualPullback hP hN g ((dmStackDerivedPullback h hM hP).obj X)) := by
  obtain ⟨P', ⟨e⟩⟩ := hX
  let _ : MonoidalClosed D[M] := derivedSheafMonoidalClosedData Ret[M]
  let _ : MonoidalClosed D[P] := derivedSheafMonoidalClosedData Ret[P]
  let _ : MonoidalClosed D[N] := derivedSheafMonoidalClosedData Ret[N]
  let _ : (dmStackDerivedPullback h hM hP).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism h hM hP)
  let _ : (dmStackDerivedPullback g hP hN).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism g hP hN)
  have _ : IsIso ((dmStackDerivedPullback g hP hN).ihomComparison
      ((dmStackDerivedPullback h hM hP).obj X)) :=
    ihomComparison_isIso_of_iso_dualizable _
      (@Functor.mapExactPairing _ _ _ _ _ _ (dmStackDerivedPullback h hM hP) _ _ _
        (etalePerfectDualPairing M hM P'.obj P'.property))
      ((dmStackDerivedPullback h hM hP).mapIso e)
  have _ : IsIso (Functor.OplaxMonoidal.η (dmStackDerivedPullback g hP hN)) := by
    rw [← CategoryTheory.Functor.Monoidal.εIso_inv]
    infer_instance
  rw [dualPullback_eq]
  infer_instance

end HodgeAtoms.Stack
