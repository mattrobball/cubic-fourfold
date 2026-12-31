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

/-- **Pullback commutes with the dual of a perfect complex.** For a map of Deligne–Mumford
stacks and a complex which is perfect locally for the étale topology, the map from the pullback
of the dual to the dual of the pullback is an isomorphism. -/
theorem bigJFixed_perfect_dualPullback {M N : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hN : IsDeligneMumford N) (g : StackInGroupoids.Hom N M) {P : D[M]}
    (hP : ∃ P' : (etaleLocallyPerfect M.toSchPseudofunctor).FullSubcategory,
      Nonempty (P ≅ (etaleDerivedModuleEquivalence M hM).functor.obj P'.obj.obj)) :
    IsIso (dualPullback hM hN g P) := by
  obtain ⟨P', ⟨e⟩⟩ := hP
  let _ : MonoidalClosed D[M] := derivedSheafMonoidalClosedData Ret[M]
  let _ : MonoidalClosed D[N] := derivedSheafMonoidalClosedData Ret[N]
  let _ : (dmStackDerivedPullback g hM hN).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism g hM hN)
  have _ : IsIso ((dmStackDerivedPullback g hM hN).ihomComparison P) :=
    ihomComparison_isIso_of_iso_dualizable _
      (etalePerfectDualPairing M hM P'.obj P'.property) e
  have _ : IsIso (Functor.OplaxMonoidal.η (dmStackDerivedPullback g hM hN)) := by
    rw [← CategoryTheory.Functor.Monoidal.εIso_inv]
    infer_instance
  rw [dualPullback_eq]
  infer_instance

/-- A map which is a retract of an isomorphism, by maps commuting with both, is an
isomorphism. -/
theorem bigJFixed_retract_isIso {C : Type*} [Category* C] {A B A' B' : C} {d : A ⟶ B}
    {d' : A' ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'} {a' : A' ⟶ A} {b' : B' ⟶ B}
    (n₁ : a ≫ d' = d ≫ b) (n₂ : a' ≫ d = d' ≫ b') (c₁ : a ≫ a' = 𝟙 A) (c₂ : b ≫ b' = 𝟙 B)
    (h : IsIso d') : IsIso d := by
  refine ⟨b ≫ inv d' ≫ a', ?_, ?_⟩
  · rw [← Category.assoc, ← n₁, Category.assoc, IsIso.hom_inv_id_assoc, c₁]
  · rw [Category.assoc, Category.assoc, n₂, IsIso.inv_hom_id_assoc, c₂]

/-- **Pullback commutes with the dual of a direct summand.** If the map from the pullback of
the dual to the dual of the pullback is an isomorphism for a complex, it is one for each of
its retracts. -/
theorem bigJFixed_retract_dualPullback {M N : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hN : IsDeligneMumford N) (g : StackInGroupoids.Hom N M) {X V : D[M]} (R : Retract X V)
    (h : IsIso (dualPullback hM hN g V)) : IsIso (dualPullback hM hN g X) := by
  have c₁ : (dmStackDerivedPullback g hM hN).map (complexDualMap R.r) ≫
      (dmStackDerivedPullback g hM hN).map (complexDualMap R.i) = 𝟙 _ := by
    rw [← Functor.map_comp, ← complexDualMap_comp, R.retract, complexDualMap_id, CategoryTheory.Functor.map_id]
  have c₂ : complexDualMap ((dmStackDerivedPullback g hM hN).map R.r) ≫
      complexDualMap ((dmStackDerivedPullback g hM hN).map R.i) = 𝟙 _ := by
    rw [← complexDualMap_comp, ← Functor.map_comp, R.retract, CategoryTheory.Functor.map_id, complexDualMap_id]
  exact bigJFixed_retract_isIso (dualPullback_naturality hM hN g R.r)
    (dualPullback_naturality hM hN g R.i) c₁ c₂ h

end HodgeAtoms.Stack
