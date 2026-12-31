module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.evaluation_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback_cochain_dual_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso

/-! # The realization of the derived dual of a complex of vector bundles is invertible -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Limits (IsZero)
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms.Stack

universe w

/-- Two isomorphisms followed by the dual of an isomorphism compose to an isomorphism. -/
private theorem isIso_comp_comp_pre {A : Type*} [Category* A] [MonoidalCategory A]
    [MonoidalClosed A] {M N X Y : A} (a : M ⟶ N) (e : N ⟶ (ihom Y).obj (𝟙_ A)) (q : X ⟶ Y)
    (ha : IsIso a) (he : IsIso e) (hq : IsIso q) : IsIso (a ≫ e ≫ (pre q).app (𝟙_ A)) := by
  have hp : IsIso ((pre q).app (𝟙_ A)) := by
    refine ⟨(pre (inv q)).app (𝟙_ A), ?_, ?_⟩
    · rw [← NatTrans.comp_app, ← pre_map, IsIso.inv_hom_id, pre_id, NatTrans.id_app]
    · rw [← NatTrans.comp_app, ← pre_map, IsIso.hom_inv_id, pre_id, NatTrans.id_app]
  infer_instance

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (g : RingedToposMorphism R S)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- Let `P` be a bounded complex of finite locally free modules whose pulled back terms are finite
locally free. Then the map from the pullback of the signed dual of `P` to the derived dual of the
derived pullback of `P` is an isomorphism. -/
theorem pullbackDualRealization_isIso [(modulePullback R S g).Additive]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (hP : ∀ i, (i < a ∨ b < i) → IsZero (P.X i))
    (hfree : ∀ i, a ≤ i → i ≤ b → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (P.X i))
    (hfree' : ∀ i, a ≤ i → i ≤ b → SheafOfModules.isFiniteLocallyFree (ringCatSheaf S)
      ((modulePullback R S g).obj (P.X i))) :
    IsIso (pullbackDualRealization R S g P) := by
  let _ := derived_monoidal_structure S
  let _ := (derivedSheafMonoidalClosed S).some
  have h₁ := pullbackCochainDualComparison_isIso R S g P a b hP hfree
  have h₂ := isDerivedCochainDualEvaluation_isIso S
    (((modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) a b
    (fun i hi => (modulePullback R S g).map_isZero (hP i hi)) hfree' _
    (isDerivedCochainDualEvaluation_derivedDualEvaluation S _)
  have h₃ := boundedFiniteLocallyFreeCochainComparisonIso R S g P a b hP hfree
  rw [pullbackDualRealization_eq]
  exact isIso_comp_comp_pre _ _ _ inferInstance h₂ h₃

end HodgeAtoms.Stack
