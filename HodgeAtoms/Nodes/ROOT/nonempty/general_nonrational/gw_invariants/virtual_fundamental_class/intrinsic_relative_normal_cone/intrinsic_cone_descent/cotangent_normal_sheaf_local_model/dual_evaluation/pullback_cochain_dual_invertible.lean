module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback_cochain_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed

/-! # Pullback commutes with the signed dual of a complex of vector bundles -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Limits (IsZero)
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms.Stack

universe w

/-- If the comparison of `X^* ⊗ X` with the endomorphisms of `X` is an isomorphism, then monoidal
functors commute with the dual of `X`. -/
private theorem monoidalInternalDualComparison_isIso_of_dualTensorIhom {A B : Type*} [Category* A]
    [Category* B] [MonoidalCategory A] [MonoidalCategory B] [MonoidalClosed A] [MonoidalClosed B]
    (F : A ⥤ B) [F.Monoidal] (X : A) (h : IsIso (TauCeti.dualTensorIhom X)) :
    IsIso (monoidalInternalDualComparison F X) := by
  have hX : IsIso ((TauCeti.dualTensorIhom X).app X) := inferInstance
  let _ : ExactPairing ((ihom X).obj (𝟙_ A)) X := TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := X)
  exact monoidalInternalDualComparison_isIso F X ((ihom X).obj (𝟙_ A))

/-- A map which corresponds to an isomorphism under two identifications is an isomorphism. -/
private theorem isIso_of_comp_iso {A : Type*} [Category* A] {M N M' N' : A} {f : M ⟶ N}
    {t : N ≅ N'} {s : M ⟶ M'} {c : M' ⟶ N'} (h : f ≫ t.hom = s ≫ c) (hs : IsIso s)
    (hc : IsIso c) : IsIso f := by
  have hf : f = (s ≫ c) ≫ t.inv := by rw [← h, Category.assoc, t.hom_inv_id, Category.comp_id]
  rw [hf]
  infer_instance

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (g : RingedToposMorphism R S)

/-- For a bounded complex of finite locally free modules, the comparison of the pullback of the signed
dual with the signed dual of the pullback is an isomorphism. -/
theorem pullbackCochainDualComparison_isIso [hadd : (modulePullback R S g).Additive]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (hP : ∀ i, (i < a ∨ b < i) → IsZero (P.X i))
    (hfree : ∀ i, a ≤ i → i ≤ b → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (P.X i)) :
    IsIso (pullbackCochainDualComparison R S g P) := by
  let _ : (modulePullback R S g).Monoidal := modulePullbackMonoidal R S g
  have h := (boundedFiniteLocallyFree_dual_flat R P a b hP hfree).1
  have hi : ∀ i, IsIso ((pullbackCochainDualComparison R S g P).f i) := fun i =>
    isIso_of_comp_iso (pullbackCochainDualComparison_f R S g P i)
      ((modulePullback R S g).mapIso (CochainComplex.scaleDifferentialXIso _ _ i)).isIso_hom
      (monoidalInternalDualComparison_isIso_of_dualTensorIhom (modulePullback R S g) (P.X (-i))
        (h (-i)))
  exact HomologicalComplex.Hom.isIso_of_components _

end HodgeAtoms.Stack
