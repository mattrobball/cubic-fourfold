module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_cochain_dual_exact_pairing.evaluation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
import TauCeti.Algebra.Homology.Bifunctor.Basic

/-! # The evaluation map to the derived dual of a complex of vector bundles is invertible -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Limits (IsZero)
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms.Stack

universe u w

/-- Let `c₁` and `c₂` be two closed structures on a monoidal category and `X` an object. If an object
`D` is identified with the dual of `X` for `c₁`, then a map from `D` to the dual of `X` for `c₂` which
has the same pairing with `X` is an isomorphism. -/
private theorem isIso_of_pairing_eq {T : Type*} [Category* T] [MonoidalCategory T]
    (c₁ c₂ : MonoidalClosed T) {X D : T} (i : (letI := c₁; (ihom X).obj (𝟙_ T)) ≅ D)
    (e : D ⟶ (letI := c₂; (ihom X).obj (𝟙_ T)))
    (h : X ◁ i.inv ≫ (letI := c₁; (ihom.ev X).app (𝟙_ T)) = (letI := c₂; uncurry e)) :
    IsIso e := by
  let adj₁ := letI := c₁; ihom.adjunction X
  let adj₂ := letI := c₂; ihom.adjunction X
  have he : e = i.inv ≫ (adj₁.rightAdjointUniq adj₂).hom.app (𝟙_ T) := by
    let _ := c₂
    apply uncurry_injective
    rw [← h, uncurry_natural_left, uncurry_eq]
    exact congrArg (fun u => X ◁ i.inv ≫ u)
      (adj₁.rightAdjointUniq_hom_app_counit adj₂ (𝟙_ T)).symm
  rw [he]
  infer_instance

/-- Composing with the tensor product of the images of two identities changes nothing. -/
private theorem map_id_tensorHom_comp {A B : Type*} [Category* A] [Category* B]
    [MonoidalCategory B] (F : A ⥤ B) (X Y : A) {Z : B} (v : F.obj X ⊗ F.obj Y ⟶ Z) :
    (F.map (𝟙 X) ⊗ₘ F.map (𝟙 Y)) ≫ v = v := by
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, id_tensorHom_id,
    Category.id_comp]

/-- For a bounded complex of finite locally free modules, the evaluation map from the signed dual to
the derived dual is an isomorphism. -/
theorem isDerivedCochainDualEvaluation_isIso {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (hP : ∀ i, (i < a ∨ b < i) → IsZero (P.X i))
    (hfree : ∀ i, a ≤ i → i ≤ b → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (P.X i)) :
    letI := derived_monoidal_structure R
    letI := (derivedSheafMonoidalClosed R).some
    let Q := DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf R))
    ∀ (e : Q.obj ((sheafCochainDual R).obj (op P)) ⟶ (ihom (Q.obj P)).obj (𝟙_ _)),
      isDerivedCochainDualEvaluation R P e → IsIso e := by
  intro Q e he
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let _ := derived_monoidal_structure R
  let _ := (derivedSheafMonoidalClosed R).some
  let _ : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  let D := (sheafCochainDual R).obj (op P)
  obtain ⟨-, hK, hD⟩ := boundedFiniteLocallyFree_dual_flat R P a b hP hfree
  obtain ⟨ev, hev⟩ := boundedCochainDual_evaluationMap R P
  have h₁ := isDerivedCochainDualEvaluation_pairing R P e he P D hK hD (𝟙 P) (𝟙 D) ev
    (fun i => (hev i).trans (congrArg (fun t => ((-1 : ℤ) ^ i.natAbs) • t)
      (ihom_ev_eqToHom (congrArg P.X (Int.neg_neg i)) _).symm))
  have h₂ := derivedSheafDual_of_bounded_finite_locally_free_evaluation R P a b hP hfree ev hev hK hD
  have h₃ : HomologicalComplex.tensorHom (𝟙 P) (𝟙 D) ≫ ev = ev :=
    (congrArg (fun t => t ≫ ev) (HomologicalComplex.mapBifunctorMap_id (F := curriedTensor A)
      (c := ComplexShape.up ℤ) P D)).trans (Category.id_comp ev)
  have h₄ := map_id_tensorHom_comp Q P D (uncurry e)
  exact isIso_of_pairing_eq (derivedSheafMonoidalClosedData R) (derivedSheafMonoidalClosed R).some
    (derivedSheafDual_of_bounded_finite_locally_free R P a b hP hfree) e
    (h₂.trans (.trans (congrArg (fun t => _ ≫ Q.map t ≫ _) h₃.symm) (h₁.symm.trans h₄)))

end HodgeAtoms.Stack
