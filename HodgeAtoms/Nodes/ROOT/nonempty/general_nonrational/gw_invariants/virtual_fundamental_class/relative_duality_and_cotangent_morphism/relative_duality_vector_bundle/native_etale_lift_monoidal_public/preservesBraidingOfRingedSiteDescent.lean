module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import StacksFrontier.CategoryTheory.Monoidal.BraidedFunctorTransport
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.ringedSiteQuotientBraided
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.ringedSiteQuotientBraided.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.preservesBraidingOfTensoratorDescent

public noncomputable section
open CategoryTheory MonoidalCategory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms
/-- Descend the composite with the quotient of flat complexes on a ringed site. -/
theorem preservesBraidingOfRingedSiteDescent.{u,w,v₁,v₂,u₁,u₂}
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] [lm : L.Monoidal]
    [W.ContainsIdentities]
    {I : Type u} [SmallCategory I] {J : GrothendieckTopology I}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (O : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf O))] :
    let A := SheafOfModules.{u} (ringCatSheaf O)
    letI : HasCoproducts.{0} A := inferInstance
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive O
    letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure O
    letI : SymmetricCategory (DerivedCategory A) := derived_symmetric_monoidal_tensor O
    letI : MonoidalCategory (CochainComplex A ℤ) := (SchemeFlatCochain.sourceData O).monoidal
    letI : SymmetricCategory (CochainComplex A ℤ) := TauCeti.koszulSymmetricCategory A
    let P : ObjectProperty (CochainComplex A ℤ) := fun K =>
      CochainComplex.IsKFlat K ∧ ∀ n, _root_.Flat.{u} O (K.X n)
    letI : P.IsMonoidal := flat_kflat_monoidal_closure O
    letI : (P.ι ⋙ DerivedCategory.Q (C := A)).Monoidal := SchemeFlatCochain.quotientMonoidal O
    let R := P.ι ⋙ DerivedCategory.Q (C := A)
    ∀ (F : D ⥤ DerivedCategory A) (S : C ⥤ P.FullSubcategory) [sm : S.Monoidal]
      [Localization.Lifting L W (S ⋙ R) F] (m : F.Monoidal),
    (∀ X Y, @Functor.LaxMonoidal.μ _ _ _ _ _ _ F m.toLaxMonoidal (L.obj X) (L.obj Y) =
      ((Localization.Lifting.iso L W (S ⋙ R) F).hom.app X ⊗ₘ
        (Localization.Lifting.iso L W (S ⋙ R) F).hom.app Y) ≫
      Functor.LaxMonoidal.μ (S ⋙ R) X Y ≫ (Localization.Lifting.iso L W (S ⋙ R) F).inv.app (X ⊗ Y) ≫
        F.map (Functor.OplaxMonoidal.δ L X Y)) →
    (∀ X Y, PreservesBraidingAt L lm X Y) →
    (∀ X Y, PreservesBraidingAt S sm X Y) →
    ∀ X Y, PreservesBraidingAt F m X Y := by
  intro A P R F S sm lift m h hL hS
  letI : HasCoproducts.{0} A := inferInstance
  letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive O
  letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure O
  letI : SymmetricCategory (DerivedCategory A) := derived_symmetric_monoidal_tensor O
  letI : MonoidalCategory (CochainComplex A ℤ) := (SchemeFlatCochain.sourceData O).monoidal
  letI : SymmetricCategory (CochainComplex A ℤ) := TauCeti.koszulSymmetricCategory A
  letI : P.IsMonoidal := flat_kflat_monoidal_closure O
  letI : R.Monoidal := SchemeFlatCochain.quotientMonoidal O
  exact preservesBraidingOfTensoratorDescent L W F S R m h hL hS
    (ringedSiteQuotient_preservesBraiding.{u,w} O)

end HodgeAtoms
