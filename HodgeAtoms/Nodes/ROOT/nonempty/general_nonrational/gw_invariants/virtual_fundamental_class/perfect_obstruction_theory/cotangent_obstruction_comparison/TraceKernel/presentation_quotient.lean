module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Deformation.AlgebraExtension.ExtClass
public import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonChangeOfBase
public import StacksFrontier.CategoryTheory.Sites.Modules.NaiveCotangentSquareZeroBaseChange

public section

open CategoryTheory Limits HomologicalComplex Opposite
open Stacks.SheafOfModules Stacks.Sites.FreeAlgebra Stacks.Sites.Conormal
open Stacks.AlgebraicGeometry.SheafOfModules (moduleOfDifferentialsOfSite universalDerivationOfSite)
open Stacks.CategoryTheory.Sheaf (canonicalTensorDifferentialSections)

namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- The quotient of the two-term complex of any presentation is induced
from the canonical naive complex, and takes a pure differential to the
universal differential of its reduction. -/
theorem traceKernel_presentation_quotient
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J CommRingCat.{u}]
    {A B : Sheaf J CommRingCat.{u}} (a : A ⟶ B)
    {E : CategoryTheory.Functor Cᵒᵖ (Type u)} (α : E ⟶ underlyingPresheaf J B)
    [Presheaf.IsLocallySurjective J (presentation J A B a E α).hom] :
    let T := presentationConormalSequence.{u,u,u,u} J A B a E α
    let L := naiveCotangentComplex.{u,u,u,u} J A B a
    let F := single (SheafOfModules.{u} (Tensor.ringSheaf B)) (ComplexShape.up ℤ) 0
    let π := mkHomFromDouble (f := T.f) (hi₀₁ := Stacks.ComplexShape.upIntRelNegOneZero)
      (by decide : (-1 : ℤ) ≠ 0)
      (0 : T.X₁ ⟶ (F.obj T.X₃).X (-1))
      (T.g ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 T.X₃).inv)
      (by rw [zero_comp, ← Category.assoc, T.zero, zero_comp])
      (fun k _ => by rw [single_obj_d, comp_zero])
    ∃ (e : T.X₃ ≅ moduleOfDifferentialsOfSite.{u,u,u,u} A B a) (q : L ⟶ F.obj T.X₃),
      naiveCotangentComplexComparison.{u,u,u,u} J A B a E α ≫ q = π ∧
      (∀ (U : Cᵒᵖ) (x : (freeAlgebraSheaf J A E).obj.obj U),
        e.hom.val.app U (T.g.val.app U
          (tensorDifferential.{u,u,u,u} J A _ B (freeAlgebraSheafCoefficientMap J A E)
            (presentation J A B a E α) U x)) =
          (universalDerivationOfSite.{u,u,u,u} A B a).d ((presentation J A B a E α).hom.app U x)) ∧
      ∀ (U : Cᵒᵖ) (x : (freeAlgebraSheaf J A (underlyingPresheaf J B)).obj.obj U),
        (eqToHom (naiveCotangentComplex_X_zero.{u,u,u,u} J A B a).symm ≫ q.f 0 ≫
          (singleObjXSelf (ComplexShape.up ℤ) 0 T.X₃).hom ≫ e.hom).val.app U
          (canonicalTensorDifferentialSections.{u,u,u} J a U x) =
          (universalDerivationOfSite.{u,u,u,u} A B a).d
            ((canonicalPresentation J A B a).hom.app U x) := by
  intro T L F π
  let D := underlyingPresheaf J B
  let R := canonicalConormalSequence.{u,u,u,u} J A B a
  have hD : Presheaf.IsLocallySurjective J (presentation J A B a D (𝟙 _)).hom :=
    (Presheaf.isLocallySurjective_iff_whisker_forget J _).mpr
      (canonicalPresentation_isLocallySurjective J A B a)
  obtain ⟨e, he⟩ := exists_iso_moduleOfDifferentialsOfSite.{u,u,u,u} J A
    (freeAlgebraSheaf J A E) B (freeAlgebraSheafCoefficientMap J A E)
    (presentation J A B a E α) a (freeAlgebraSheafCoefficientMap_comp_desc J A B E a α)
  obtain ⟨v, hv⟩ := exists_iso_moduleOfDifferentialsOfSite.{u,u,u,u} J A
    (freeAlgebraSheaf J A D) B (freeAlgebraSheafCoefficientMap J A D)
    (presentation J A B a D (𝟙 _)) a (freeAlgebraSheafCoefficientMap_comp_desc J A B D a (𝟙 _))
  have hm : comparisonTensorMap J a α ≫ R.g ≫ v.hom = T.g ≫ e.hom :=
    tensorSheafMapOfFac_comp_g_comp.{u,u,u,u} J A B
      (freeAlgebraSheaf J A E) (freeAlgebraSheaf J A D)
      (freeAlgebraSheafCoefficientMap J A E) (freeAlgebraSheafCoefficientMap J A D)
      (presentation J A B a E α) (presentation J A B a D (𝟙 _))
      (freeAlgebraMap J A E D α)
      (freeAlgebraMap_comp_presentation J A E D α B a α (𝟙 _) (Category.comp_id α))
      (freeAlgebraSheafCoefficientMap_comp_freeAlgebraMap J A E D α)
      a e.hom he v.hom hv
  let q : L ⟶ F.obj T.X₃ := mkHomFromDouble (f := R.f)
    (hi₀₁ := Stacks.ComplexShape.upIntRelNegOneZero) (by decide : (-1 : ℤ) ≠ 0)
    (0 : R.X₁ ⟶ (F.obj T.X₃).X (-1))
    (R.g ≫ v.hom ≫ e.inv ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 T.X₃).inv)
    (by rw [zero_comp, ← Category.assoc, R.zero, zero_comp])
    (fun k _ => by rw [single_obj_d, comp_zero])
  have hq : q.f 0 = eqToHom (naiveCotangentComplex_X_zero.{u,u,u,u} J A B a) ≫
      R.g ≫ v.hom ≫ e.inv ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 T.X₃).inv :=
    mkHomFromDouble_f₁ _ _ _ _ _ _
  refine ⟨e, q, ?_, ?_, ?_⟩
  · apply to_single_hom_ext
    rw [comp_f, hq, naiveCotangentComplexComparison_f_zero]
    have hp : π.f 0 = eqToHom (presentationNaiveCotangentComplex_X_zero.{u,u,u,u} J A B a E α) ≫
        T.g ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 T.X₃).inv :=
      mkHomFromDouble_f₁ _ _ _ _ _ _
    rw [hp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc R.g, ← Category.assoc (comparisonTensorMap J a α), hm]
    simp
  · intro U x
    exact (congrArg (fun z => e.hom.val.app U z)
      (conormalSequence_g_differential.{u,u,u,u} J A _ B (freeAlgebraSheafCoefficientMap J A E)
        (presentation J A B a E α) U x)).trans (he U x)
  · intro U x
    rw [hq]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact (congrArg (fun z => v.hom.val.app U z)
      (conormalSequence_g_differential.{u,u,u,u} J A _ B _ (presentation J A B a D (𝟙 _)) U x)).trans
      (hv U x)

end HodgeAtoms.Stack
