module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_comparison

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.api
public import StacksFrontier.Cotangent.PolynomialAlgebraSiteNaiveComparison

public section

open CategoryTheory HomologicalComplex Stacks.CochainComplex

namespace HodgeAtoms.Stack

universe u v w u' v'

local notation "hrel" => Stacks.ComplexShape.upIntRelNegOneZero

/-- Two representatives of one arrow into a shifted module differ by a homotopy. -/
theorem RepresentsInDegree.difference
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{v} C]
    {C' : Type u'} [Category.{v'} C'] [Abelian C'] [HasDerivedCategory.{w} C']
    {F : C' ⥤ C} [F.Additive] {D : DerivedCategory C' ⥤ DerivedCategory C}
    {α : DerivedCategory.Q ⋙ D ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    {A B : C'} (δ : A ⟶ B) {M : C}
    {φ : D.obj (DerivedCategory.Q.obj (double δ hrel)) ⟶ (DerivedCategory.singleFunctor C (-1)).obj M}
    (hα : IsIso (α.app (double δ hrel)))
    (u v : F.obj A ⟶ M)
    (hu : RepresentsInDegree F D α (-1) (double δ hrel) M φ (F.map (doubleXIso₀ δ hrel).hom ≫ u))
    (hv : RepresentsInDegree F D α (-1) (double δ hrel) M φ (F.map (doubleXIso₀ δ hrel).hom ≫ v)) :
    ∃ k : F.obj B ⟶ M, u - v = F.map δ ≫ k := by
  have proj (f : F.obj A ⟶ M)
      (hf : RepresentsInDegree F D α (-1) (double δ hrel) M φ (F.map (doubleXIso₀ δ hrel).hom ≫ f)) :
      DerivedCategory.Q.map (doubleToMapDouble δ F) ≫ inv (α.app (double δ hrel)) ≫ φ =
        DerivedCategory.Q.map (doubleToSingleNegOne (F.map δ) f) ≫
        (DerivedCategory.singleFunctorIsoCompQ C (-1)).inv.app M := by
    obtain ⟨Γ, hΓ, he⟩ := (representsInDegree_iff _ _ _ _ _ _ _ _).mp hf
    have hk : doubleToMapDouble δ F ≫ Γ = doubleToSingleNegOne (F.map δ) f := by
      apply to_single_hom_ext
      rw [comp_f, doubleToMapDouble, mkHomFromDouble_f₀]
      apply (cancel_mono (singleObjXSelf (ComplexShape.up ℤ) (-1) M).hom).mp
      rw [Category.assoc, Category.assoc, ← he, ← Category.assoc (F.map _), ← F.map_comp, Iso.inv_hom_id]
      simp [doubleToSingleNegOne]
    rw [hΓ, ← hk, Functor.map_comp]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  have eq := (cancel_mono _).mp ((proj u hu).symm.trans (proj v hv))
  have sub : doubleToSingleNegOne (F.map δ) (u - v) =
      doubleToSingleNegOne (F.map δ) u - doubleToSingleNegOne (F.map δ) v := by
    apply to_single_hom_ext
    simp [doubleToSingleNegOne, Preadditive.comp_sub, Preadditive.sub_comp]
  obtain ⟨k, h, _⟩ := regularSpecialization_strictComparison (F.map δ) (𝟙 M) 0 (u - v)
    (by rw [sub, Functor.map_sub, eq, sub_self, Limits.zero_comp])
  exact ⟨k, by simpa using h⟩

end HodgeAtoms.Stack
