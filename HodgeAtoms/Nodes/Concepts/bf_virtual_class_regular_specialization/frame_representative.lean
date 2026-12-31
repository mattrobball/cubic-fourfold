module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.api
public import StacksFrontier.Cotangent.PolynomialAlgebraSiteNaiveComparison

public section

open CategoryTheory HomologicalComplex Stacks.CochainComplex

namespace HodgeAtoms.Stack

universe u v w u' v'

local notation "hrel" => Stacks.ComplexShape.upIntRelNegOneZero

/-- A conormal frame on a chart specifies the negative component of a
strict obstruction comparison after termwise pullback. -/
theorem regularSpecialization_frameRepresentative
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{v} C]
    {C' : Type u'} [Category.{v'} C'] [Abelian C'] [HasDerivedCategory.{w} C']
    {F : C' ⥤ C} [F.Additive] {D : DerivedCategory C' ⥤ DerivedCategory C}
    {α : DerivedCategory.Q ⋙ D ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    {A B : C'} (δ : A ⟶ B) {M N : C} (d : M ⟶ N)
    {L P U I : DerivedCategory C} {e : L ≅ U} {a : P ⟶ U} {i : U ⟶ I}
    {s : P ≅ (DerivedCategory.singleFunctor C 0).obj N}
    {t : (DerivedCategory.TStructure.t.truncGE (-1)).obj I ≅
      ((DerivedCategory.singleFunctor C 0).obj M)⟦(1 : ℤ)⟧}
    {μ : L ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor C (-1)).obj (Arrow.mk d))}
    (h : isConormalTransitivityComparison d e a i s t μ)
    (φ : D.obj (DerivedCategory.Q.obj (double δ hrel)) ⟶ L)
    (hα : IsIso (α.app (double δ hrel)))
    (h₀ : IsIso ((DerivedCategory.homologyFunctor C 0).map φ))
    (h₁ : Epi ((DerivedCategory.homologyFunctor C (-1)).map φ))
    (u : F.obj A ⟶ M)
    (hu : RepresentsInDegree F D α (-1) (double δ hrel) M
      (φ ≫ e.hom ≫ i ≫ conormalTruncationMap t)
      (F.map (doubleXIso₀ δ hrel).hom ≫ u)) :
    ∃ (v : F.obj B ⟶ N) (w : u ≫ d = F.map δ ≫ v),
      let f := doubleMap hrel (by decide) u v w
      DerivedCategory.Q.map f = DerivedCategory.Q.map (doubleToMapDouble δ F) ≫
        inv (α.app (double δ hrel)) ≫ φ ≫ μ ∧
      IsIso (homologyMap f 0) ∧ Epi (homologyMap f (-1)) := by
  obtain ⟨Γ, hΓ, he⟩ := (representsInDegree_iff _ _ _ _ _ _ _ _).mp hu
  have hk : doubleToMapDouble δ F ≫ Γ = doubleToSingleNegOne (F.map δ) u := by
    apply to_single_hom_ext
    rw [comp_f, doubleToMapDouble, mkHomFromDouble_f₀]
    apply (cancel_mono (singleObjXSelf (ComplexShape.up ℤ) (-1) M).hom).mp
    rw [Category.assoc, Category.assoc, ← he, ← Category.assoc (F.map _), ← F.map_comp, Iso.inv_hom_id]
    simp [doubleToSingleNegOne]
  let j := DerivedCategory.Q.map (doubleToMapDouble δ F) ≫ inv (α.app (double δ hrel))
  have hj : IsIso j := by unfold j; infer_instance
  have hproj : (j ≫ φ) ≫ e.hom ≫ i ≫ conormalTruncationMap t =
      DerivedCategory.Q.map (doubleToSingleNegOne (F.map δ) u) ≫
        (DerivedCategory.singleFunctorIsoCompQ C (-1)).inv.app M := by
    rw [Category.assoc, hΓ, ← hk, Functor.map_comp]
    unfold j
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  obtain ⟨v, w, hw, h₀', h₁'⟩ := regularSpecialization_strictFrame (F.map δ) d h (j ≫ φ)
    (by rw [Functor.map_comp]; infer_instance) (by rw [Functor.map_comp]; infer_instance) u hproj
  exact ⟨v, w, by simpa only [j, Category.assoc] using hw, h₀', h₁'⟩

end HodgeAtoms.Stack
