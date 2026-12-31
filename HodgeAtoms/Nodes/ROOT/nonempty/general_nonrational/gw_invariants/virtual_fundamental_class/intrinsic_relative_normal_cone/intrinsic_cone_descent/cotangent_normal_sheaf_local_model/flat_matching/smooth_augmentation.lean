module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api

public section
open CategoryTheory HomologicalComplex DerivedCategory

namespace HodgeAtoms.Stack

/-- The ordinary map adjoint to the degree-zero component of an extended
chain projection agrees with that projection after derived pullback. -/
theorem smoothProjection_augmentation
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    {F : A ⥤ B} [F.Additive] {R : B ⥤ A} (adj : F ⊣ R)
    (L : DerivedCategory A ⥤ DerivedCategory B)
    (α : Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    {K : CochainComplex A ℤ} {Ω : A} {G : B}
    (a : K ⟶ (CochainComplex.singleFunctor A 0).obj Ω)
    (p : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      (CochainComplex.singleFunctor B 0).obj G) (t : Ω ⟶ R.obj G)
    (ht : adj.homEquiv (K.X 0) G (p.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom) =
      a.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom ≫ t) :
    L.map (Q.map a) ≫ derivedSingleCochainComparison F L α 0 Ω ≫
      (singleFunctor B 0).map ((adj.homEquiv Ω G).symm t) = α.app K ≫ Q.map p := by
  let l := (adj.homEquiv Ω G).symm t
  have h₀ : p.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom =
      F.map (a.f 0) ≫ F.map (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom ≫ l := by
    apply (adj.homEquiv (K.X 0) G).injective
    rw [ht, adj.homEquiv_naturality_left, adj.homEquiv_naturality_left]
    simp only [l, Equiv.apply_symm_apply]
  have h : p ≫ 𝟙 _ = (F.mapHomologicalComplex (ComplexShape.up ℤ)).map a ≫
      (F.mapCochainComplexSingleFunctor 0).hom.app Ω ≫ (CochainComplex.singleFunctor B 0).map l := by
    rw [Category.comp_id]
    apply to_single_hom_ext
    simp only [comp_f, Functor.mapCochainComplexSingleFunctor, CochainComplex.singleFunctor,
      singleMapHomologicalComplex_hom_app_self, single_map_f_self, Category.assoc,
      Iso.inv_hom_id_assoc]
    change p.f 0 = F.map (a.f 0) ≫ F.map (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom ≫
      l ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G).inv
    rw [← Category.assoc _ l, ← Category.assoc,
      ← h₀, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have e := derivedSingleCochainComparison_augmentation F L α a (𝟙 _) p l h
  rw [Q.map_id, Category.comp_id] at e
  exact e

end HodgeAtoms.Stack
