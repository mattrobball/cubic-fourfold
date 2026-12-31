module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api

public section
open CategoryTheory HomologicalComplex
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- On a complex concentrated in degree zero, invertible pullback and direct
image comparisons identify the derived unit with the ordinary unit. -/
theorem singleUnitComparison {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive] (ord : F ⊣ G)
    {L : DerivedCategory A ⥤ DerivedCategory B} {R : DerivedCategory B ⥤ DerivedCategory A}
    (adj : L ⊣ R)
    (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (β : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ R)
    (hc : ∀ I : CochainComplex B ℤ,
      L.map (β.app I) ≫ adj.counit.app (DerivedCategory.Q.obj I) =
      α.app ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
        DerivedCategory.Q.map ((ord.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app I))
    (M : A) (ha : IsIso (α.app ((single A (ComplexShape.up ℤ) 0).obj M)))
    (hb : IsIso (β.app ((single B (ComplexShape.up ℤ) 0).obj (F.obj M)))) :
    ∃ ε : R.obj (L.obj ((DerivedCategory.singleFunctor A 0).obj M)) ≅
        (DerivedCategory.singleFunctor A 0).obj (G.obj (F.obj M)),
      adj.unit.app _ ≫ ε.hom = (DerivedCategory.singleFunctor A 0).map (ord.unit.app M) := by
  let o := ord.mapHomologicalComplex (ComplexShape.up ℤ)
  have hsq (X : CochainComplex A ℤ) :
      adj.unit.app (DerivedCategory.Q.obj X) ≫ R.map (α.app X) =
        DerivedCategory.Q.map (o.unit.app X) ≫ β.app _ := by
    refine (adj.homEquiv_unit _ _ (α.app X)).symm.trans ?_
    apply (adj.homEquiv _ _).symm.injective
    erw [Equiv.symm_apply_apply, adj.homEquiv_counit,
      L.map_comp, Category.assoc, hc, ← Category.assoc]
    have hn := α.naturality (o.unit.app X)
    simp only [Functor.comp_map] at hn
    erw [hn, Category.assoc, ← DerivedCategory.Q.map_comp, o.left_triangle_components,
      DerivedCategory.Q.map_id, Category.comp_id]
    rfl
  have hp : IsIso (derivedSingleCochainComparison F L α 0 M) := by
    rw [derivedSingleCochainComparison_eq_public]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ ha (by infer_instance)
  have hd := isIso_derivedSingleDirectImageComparison G R β (F.obj M) hb
  let i := asIso (derivedSingleCochainComparison F L α 0 M)
  let j := asIso (derivedSingleDirectImageComparison G R β (F.obj M))
  refine ⟨R.mapIso i ≪≫ j.symm, ?_⟩
  have e := homEquiv_derivedSingleCochainComparison ord adj α β hsq (𝟙 (F.obj M))
  erw [CategoryTheory.Functor.map_id, Category.comp_id, adj.homEquiv_unit, ord.homEquiv_unit,
    CategoryTheory.Functor.map_id, Category.comp_id] at e
  change _ ≫ R.map i.hom ≫ j.inv = _
  rw [← Category.assoc]
  refine (congrArg (· ≫ j.inv) e).trans ?_
  rw [Category.assoc]
  exact (congrArg (fun t => (DerivedCategory.singleFunctor A 0).map (ord.unit.app M) ≫ t) j.hom_inv_id).trans (Category.comp_id _)

end HodgeAtoms.Stack
