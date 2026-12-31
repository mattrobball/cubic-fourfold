module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.counit.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
public section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms.Stack

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

variable [HasDerivedCategory C] [HasDerivedCategory D]

set_option backward.isDefEq.respectTransparency false in
/-- Projecting after the comparison on a two-term complex is the
single-complex comparison followed by its degree minus one component.
This also applies to a derived pullback without exactness. -/
theorem markedDerivedCounitProjection (F : C ⥤ D) [F.Additive]
    (L : DerivedCategory C ⥤ DerivedCategory D)
    (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    {M P : C} {N Q : D}
    (d : M ⟶ P) (g : N ⟶ Q) (hp : IsZero P) (hq : IsZero Q) (e : F.obj M ⟶ N)
    (q : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((cochainDoubleFunctor C (-1)).obj (Arrow.mk d)) ⟶
          (cochainDoubleFunctor D (-1)).obj (Arrow.mk g)) :
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    q.f (-1) ≫ (doubleXIso₀ g h).hom = F.map (doubleXIso₀ d h).hom ≫ e →
    α.app ((cochainDoubleFunctor C (-1)).obj (Arrow.mk d)) ≫
      DerivedCategory.Q.map q ≫ DerivedCategory.Q.map (markedDoubleProjection g hq).choose.hom =
    L.map (DerivedCategory.Q.map (markedDoubleProjection d hp).choose.hom) ≫
      derivedSingleCochainComparison F L α (-1) M ≫ (DerivedCategory.singleFunctor D (-1)).map e := by
  intro h he
  have hn := α.naturality (markedDoubleProjection d hp).choose.hom
  dsimp only [CategoryTheory.Functor.comp_map] at hn
  have hc := markedCounitProjection F d g hp hq e q he
  rw [← DerivedCategory.Q.map_comp, hc, DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp,
    derivedSingleCochainComparison_eq_public, Category.assoc, reassoc_of% hn]
  rfl

end HodgeAtoms.Stack
