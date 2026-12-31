module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.derived_counit.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
public section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms.Stack

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

variable [HasDerivedCategory C] [HasDerivedCategory D]

set_option backward.isDefEq.respectTransparency false in
/-- Checking transport of maps into the two complexes with zero ambient
term reduces to checking transport after the intrinsic projections. -/
theorem markedProjectedSquare (F : C ⥤ D) [F.Additive]
    (L : DerivedCategory C ⥤ DerivedCategory D)
    (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    {M P : C} {N Q : D}
    (d : M ⟶ P) (g : N ⟶ Q) (hp : IsZero P) (hq : IsZero Q) (e : F.obj M ⟶ N)
    (q : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((cochainDoubleFunctor C (-1)).obj (Arrow.mk d)) ⟶
          (cochainDoubleFunctor D (-1)).obj (Arrow.mk g)) :
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    q.f (-1) ≫ (doubleXIso₀ g h).hom = F.map (doubleXIso₀ d h).hom ≫ e →
    ∀ {Y : DerivedCategory C} {Y' : DerivedCategory D}
      (y : Y ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor C (-1)).obj (Arrow.mk d)))
      (y' : Y' ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor D (-1)).obj (Arrow.mk g)))
      (b : L.obj Y ⟶ Y')
      (t : Y ⟶ (DerivedCategory.singleFunctor C (-1)).obj M)
      (t' : Y' ⟶ (DerivedCategory.singleFunctor D (-1)).obj N),
      y ≫ DerivedCategory.Q.map (markedDoubleProjection d hp).choose.hom = t →
      y' ≫ DerivedCategory.Q.map (markedDoubleProjection g hq).choose.hom = t' →
      L.map t ≫ derivedSingleCochainComparison F L α (-1) M ≫
        (DerivedCategory.singleFunctor D (-1)).map e = b ≫ t' →
      L.map y ≫ α.app ((cochainDoubleFunctor C (-1)).obj (Arrow.mk d)) ≫
        DerivedCategory.Q.map q = b ≫ y' := by
  intro h he Y Y' y y' b t t' ht ht' hs
  have hc := markedDerivedCounitProjection F L α d g hp hq e q he
  apply (cancel_mono (DerivedCategory.Q.map (markedDoubleProjection g hq).choose.hom)).mp
  rw [Category.assoc, Category.assoc, hc, ← L.map_comp_assoc, ht,
    Category.assoc b, ht', hs]

end HodgeAtoms.Stack
