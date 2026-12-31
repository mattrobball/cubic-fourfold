module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.scheme_projection
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms.Stack
universe w

variable {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]
    (F : C ⥤ E) {M G : C} (d : M ⟶ G)

set_option backward.isDefEq.respectTransparency false in
/-- The projection from the mapped double is determined by its degree
minus one component. In particular it is the image of the original projection. -/
theorem markedProjectionUnique [F.PreservesZeroMorphisms]
    (π : (cochainDoubleFunctor C (-1)).obj (Arrow.mk d) ⟶ (CochainComplex.singleFunctor C (-1)).obj M)
    (π' : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((cochainDoubleFunctor C (-1)).obj (Arrow.mk d)) ⟶
        (CochainComplex.singleFunctor E (-1)).obj (F.obj M))
    (h : π.f (-1) = (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom ≫
          (singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv)
    (h' : π'.f (-1) = F.map (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom ≫
          (singleObjXSelf (ComplexShape.up ℤ) (-1) (F.obj M)).inv) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map π ≫
      (singleMapHomologicalComplex F (ComplexShape.up ℤ) (-1)).hom.app M = π' := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n = -1
  · subst n
    change F.map (π.f (-1)) ≫
      ((singleMapHomologicalComplex F (ComplexShape.up ℤ) (-1)).hom.app M).f (-1) = _
    rw [singleMapHomologicalComplex_hom_app_self, h, h', F.map_comp, Category.assoc,
      ← F.map_comp_assoc (singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv, Iso.inv_hom_id, F.map_id, Category.id_comp]
  exact (isZero_single_obj_X (ComplexShape.up ℤ) (-1) (F.obj M) n hn).eq_of_tgt _ _

set_option backward.isDefEq.respectTransparency false in
/-- The normalized projection in the model computes the image of the
projection on the slice, with the usual derived single comparison. -/
theorem markedMappedProjection [HasDerivedCategory.{w} C] [HasDerivedCategory.{w} E]
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (π : (cochainDoubleFunctor C (-1)).obj (Arrow.mk d) ⟶ (CochainComplex.singleFunctor C (-1)).obj M)
    (π' : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((cochainDoubleFunctor C (-1)).obj (Arrow.mk d)) ⟶
        (CochainComplex.singleFunctor E (-1)).obj (F.obj M))
    (h : π.f (-1) = (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom ≫
          (singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv)
    (h' : π'.f (-1) = F.map (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom ≫
          (singleObjXSelf (ComplexShape.up ℤ) (-1) (F.obj M)).inv) :
    F.mapDerivedCategory.map (DerivedCategory.Q.map π ≫
        (DerivedCategory.singleFunctorIsoCompQ C (-1)).inv.app M) ≫
      (F.mapDerivedCategorySingleFunctor (-1)).hom.app M =
    F.mapDerivedCategoryFactors.hom.app _ ≫ DerivedCategory.Q.map π' ≫
      (DerivedCategory.singleFunctorIsoCompQ E (-1)).inv.app (F.obj M) := by
  have hn := F.mapDerivedCategoryFactors.hom.naturality π
  dsimp only [Functor.comp_map] at hn
  rw [← markedProjectionUnique F d π π' h h', DerivedCategory.Q.map_comp,
    F.mapDerivedCategory.map_comp, Functor.mapDerivedCategorySingleFunctor_hom_app]
  have hc := (F.mapDerivedCategory.mapIso ((DerivedCategory.singleFunctorIsoCompQ C (-1)).app M)).inv_hom_id
  change F.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ C (-1)).inv.app M) ≫
    F.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ C (-1)).hom.app M) = 𝟙 _ at hc
  simp only [Category.assoc]
  rw [reassoc_of% hc, reassoc_of% hn]

end HodgeAtoms.Stack
