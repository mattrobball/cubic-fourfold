module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.two_term_square

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack.CotangentLocal

/-- Restriction of an arrow followed by passage to a chart commutes with
passage to the chart followed by pullback, provided it does on both terms. -/
theorem twoTerm_chartRestriction {A B C E : Type*}
    [Category* A] [Category* B] [Category* C] [Category* E]
    [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive E]
    [HasZeroObject A] [HasZeroObject B] [HasZeroObject C] [HasZeroObject E]
    {F : A ⥤ B} {T : A ⥤ C} {W : C ⥤ E} {S : B ⥤ E}
    [F.Additive] [T.Additive] [W.Additive] [S.Additive]
    (α : T ⋙ W ⟶ F ⋙ S) (n : ℤ) {a : Arrow A} {b : Arrow B}
    (β : F.mapArrow.obj a ⟶ b)
    (k : W.mapArrow.obj (T.mapArrow.obj a) ⟶ S.mapArrow.obj b)
    (hl : α.app a.left ≫ S.map β.left = k.left)
    (hr : α.app a.right ≫ S.map β.right = k.right) :
    (W.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((cochainDoubleFunctorMapComplexIso T n).inv.app a) ≫
      (cochainDoubleFunctorMapComplexIso W n).inv.app (T.mapArrow.obj a) ≫
      (cochainDoubleFunctor E n).map k =
    (mapCochainSquare α).app ((cochainDoubleFunctor A n).obj a) ≫
      (S.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((cochainDoubleFunctorMapComplexIso F n).inv.app a ≫ (cochainDoubleFunctor B n).map β) ≫
      (cochainDoubleFunctorMapComplexIso S n).inv.app b := by
  have h := cochainDouble_square α n (𝟙 (T.mapArrow.obj a)) β k (𝟙 (S.mapArrow.obj b))
    (by simpa using hl) (by simpa using hr)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc] at h
  apply (cancel_epi ((W.mapHomologicalComplex (ComplexShape.up ℤ)).map
    ((cochainDoubleFunctorMapComplexIso T n).hom.app a))).mp
  rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, reassoc_of% h, Iso.hom_inv_id_app]
  erw [Category.comp_id]

end HodgeAtoms.Stack.CotangentLocal
