module
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api

public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open DerivedCategory (Q)
namespace HodgeAtoms.Stack
universe w
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

/-- The comparison for a two-term complex preserves its inclusion. -/
theorem conormalInclusion_mapCochain (F : A ⥤ B) [F.Additive]
    {M G : A} (d : M ⟶ G) :
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    let K := (cochainDoubleFunctor A (-1)).obj (Arrow.mk d)
    let K' := (cochainDoubleFunctor B (-1)).obj (Arrow.mk (F.map d))
    let D := (cochainDoubleFunctor_mapComplex F (-1)).choose.inv.app (Arrow.mk d)
    ∀
      (i : (CochainComplex.singleFunctor A 0).obj G ⟶ K)
      (i' : (CochainComplex.singleFunctor B 0).obj (F.obj G) ⟶ K'),
      i.f 0 = (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom ≫
        (doubleXIso₁ d h (by decide)).inv →
      i'.f 0 = (singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj G)).hom ≫
        (doubleXIso₁ (F.map d) h (by decide)).inv →
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map i ≫ D =
        (singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app G ≫ i' := by
  intro h K K' D i i' hi hi'
  have hD : D = (cochainDoubleFunctor_mapComplex F (-1)).choose.inv.app (Arrow.mk d) := rfl
  rw [hD]
  have hspec :
      ((cochainDoubleFunctor_mapComplex F (-1)).choose.hom.app (Arrow.mk d)).f 0 =
        (doubleXIso₁ (F.map d) h (by decide)).hom ≫
          F.map (doubleXIso₁ d h (by decide)).inv :=
    ((cochainDoubleFunctor_mapComplex F (-1)).choose_spec (Arrow.mk d)).2
  rw [← cancel_epi ((singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app G),
    ← cancel_mono ((cochainDoubleFunctor_mapComplex F (-1)).choose.hom.app (Arrow.mk d))]
  simp only [Category.assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc]
  apply HomologicalComplex.from_single_hom_ext
  simp only [comp_f, Functor.mapHomologicalComplex_map_f,
    singleMapHomologicalComplex_inv_app_self, hi, hi', hspec]
  rw [HomologicalComplex.id_f]
  have eL : (((singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj G)).hom ≫ F.map (singleObjXSelf (ComplexShape.up ℤ) 0 G).inv) ≫ F.map ((singleObjXSelf (ComplexShape.up ℤ) 0 G).hom ≫ (doubleXIso₁ d h (by decide)).inv) ≫ 𝟙 (((cochainDoubleFunctor A (-1) ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (Arrow.mk d)).X 0)) = (singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj G)).hom ≫ F.map (doubleXIso₁ d h (by decide)).inv :=
    (Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun t => (singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj G)).hom ≫ t) (F.map_comp _ _).symm).trans
          (congrArg (fun t => (singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj G)).hom ≫ F.map t) (Iso.inv_hom_id_assoc _ _)))))
  have eR : (((singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj G)).hom ≫ (doubleXIso₁ (F.map d) h (by decide)).inv) ≫ (doubleXIso₁ (F.map d) h (by decide)).hom ≫ F.map (doubleXIso₁ d h (by decide)).inv) = (singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj G)).hom ≫ F.map (doubleXIso₁ d h (by decide)).inv :=
    (Category.assoc _ _ _).trans
      (congrArg (fun t => (singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj G)).hom ≫ t) (Iso.inv_hom_id_assoc _ _))
  exact eL.trans eR.symm

end HodgeAtoms.Stack
