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

/-- The comparison for a two-term complex preserves its projection. -/
theorem conormalProjection_mapCochain (F : A ⥤ B) [F.Additive]
    {M G : A} (d : M ⟶ G) :
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    let K := (cochainDoubleFunctor A (-1)).obj (Arrow.mk d)
    let K' := (cochainDoubleFunctor B (-1)).obj (Arrow.mk (F.map d))
    let D := (cochainDoubleFunctor_mapComplex F (-1)).choose.inv.app (Arrow.mk d)
    ∀
      (p : K ⟶ (CochainComplex.singleFunctor A (-1)).obj M)
      (p' : K' ⟶ (CochainComplex.singleFunctor B (-1)).obj (F.obj M)),
      p.f (-1) = (doubleXIso₀ d h).hom ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv →
      p'.f (-1) = (doubleXIso₀ (F.map d) h).hom ≫
        (singleObjXSelf (ComplexShape.up ℤ) (-1) (F.obj M)).inv →
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map p ≫
          (singleMapHomologicalComplex F (ComplexShape.up ℤ) (-1)).hom.app M =
        D ≫ p' := by
  refine fun p p' hp hp' => ?_
  rw [← cancel_epi ((cochainDoubleFunctor_mapComplex F (-1)).choose.hom.app (Arrow.mk d)),
    Iso.hom_inv_id_app_assoc]
  refine to_single_hom_ext ?_
  have hm := ((cochainDoubleFunctor_mapComplex F (-1)).choose_spec (Arrow.mk d)).1
  rw [comp_f, comp_f, singleMapHomologicalComplex_hom_app_self, hp', hm]
  dsimp only [Functor.mapHomologicalComplex_map_f]
  rw [hp]
  have key : ∀ {X Y Z : A} {P Q : B} (a : P ⟶ F.obj Y) (e : X ≅ Y) (t : Z ≅ Y)
      (b : F.obj Y ⟶ Q),
      (a ≫ F.map e.inv) ≫ F.map (e.hom ≫ t.inv) ≫ F.map t.hom ≫ b = a ≫ b := by
    intro X Y Z P Q a e t b
    rw [Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    simp
  exact key _ _ _ _

end HodgeAtoms.Stack
