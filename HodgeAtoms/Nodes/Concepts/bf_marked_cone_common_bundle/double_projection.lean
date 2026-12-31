module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f
public import Mathlib.Algebra.Homology.Single
public section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A double complex with zero second term is the single complex.
The projection from any double with the same first term factors through this isomorphism. -/
theorem markedDoubleProjection {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    {M N : C} (g : M ⟶ N) (hz : IsZero N) :
    ∃ e : (cochainDoubleFunctor C (-1)).obj (Arrow.mk g) ≅ (HomologicalComplex.single C (ComplexShape.up ℤ) (-1)).obj M,
      ∀ {G : C} {d : M ⟶ G} (s : Arrow.mk d ⟶ Arrow.mk g), s.left = 𝟙 M →
      ∀ π : (cochainDoubleFunctor C (-1)).obj (Arrow.mk d) ⟶
        (HomologicalComplex.single C (ComplexShape.up ℤ) (-1)).obj M,
      π.f (-1) = (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom ≫
        (singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv →
      (cochainDoubleFunctor C (-1)).map s ≫ e.hom = π := by
  let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
  let u := (doubleXIso₀ g h).hom
  have hu : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → (double g h).d i (-1) ≫ u = 0 := by
    intro i hi
    change i + 1 = -1 at hi
    exact (isZero_double_X g h i (by omega) (by omega)).eq_of_src _ _
  let p := mkHomToSingle u hu
  have hp : p.f (-1) = u ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv :=
    mkHomToSingle_f u hu
  have hcomp : ∀ i, IsIso (p.f i) := by
    intro i
    by_cases hi : i = -1
    · subst i
      rw [hp]
      dsimp only [u]
      infer_instance
    have hz' : IsZero ((double g h).X i) := by
      by_cases hi' : i = 0
      · subst i
        exact hz.of_iso (doubleXIso₁ g h (by decide))
      exact isZero_double_X g h i hi hi'
    exact hz'.isIso (isZero_single_obj_X (ComplexShape.up ℤ) (-1) M i hi) _
  have : IsIso p := HomologicalComplex.Hom.isIso_of_components p
  refine ⟨asIso p, ?_⟩
  intro G d s hs π hπ
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = -1
  · subst i
    change ((cochainDoubleFunctor C (-1)).map s).f (-1) ≫ p.f (-1) = π.f (-1)
    rw [cochainDoubleFunctor_map_f0_mk, hs, hp, hπ]
    simp only [u, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc]
  exact (isZero_single_obj_X (ComplexShape.up ℤ) (-1) M i hi).eq_of_tgt _ _

end HodgeAtoms.Stack
