module

public import TauCeti.Algebra.Homology.HomologicalComplex.Double
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import StacksFrontier.Cotangent.TensorProductTorIndependent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_cotangent_base_change_chain_iso

public section
namespace HodgeAtoms
open CategoryTheory CategoryTheory.Limits HomologicalComplex
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "rel" => (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)

/-- Complementary chain maps from two doubles induce complementary maps in each degree. -/
theorem bigJFixed_test_components {C : Type*} [Category* C] [Abelian C]
    {A B F G : C} {d : A ⟶ B} {e : F ⟶ G} {K : CochainComplex C ℤ}
    (a : double d rel ⟶ K) (b : double e rel ⟶ K) (hab : IsIso (biprod.desc a b))
    (hK : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (K.X n)) :
    ∃ (w : double (K.d (-1) 0) rel ≅ K)
      (i : A ⟶ K.X (-1)) (j : F ⟶ K.X (-1)) (k : B ⟶ K.X 0) (l : G ⟶ K.X 0)
      (hi : i ≫ K.d (-1) 0 = d ≫ k) (hj : j ≫ K.d (-1) 0 = e ≫ l),
      IsIso (biprod.desc i j) ∧ IsIso (biprod.desc k l) ∧
      doubleMap rel (by decide) i k hi ≫ w.hom = a ∧
      doubleMap rel (by decide) j l hj ≫ w.hom = b := by
  obtain ⟨w,hw,hw'⟩ := exists_iso_double_of_components (K.d (-1) 0) rel hK
    (Iso.refl _) (Iso.refl _) (by simp)
  simp only [Iso.refl_hom, Category.id_comp] at hw hw'
  have lift {U V : C} {f : U ⟶ V} (c : double f rel ⟶ K) :
      ∃ h : (doubleXIso₀ f rel).inv ≫ c.f (-1) ≫ K.d (-1) 0 =
          f ≫ (doubleXIso₁ f rel (by decide)).inv ≫ c.f 0,
        doubleMap rel (by decide) ((doubleXIso₀ f rel).inv ≫ c.f (-1))
          ((doubleXIso₁ f rel (by decide)).inv ≫ c.f 0)
          (by rw [Category.assoc]; exact h) ≫ w.inv = c := by
    have h := c.comm (-1) 0
    rw [double_d _ _ (by decide)] at h
    refine ⟨by rw [h]; simp, ?_⟩
    apply (cancel_mono w.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply HomologicalComplex.hom_ext
    intro n
    by_cases h₁ : n = -1
    · subst n
      simp only [doubleMap_f₀, comp_f, hw, Category.assoc, Iso.hom_inv_id_assoc]
    by_cases h₀ : n = 0
    · subst n
      simp only [doubleMap_f₁, comp_f, hw', Category.assoc, Iso.hom_inv_id_assoc]
    exact (isZero_double_X f rel n h₁ h₀).eq_of_src _ _
  obtain ⟨ha,ha'⟩ := lift a
  obtain ⟨hb,hb'⟩ := lift b
  have evalIso (n : ℤ) : IsIso (biprod.desc (a.f n) (b.f n)) :=
    Stacks.CommAlgCat.isIso_biprod_desc_map_of_isIso (eval C (ComplexShape.up ℤ) n)
      a b (by infer_instance)
  refine ⟨w.symm,_,_,_,_,?_,?_,?_,?_,ha',hb'⟩
  · rw [Category.assoc]; exact ha
  · rw [Category.assoc]; exact hb
  · exact Stacks.CommAlgCat.isIso_biprod_desc_iso_comp (doubleXIso₀ d rel).symm
      (doubleXIso₀ e rel).symm _ _ (evalIso (-1))
  · exact Stacks.CommAlgCat.isIso_biprod_desc_iso_comp (doubleXIso₁ d rel (by decide)).symm
      (doubleXIso₁ e rel (by decide)).symm _ _ (evalIso 0)

end HodgeAtoms
