module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.Double

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
open scoped ZeroObject
set_option autoImplicit false
set_option quotPrecheck false in
local notation "rel" => (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The two-term complex with zero target is its first term in one degree. -/
theorem isIso_doubleπ₀_of_isZero {U Z : C} (hZ : IsZero Z) (g : U ⟶ Z) :
    IsIso (doubleπ₀ (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) g rel (by decide)) := by
  have : ∀ i, IsIso ((doubleπ₀ (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) g rel (by decide)).f i) := by
    intro i
    by_cases h0 : i = -1
    · subst h0; infer_instance
    · have h1 : IsZero ((double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) g rel).X i) := by
        by_cases h : i = 0
        · subst h; exact hZ.of_iso (doubleXIso₁ g rel (by decide))
        · exact isZero_double_X g rel i h0 h
      exact ⟨0, h1.eq_of_src _ _, (isZero_single_obj_X _ _ _ _ h0).eq_of_src _ _⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The two-term complex of a map extended by zero to a second summand of its source is, in the derived
category, the sum of the two-term complex of the map and that summand in degree minus one. The first
projection is induced by the projection of the source. -/
theorem exists_double_biprod_iso {U V W : C} (d : U ⟶ V) :
    ∃ e : Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (biprod.desc d 0 : U ⊞ W ⟶ V) rel) ≅
        Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d rel) ⊞
          ((singleFunctor C 0).obj W)⟦(1 : ℤ)⟧,
      e.hom ≫ biprod.fst = Q.map (doubleMap rel (by decide) (biprod.fst : U ⊞ W ⟶ U) (𝟙 V)
        (by ext <;> simp)) := by
  let z : W ⟶ (0 : C) := 0
  let f := doubleMap (c := ComplexShape.up ℤ) rel (by decide) (biprod.fst : U ⊞ W ⟶ U) (𝟙 V)
    (show biprod.fst ≫ d = biprod.desc d 0 ≫ 𝟙 V by ext <;> simp)
  let g := doubleMap (c := ComplexShape.up ℤ) rel (by decide) (biprod.snd : U ⊞ W ⟶ W) (0 : V ⟶ (0 : C))
    (show biprod.snd ≫ z = biprod.desc d 0 ≫ 0 by simp [z])
  let a := doubleMap (c := ComplexShape.up ℤ) rel (by decide) (biprod.inl : U ⟶ U ⊞ W) (𝟙 V)
    (show biprod.inl ≫ biprod.desc d 0 = d ≫ 𝟙 V by simp)
  let b := doubleMap (c := ComplexShape.up ℤ) rel (by decide) (biprod.inr : W ⟶ U ⊞ W) (0 : (0 : C) ⟶ V)
    (show biprod.inr ≫ biprod.desc d 0 = z ≫ 0 by simp)
  have haf : a ≫ f = 𝟙 _ := by
    ext <;> simp [a, f]
  have hag : a ≫ g = 0 := by
    ext <;> simp [a, g]
  have hbf : b ≫ f = 0 := by
    ext <;> simp [b, f]
  have hbg : b ≫ g = 𝟙 _ := by
    ext
    · simp [b, g]
    · exact ((isZero_zero C).of_iso (doubleXIso₁ z rel (by decide))).eq_of_src _ _
  have hs : f ≫ a + g ≫ b = 𝟙 _ := by
    ext
    · have h : ∀ {Y : C} (e : Y ≅ U ⊞ W), e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv +
          e.hom ≫ biprod.snd ≫ biprod.inr ≫ e.inv = 𝟙 Y := by
        intro Y e
        rw [← Category.assoc biprod.fst, ← Category.assoc biprod.snd, ← Preadditive.comp_add,
          ← Preadditive.add_comp, biprod.total, Category.id_comp, e.hom_inv_id]
      simp only [a, b, f, g, add_f_apply, comp_f, doubleMap_f₀, Category.assoc,
        Iso.inv_hom_id_assoc, id_f]
      exact h (doubleXIso₀ (biprod.desc d 0 : U ⊞ W ⟶ V) rel)
    · simp [a, b, f, g]
  let i : Q.obj (double (biprod.desc d 0 : U ⊞ W ⟶ V) rel) ≅
      Q.obj (double d rel) ⊞ Q.obj (double z rel) :=
    { hom := biprod.lift (Q.map f) (Q.map g)
      inv := biprod.desc (Q.map a) (Q.map b)
      hom_inv_id := by
        rw [biprod.lift_desc, ← Q.map_comp, ← Q.map_comp, ← Q.map_add, hs, Q.map_id]
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp [← Q.map_comp, haf, hag, hbf, hbg] }
  have := isIso_doubleπ₀_of_isZero (isZero_zero C) z
  let j : Q.obj (double z rel) ≅ ((singleFunctor C 0).obj W)⟦(1 : ℤ)⟧ :=
    Q.mapIso (@asIso _ _ _ _ _ this) ≪≫
      ((singleFunctorIsoCompQ C (-1)).app W).symm ≪≫
      (((singleFunctors C).shiftIso 1 (-1) 0 (by norm_num)).app W).symm
  refine ⟨i ≪≫ biprod.mapIso (Iso.refl _) j, ?_⟩
  simp [i, f]

end HodgeAtoms.Stack
