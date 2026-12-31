module
public import TauCeti.CategoryTheory.Triangulated.Biproduct

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- A retract in a pretriangulated category splits with both prescribed
maps, and an operator made invertible by adding the summand projector
restricts to an automorphism of the complement. -/
theorem bigJFixed_domain_complement {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] {D T : C} (P : Retract D T) (t : T ⟶ T)
    (hi : P.i ≫ t = 0) (hr : t ≫ P.r = 0) (hu : IsIso (t + P.r ≫ P.i)) :
    ∃ (M : C) (j : D ⊞ M ≅ T), biprod.inl ≫ j.hom = P.i ∧ j.inv ≫ biprod.fst = P.r ∧
      IsIso (biprod.inr ≫ j.hom ≫ t ≫ j.inv ≫ biprod.snd) := by
  obtain ⟨M,g,h,hT⟩ := distinguished_cocone_triangle P.i
  have hh : h = 0 := Triangle.mor₃_eq_zero_of_mono₁ _ hT (inferInstanceAs (Mono P.i))
  have hg : P.i ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  let a := biprod.lift P.r g
  have ha : P.i ≫ a = biprod.inl := by ext <;> simp [a, hg]
  let φ : Triangle.mk P.i g h ⟶ binaryBiproductTriangle D M :=
    { hom₁ := 𝟙 _
      hom₂ := a
      hom₃ := 𝟙 _
      comm₁ := by simp [ha]
      comm₂ := by simp [a]
      comm₃ := by simp [hh] }
  have : IsIso a := isIso₂_of_isIso₁₃ φ hT (binaryBiproductTriangle_distinguished D M)
    (inferInstanceAs (IsIso (𝟙 _))) (inferInstanceAs (IsIso (𝟙 _)))
  let j := (asIso a).symm
  have h₁ : biprod.inl ≫ j.hom = P.i := by rw [← ha]; simp [j]
  have h₂ : j.inv ≫ biprod.fst = P.r := biprod.lift_fst _ _
  refine ⟨M,j,h₁,h₂,?_⟩
  let v := biprod.inr ≫ j.hom ≫ t ≫ j.inv ≫ biprod.snd
  have hb : biprod.inr ≫ j.hom ≫ P.r = 0 := by rw [← h₂]; simp
  have he : biprod.map (𝟙 D) v = j.hom ≫ (t + P.r ≫ P.i) ≫ j.inv := by
    apply biprod.hom_ext'
    · rw [biprod.inl_map, ← Category.assoc, h₁, Preadditive.comp_add_assoc, hi]
      simp [← ha, show j.inv = a from rfl]
    · apply biprod.hom_ext <;> simp [v, Preadditive.add_comp, Preadditive.comp_add,
        h₂, hr, reassoc_of% hb]
  have : IsIso (biprod.map (𝟙 D) v) := by rw [he]; infer_instance
  exact isIso_right_of_isIso_biprod_map (𝟙 D) v
end HodgeAtoms.Stack
