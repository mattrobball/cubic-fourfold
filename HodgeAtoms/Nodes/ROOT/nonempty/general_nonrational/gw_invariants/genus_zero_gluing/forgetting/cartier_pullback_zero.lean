module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms.Stack

/-- For monoidal preadditive categories `C` and `D` with `C` braided, a strong monoidal
functor `F : C ⥤ D` preserving zero morphisms, a morphism `f : P ⟶ N`, an isomorphism
`e : N ⊗ K ≅ 𝟙_ C`, and an isomorphism `bridge : I ≅ P ⊗ K`, the image under `F` of
`bridge.hom ≫ (f ▷ K) ≫ e.hom` is zero if and only if `F.map f` is zero. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_pullback_inclusion_zero"]
theorem forgettingCartier_pullback_inclusion_zero
    {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D]
    [Preadditive C] [Preadditive D]
    [MonoidalPreadditive C] [MonoidalPreadditive D]
    [BraidedCategory C]
    (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    {I P N K : C} (f : P ⟶ N) (e : N ⊗ K ≅ 𝟙_ C) (bridge : I ≅ P ⊗ K) :
    F.map (bridge.hom ≫ (f ▷ K) ≫ e.hom) = 0 ↔ F.map f = 0 := by
  have hconj : ∀ {X Y : C} (g : X ⟶ Y) {A : C} (eA : A ≅ 𝟙_ C),
      (g ▷ A) ≫ (whiskerLeftIso Y eA ≪≫ ρ_ Y).hom =
        (whiskerLeftIso X eA ≪≫ ρ_ X).hom ≫ g := by
    intro X Y g A eA
    change (g ▷ A) ≫ ((Y ◁ eA.hom) ≫ (ρ_ Y).hom) =
      ((X ◁ eA.hom) ≫ (ρ_ X).hom) ≫ g
    have hnat : (g ▷ A) ≫ (Y ◁ eA.hom) = (X ◁ eA.hom) ≫ (g ▷ 𝟙_ C) := by
      rw [← tensorHom_id g A, ← id_tensorHom Y eA.hom,
        ← id_tensorHom X eA.hom, ← tensorHom_id g (𝟙_ C)]
      simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    have hru : (g ▷ 𝟙_ C) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ g :=
      rightUnitor_naturality g
    calc
      (g ▷ A) ≫ ((Y ◁ eA.hom) ≫ (ρ_ Y).hom)
          = ((g ▷ A) ≫ (Y ◁ eA.hom)) ≫ (ρ_ Y).hom := by rw [Category.assoc]
      _ = ((X ◁ eA.hom) ≫ (g ▷ 𝟙_ C)) ≫ (ρ_ Y).hom := by rw [hnat]
      _ = (X ◁ eA.hom) ≫ ((g ▷ 𝟙_ C) ≫ (ρ_ Y).hom) := by rw [Category.assoc]
      _ = (X ◁ eA.hom) ≫ ((ρ_ X).hom ≫ g) := by rw [hru]
      _ = ((X ◁ eA.hom) ≫ (ρ_ X).hom) ≫ g := by rw [Category.assoc]
  have hcancel : F.map (bridge.hom ≫ (f ▷ K) ≫ e.hom) = 0 ↔ F.map (f ▷ K) = 0 := by
    have hmap : F.map (bridge.hom ≫ (f ▷ K) ≫ e.hom) =
        (F.map bridge.hom ≫ F.map (f ▷ K)) ≫ F.map e.hom := by
      rw [Functor.map_comp, Functor.map_comp, Category.assoc]
    rw [hmap,
      CategoryTheory.Preadditive.IsIso.comp_right_eq_zero
        (F.map bridge.hom ≫ F.map (f ▷ K)) (F.map e.hom)]
    exact CategoryTheory.Preadditive.IsIso.comp_left_eq_zero (F.map bridge.hom)
      (F.map (f ▷ K))
  constructor
  · intro h
    have hK : F.map (f ▷ K) = 0 := hcancel.mp h
    have hKN' : F.map ((f ▷ K) ▷ N) = 0 := by
      have hnat := Functor.LaxMonoidal.μ_natural_left F (f ▷ K) N
      have hzero : (F.map (f ▷ K) ▷ F.obj N) ≫
          Functor.LaxMonoidal.μ F (N ⊗ K) N = 0 := by
        simp [hK]
      have hmiddle : Functor.LaxMonoidal.μ F (P ⊗ K) N ≫
          F.map ((f ▷ K) ▷ N) = 0 := by
        rw [← hnat, hzero]
      exact (CategoryTheory.Preadditive.IsIso.comp_left_eq_zero
        (Functor.LaxMonoidal.μ F (P ⊗ K) N)
        (F.map ((f ▷ K) ▷ N))).mp hmiddle
    have hKN : F.map (f ▷ (K ⊗ N)) = 0 := by
      have hassoc := MonoidalCategory.whiskerRight_tensor_symm f K N
      have hmap : F.map ((f ▷ K) ▷ N) =
          F.map (α_ P K N).hom ≫
            (F.map (f ▷ (K ⊗ N)) ≫ F.map (α_ N K N).inv) := by
        rw [hassoc, Functor.map_comp, Functor.map_comp]
      have hzero : F.map (α_ P K N).hom ≫
          (F.map (f ▷ (K ⊗ N)) ≫ F.map (α_ N K N).inv) = 0 := by
        rw [← hmap, hKN']
      have hstep : F.map (f ▷ (K ⊗ N)) ≫ F.map (α_ N K N).inv = 0 :=
        (CategoryTheory.Preadditive.IsIso.comp_left_eq_zero
          (F.map (α_ P K N).hom)
          (F.map (f ▷ (K ⊗ N)) ≫ F.map (α_ N K N).inv)).mp hzero
      exact (CategoryTheory.Preadditive.IsIso.comp_right_eq_zero
        (F.map (f ▷ (K ⊗ N))) (F.map (α_ N K N).inv)).mp hstep
    let e' : K ⊗ N ≅ 𝟙_ C := β_ K N ≪≫ e
    have hconj_f := congrArg F.map (hconj f e')
    simp only [Functor.map_comp] at hconj_f
    have hzero : F.map (whiskerLeftIso P e' ≪≫ ρ_ P).hom ≫ F.map f = 0 := by
      rw [← hconj_f]
      simp only [hKN, CategoryTheory.Limits.zero_comp]
    exact (CategoryTheory.Preadditive.IsIso.comp_left_eq_zero
      (F.map (whiskerLeftIso P e' ≪≫ ρ_ P).hom) (F.map f)).mp hzero
  · intro hf
    apply hcancel.mpr
    have hnat := Functor.LaxMonoidal.μ_natural_left F f K
    have hzero : (F.map f ▷ F.obj K) ≫ Functor.LaxMonoidal.μ F N K = 0 := by
      simp [hf]
    have hmiddle : Functor.LaxMonoidal.μ F P K ≫ F.map (f ▷ K) = 0 := by
      rw [← hnat, hzero]
    exact (CategoryTheory.Preadditive.IsIso.comp_left_eq_zero
      (Functor.LaxMonoidal.μ F P K) (F.map (f ▷ K))).mp hmiddle

end HodgeAtoms.Stack
