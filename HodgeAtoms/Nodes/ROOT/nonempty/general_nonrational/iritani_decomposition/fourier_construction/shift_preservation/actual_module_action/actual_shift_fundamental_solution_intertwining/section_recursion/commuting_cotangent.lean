module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.pointed_differential.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.conormal_fibre_action

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Differentials of commuting endomorphisms at a common fixed generalized
point commute on the pulled-back cotangent sheaf. -/
theorem pointedCotangent_comm {X F : Scheme.{0}} [X.Over S] (i : F ⟶ X)
    (a b : X ⟶ X) [a.IsOver S] [b.IsOver S] (ha : i ≫ a = i) (hb : i ≫ b = i)
    (hab : a ≫ b = b ≫ a) :
    let Ω := X.relativeDifferentials ℂ
    let D := fun (f : X ⟶ X) [f.IsOver S] (hf : i ≫ f = i) =>
      (pullbackCongr hf.symm).hom.app Ω ≫ (pullbackComp i f).inv.app Ω ≫
      (pullback i).map (cotangentMap ℂ f)
    D a ha ≫ D b hb = D b hb ≫ D a ha := by
  intro Ω D
  obtain ⟨e, he⟩ := pointedRelativeDifferential_compare (R := ℂ) X
  have h (f : X ⟶ X) [hf : f.IsOver S] : f ≫ (X ↘ S) = (X ↘ S) ≫ 𝟙 S := by
    rw [Category.comp_id]
    exact hf.comp_over
  have he' (f : X ⟶ X) [f.IsOver S] (hf : i ≫ f = i) :
      (pullback i).map e.hom ≫ D f hf =
      pointedRelativeDifferential i i f _ _ _ (h f) hf ≫ (pullback i).map e.hom :=
    (he f (h f) i hf).symm
  have hx : i ≫ a ≫ b = i := by rw [← Category.assoc, ha, hb]
  rw [← cancel_epi ((pullback i).map e.hom), ← Category.assoc, ← Category.assoc _ (D b hb),
    he' a ha, he' b hb, Category.assoc, Category.assoc _ _ (D a ha), he' b hb, he' a ha, ← Category.assoc,
    ← Category.assoc _ _ ((pullback i).map e.hom)]
  rw [pointedRelativeDifferential_comp i i i b a (a ≫ b) _ _ _ _ _ _ (h b) (h a)
    (h (a ≫ b)) hb ha hx hab.symm,
    pointedRelativeDifferential_comp i i i a b (a ≫ b) _ _ _ _ _ _ (h a) (h b)
    (h (a ≫ b)) ha hb hx rfl]

/-- The torus translations by two constant torus points commute as scheme morphisms. -/
theorem fixedTorusCotangent_comm (Y : SmoothProjectiveComplexVariety) [ModObj (T₀).X Y.over]
    (s t : 𝟙_ (Over S) ⟶ (T₀).X) :
    let a := (toUnit Y.over ≫ s) • (𝟙 Y.over)
    let b := (toUnit Y.over ≫ t) • (𝟙 Y.over)
    a.left ≫ b.left = b.left ≫ a.left := by
  intro a b
  apply congrArg Over.Hom.left (show a ≫ b = b ≫ a from ?_)
  have h (u : Y.over ⟶ Y.over) : u ≫ toUnit Y.over = toUnit Y.over := toUnit_unique _ _
  have h₁ : a ≫ b = (toUnit Y.over ≫ t) • a := by
    change a ≫ ((toUnit Y.over ≫ t) • (𝟙 Y.over)) = _
    rw [ModObj.comp_smul, ← Category.assoc, h, Category.comp_id]
  have h₂ : b ≫ a = (toUnit Y.over ≫ s) • b := by
    change b ≫ ((toUnit Y.over ≫ s) • (𝟙 Y.over)) = _
    rw [ModObj.comp_smul, ← Category.assoc, h, Category.comp_id]
  rw [h₁, h₂]
  unfold a b
  rw [← mul_smul, ← mul_smul, mul_comm]

end HodgeAtoms
