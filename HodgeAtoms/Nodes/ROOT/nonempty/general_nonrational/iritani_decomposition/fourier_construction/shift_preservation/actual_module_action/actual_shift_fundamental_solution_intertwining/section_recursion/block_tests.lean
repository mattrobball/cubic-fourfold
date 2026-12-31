module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_tests.api
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Limits
namespace HodgeAtoms

/-- Interpolate the two horizontal values, then the normal values independently,
then the fixed value. Later corrections vanish on all preceding blocks. -/
theorem seidelBlockInterpolation {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (T : C ⥤ D) [T.Additive]
    {A K B : C} {Z : Fin 2 → C} {U : D} {H : Type*} [AddCommGroup H]
    (d : ∀ m, H → (T.obj (Z m) ⟶ U)) (hd : ∀ m y w, d m (y + w) = d m y + d m w)
    (a : ∀ m, A ⟶ Z m) (l : ∀ m, K ⟶ Z m) (b : B ⟶ Z 0)
    (r : ∀ m, Z m ⟶ K) (q : ∀ m, Z m ⟶ B)
    (har : ∀ m, a m ≫ r m = 0) (haq : ∀ m, a m ≫ q m = 0)
    (hlr : ∀ m, l m ≫ r m = 𝟙 K) (hlq : ∀ m, l m ≫ q m = 0)
    (hbq : b ≫ q 0 = 𝟙 B)
    (hor : ∀ f : Fin 2 → (T.obj A ⟶ U), ∃ y, ∀ m, T.map (a m) ≫ d m y = f m)
    (vert : ∀ (n : Fin 2) (f : T.obj K ⟶ U),
      ∃ y, ∀ m, d m y = T.map (r m) ≫ (if m = n then f else 0))
    (fixed : ∀ f : T.obj B ⟶ U, ∃ y, ∀ m, d m y = T.map (q m) ≫ f)
    (f : Fin 2 → (T.obj A ⟶ U)) (g : Fin 2 → (T.obj K ⟶ U)) (h : T.obj B ⟶ U) :
    ∃ y, (∀ m, T.map (a m) ≫ d m y = f m) ∧
      (∀ m, T.map (l m) ≫ d m y = g m) ∧ T.map b ≫ d 0 y = h := by
  obtain ⟨x, hx⟩ := hor f
  obtain ⟨u, hu⟩ := vert 0 (g 0 - T.map (l 0) ≫ d 0 x)
  obtain ⟨v, hv⟩ := vert 1 (g 1 - T.map (l 1) ≫ d 1 x)
  let z := x + u + v
  obtain ⟨w, hw⟩ := fixed (h - T.map b ≫ d 0 z)
  refine ⟨z + w, ?_, ?_, ?_⟩
  · intro m
    simp only [z, hd, hu, hv, hw, Preadditive.comp_add, hx, ← Category.assoc,
      ← T.map_comp, har, haq, T.map_zero, zero_comp, add_zero]
  · intro m
    simp only [z, hd, hu, hv, hw, Preadditive.comp_add, ← Category.assoc,
      ← T.map_comp, hlr, hlq, T.map_zero, T.map_id, zero_comp, Category.id_comp, add_zero]
    fin_cases m <;> simp
  · rw [hd, hw, Preadditive.comp_add, ← Category.assoc, ← T.map_comp, hbq,
      T.map_id, Category.id_comp, add_sub_cancel]

end HodgeAtoms
