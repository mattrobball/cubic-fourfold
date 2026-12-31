module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_vanish

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- If the action difference kills the prescribed inclusion and projection on the
last two vertices, they can be corrected over the same vertices to be killed by
the square of the difference on the whole triangle. -/
theorem bigJFixed_triangle_adjust {L T : Triangle C} (hT : T ∈ distTriang C)
    (d : T ⟶ T) (f : L ⟶ T) (p : T ⟶ L)
    (hf₂ : f.hom₂ ≫ d.hom₂ = 0) (hf₃ : f.hom₃ ≫ d.hom₃ = 0)
    (hp₂ : d.hom₂ ≫ p.hom₂ = 0) (hp₃ : d.hom₃ ≫ p.hom₃ = 0)
    (hu : IsIso (d + p ≫ f)) :
    ∃ (i : L ⟶ T) (r : T ⟶ L), i.hom₂ = f.hom₂ ∧ i.hom₃ = f.hom₃ ∧
      r.hom₂ = p.hom₂ ∧ r.hom₃ = p.hom₃ ∧ i ≫ (d ≫ d) = 0 ∧ (d ≫ d) ≫ r = 0 := by
  let v := inv (d + p ≫ f)
  have hv : 𝟙 T - v ≫ d = v ≫ p ≫ f := by
    rw [sub_eq_iff_eq_add, add_comm, ← Preadditive.comp_add]
    exact (IsIso.inv_hom_id _).symm
  have hw : 𝟙 T - d ≫ v = (p ≫ f) ≫ v := by
    rw [sub_eq_iff_eq_add, add_comm, ← Preadditive.add_comp]
    exact (IsIso.hom_inv_id _).symm
  refine ⟨f - (f ≫ d) ≫ v, p - v ≫ (d ≫ p), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Triangle.sub_hom₂, comp_hom₂, hf₂, zero_comp, sub_zero]
  · simp only [Triangle.sub_hom₃, comp_hom₃, hf₃, zero_comp, sub_zero]
  · simp only [Triangle.sub_hom₂, comp_hom₂, hp₂, comp_zero, sub_zero]
  · simp only [Triangle.sub_hom₃, comp_hom₃, hp₃, comp_zero, sub_zero]
  · calc
      _ = (f ≫ d) ≫ (𝟙 T - v ≫ d) ≫ d := by
        simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, Category.id_comp]
      _ = 0 := by
        rw [hv]
        apply bigJFixed_triangle_vanish hT
        · exact hf₂
        · simp only [comp_hom₃, Category.assoc, hf₃, comp_zero]
  · calc
      _ = (d ≫ (𝟙 T - d ≫ v)) ≫ (d ≫ p) := by
        simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, Category.comp_id]
      _ = 0 := by
        rw [hw]
        apply bigJFixed_triangle_vanish hT
        · simp only [comp_hom₂, Category.assoc, reassoc_of% hp₂, zero_comp]
        · exact hp₃

end HodgeAtoms.Stack
