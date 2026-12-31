module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_iterate
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
namespace HodgeAtoms.Stack

/-- The moving part of the central domain vanishes. Its selected
absolute triangle consequently starts with the identity on dual sections. -/
theorem bigJFixed_series_central {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] {P : C} (s : P ⟶ P) (h : IsIso (𝟙 P - s)) (k : ℕ) :
    ∃ T : Retract (0 : C) P,
      bigJFixed_spectral_retract ((fun t : P ⟶ P => t ≫ t)^[k] (𝟙 P - s)) T ∧
      ∀ {U : C} (f : U ⟶ (0 : C)),
        ∃ (a : U ⟶ U) (δ : (0 : C) ⟶ U⟦(1 : ℤ)⟧), Triangle.mk a f δ ∈ distTriang C := by
  obtain ⟨T,ht⟩ := bigJFixed_spectral_zero _ h
  refine ⟨T,bigJFixed_spectral_iterate ht k,?_⟩
  intro U f
  rw [(isZero_zero C).eq_of_tgt f 0]
  exact ⟨𝟙 _,0,contractible_distinguished U⟩

end HodgeAtoms.Stack
