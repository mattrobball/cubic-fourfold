module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Logic.Function.Iterate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] {m : ℕ}

/-- Repeated squaring of a diagonal endomorphism of a finite sum is
done summand by summand. -/
theorem bigJFixed_iterate_square_biproduct (A : Fin m → C) (d : ∀ i, A i ⟶ A i) (n : ℕ) :
    (fun v : ⨁ A ⟶ ⨁ A => v ≫ v)^[n] (biproduct.map d) =
      biproduct.map fun i => (fun v : A i ⟶ A i => v ≫ v)^[n] (d i) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    have h1 : (fun v : ⨁ A ⟶ ⨁ A => v ≫ v)^[n + 1] (biproduct.map d) =
        (fun v : ⨁ A ⟶ ⨁ A => v ≫ v)^[n] (biproduct.map d ≫ biproduct.map d) :=
      Function.iterate_succ_apply _ _ _
    have h2 : biproduct.map d ≫ biproduct.map d = biproduct.map fun i => d i ≫ d i := by
      refine biproduct.hom_ext' _ _ fun i => ?_
      simp only [biproduct.ι_map_assoc, biproduct.ι_map, Category.assoc]
    rw [h1, h2, ih]
    exact congrArg (fun f : ∀ i, A i ⟶ A i => biproduct.map f)
      (funext fun i => (Function.iterate_succ_apply (fun v : A i ⟶ A i => v ≫ v) n (d i)).symm)

/-- The sum of character retracts of the summands is a character retract
of the diagonal endomorphism of the sum. -/
theorem bigJFixed_spectral_sum (A X : Fin m → C) (d : ∀ i, A i ⟶ A i)
    (P : ∀ i, Retract (X i) (A i)) (h : ∀ i, bigJFixed_spectral_retract (d i) (P i)) :
    ∃ T : Retract (⨁ X) (⨁ A), T.r = biproduct.map (fun i => (P i).r) ∧
      T.i = biproduct.map (fun i => (P i).i) ∧
      bigJFixed_spectral_retract (biproduct.map d) T := by
  have hret : biproduct.map (fun i => (P i).i) ≫ biproduct.map (fun i => (P i).r) = 𝟙 (⨁ X) := by
    refine biproduct.hom_ext' _ _ fun i => ?_
    simp only [biproduct.ι_map_assoc, biproduct.ι_map, Category.comp_id, (P i).retract_assoc]
  have h₁ : biproduct.map (fun i => (P i).i) ≫ biproduct.map d = 0 := by
    refine biproduct.hom_ext' _ _ fun i => ?_
    rw [biproduct.ι_map_assoc, biproduct.ι_map, ← Category.assoc,
      ((bigJFixed_spectral_retract_iff _ _).1 (h i)).1, zero_comp, comp_zero]
  have h₂ : biproduct.map d ≫ biproduct.map (fun i => (P i).r) = 0 := by
    refine biproduct.hom_ext' _ _ fun i => ?_
    rw [biproduct.ι_map_assoc, biproduct.ι_map, ← Category.assoc,
      ((bigJFixed_spectral_retract_iff _ _).1 (h i)).2.1, zero_comp, comp_zero]
  have e : biproduct.map d + biproduct.map (fun i => (P i).r) ≫ biproduct.map (fun i => (P i).i) =
      biproduct.map fun i => d i + (P i).r ≫ (P i).i := by
    refine biproduct.hom_ext' _ _ fun i => ?_
    simp only [Preadditive.comp_add, Preadditive.add_comp, biproduct.ι_map_assoc, biproduct.ι_map,
      Category.assoc]
  have h₃ : IsIso (biproduct.map d +
      biproduct.map (fun i => (P i).r) ≫ biproduct.map (fun i => (P i).i)) := by
    rw [e]
    have : ∀ i, IsIso (d i + (P i).r ≫ (P i).i) := fun i =>
      ((bigJFixed_spectral_retract_iff _ _).1 (h i)).2.2
    refine ⟨⟨biproduct.map fun i => inv (d i + (P i).r ≫ (P i).i), ?_, ?_⟩⟩ <;>
    · refine biproduct.hom_ext' _ _ fun i => ?_
      simp only [biproduct.ι_map_assoc, biproduct.ι_map, IsIso.hom_inv_id_assoc,
        IsIso.inv_hom_id_assoc, Category.comp_id]
  exact ⟨⟨biproduct.map fun i => (P i).i, biproduct.map fun i => (P i).r, hret⟩, rfl, rfl,
    (bigJFixed_spectral_retract_iff _ _).2 ⟨h₁, h₂, h₃⟩⟩

/-- Character retracts of the summands for repeated squares of the
difference from a natural endomorphism give the character retract of the
sum for the diagonal endomorphism. -/
theorem bigJFixed_spectral_sum_natural (A X : Fin m → C) (s : ∀ Z : C, Z ⟶ Z)
    (hs : ∀ {Z W : C} (f : Z ⟶ W), s Z ≫ f = f ≫ s W) (v : ∀ i, A i ⟶ A i) (n : ℕ)
    (P : ∀ i, Retract (X i) (A i))
    (h : ∀ i, bigJFixed_spectral_retract
      ((fun w : A i ⟶ A i => w ≫ w)^[n] (v i - s (A i))) (P i)) :
    ∃ T : Retract (⨁ X) (⨁ A), T.r = biproduct.map (fun i => (P i).r) ∧
      T.i = biproduct.map (fun i => (P i).i) ∧
      bigJFixed_spectral_retract
        ((fun w : ⨁ A ⟶ ⨁ A => w ≫ w)^[n] (biproduct.map v - s (⨁ A))) T := by
  have e : biproduct.map v - s (⨁ A) = biproduct.map fun i => v i - s (A i) := by
    refine biproduct.hom_ext' _ _ fun i => ?_
    rw [Preadditive.comp_sub, biproduct.ι_map, biproduct.ι_map, Preadditive.sub_comp, hs]
  rw [e, bigJFixed_iterate_square_biproduct]
  exact bigJFixed_spectral_sum A X _ P h

end HodgeAtoms.Stack
