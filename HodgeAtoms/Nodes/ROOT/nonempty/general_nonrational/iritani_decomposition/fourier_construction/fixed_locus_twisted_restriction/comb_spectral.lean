module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import Mathlib.CategoryTheory.Preadditive.Biproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] {J : Type*} [Finite J]

/-- A finite direct sum of character summands is the character summand of
the diagonal operator on the direct sum: the direct sum of the retracts
satisfies the same spectral condition for the same number of squarings. -/
theorem bigJFixed_comb_spectral (s : ∀ X : C, X ⟶ X)
    (hs : ∀ {X Y : C} (f : X ⟶ Y), s X ≫ f = f ≫ s Y)
    (Pi Yi : J → C) (Ti : ∀ i, Retract (Yi i) (Pi i)) (vi : ∀ i, Pi i ⟶ Pi i) (k : ℕ)
    (h : ∀ i, bigJFixed_spectral_retract
      ((fun v : Pi i ⟶ Pi i => v ≫ v)^[k] (vi i - s (Pi i))) (Ti i)) :
    ∃ T : Retract (⨁ Yi) (⨁ Pi), T.i = biproduct.map (fun i => (Ti i).i) ∧
      T.r = biproduct.map (fun i => (Ti i).r) ∧
      bigJFixed_spectral_retract
        ((fun v : ⨁ Pi ⟶ ⨁ Pi => v ≫ v)^[k] (biproduct.map vi - s (⨁ Pi))) T := by
  have comp : ∀ {X Y Z : J → C} (f : ∀ j, X j ⟶ Y j) (g : ∀ j, Y j ⟶ Z j),
      biproduct.map f ≫ biproduct.map g = biproduct.map fun j => f j ≫ g j := by
    intro X Y Z f g
    refine biproduct.hom_ext' _ _ fun j => ?_
    rw [biproduct.ι_map_assoc, biproduct.ι_map, biproduct.ι_map, Category.assoc]
  have zero : ∀ {X Y : J → C}, (biproduct.map fun j => (0 : X j ⟶ Y j)) = 0 := by
    intro X Y
    refine biproduct.hom_ext' _ _ fun j => ?_
    rw [biproduct.ι_map, zero_comp, comp_zero]
  have hs' : s (⨁ Pi) = biproduct.map fun i => s (Pi i) := by
    refine biproduct.hom_ext' _ _ fun j => ?_
    rw [biproduct.ι_map, hs]
  have sub : ∀ f g : ∀ j, Pi j ⟶ Pi j,
      biproduct.map f - biproduct.map g = biproduct.map fun j => f j - g j := by
    intro f g
    refine biproduct.hom_ext' _ _ fun j => ?_
    rw [Preadditive.comp_sub, biproduct.ι_map, biproduct.ι_map, biproduct.ι_map,
      Preadditive.sub_comp]
  have add : ∀ f g : ∀ j, Pi j ⟶ Pi j,
      biproduct.map f + biproduct.map g = biproduct.map fun j => f j + g j := by
    intro f g
    refine biproduct.hom_ext' _ _ fun j => ?_
    rw [Preadditive.comp_add, biproduct.ι_map, biproduct.ι_map, biproduct.ι_map,
      Preadditive.add_comp]
  have iter : ∀ (k : ℕ) (w : ∀ j, Pi j ⟶ Pi j),
      (fun v : ⨁ Pi ⟶ ⨁ Pi => v ≫ v)^[k] (biproduct.map w) =
        biproduct.map fun j => (fun v : Pi j ⟶ Pi j => v ≫ v)^[k] (w j) := by
    intro k
    induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w
      rw [Function.iterate_succ_apply]
      rw [comp, ih]
      rfl
  have h1 : (fun j => (Ti j).i ≫ (fun v : Pi j ⟶ Pi j => v ≫ v)^[k] (vi j - s (Pi j))) =
      fun j => 0 := funext fun j => ((bigJFixed_spectral_retract_iff _ _).1 (h j)).1
  have h2 : (fun j => (fun v : Pi j ⟶ Pi j => v ≫ v)^[k] (vi j - s (Pi j)) ≫ (Ti j).r) =
      fun j => 0 := funext fun j => ((bigJFixed_spectral_retract_iff _ _).1 (h j)).2.1
  have h3 : ∀ j, IsIso ((fun v : Pi j ⟶ Pi j => v ≫ v)^[k] (vi j - s (Pi j)) +
      (Ti j).r ≫ (Ti j).i) := fun j => ((bigJFixed_spectral_retract_iff _ _).1 (h j)).2.2
  have hr : (biproduct.map fun i => (Ti i).i) ≫ (biproduct.map fun i => (Ti i).r) = 𝟙 (⨁ Yi) := by
    rw [comp]
    refine biproduct.hom_ext' _ _ fun j => ?_
    rw [biproduct.ι_map, (Ti j).retract, Category.id_comp, Category.comp_id]
  refine ⟨⟨biproduct.map fun i => (Ti i).i, biproduct.map fun i => (Ti i).r, hr⟩, rfl, rfl, ?_⟩
  rw [hs', sub, iter, bigJFixed_spectral_retract_iff]
  refine ⟨?_, ?_, ?_⟩
  · change (biproduct.map fun i => (Ti i).i) ≫ biproduct.map _ = 0
    rw [comp, h1, zero]
  · change biproduct.map _ ≫ (biproduct.map fun i => (Ti i).r) = 0
    rw [comp, h2, zero]
  · change IsIso (biproduct.map _ + (biproduct.map fun i => (Ti i).r) ≫
      biproduct.map fun i => (Ti i).i)
    rw [comp, add]
    exact (biproduct.mapIso fun j => @asIso _ _ _ _ _ (h3 j)).isIso_hom

end HodgeAtoms.Stack
