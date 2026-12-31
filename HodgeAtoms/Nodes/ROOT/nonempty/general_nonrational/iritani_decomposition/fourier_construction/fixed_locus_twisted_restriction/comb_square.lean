module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Retract

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] {J : Type*} [Finite J]

/-- A family of squares into the summands of a direct sum, cut by retracts
that the arrows respect, gives the diagonal arrow between the cut direct
sums. -/
theorem bigJFixed_comb_square {DW DU X Y : C} {DF DB Pi Yi : J → C}
    (σ : ∀ i, DF i ⟶ DW) (p : DW ⟶ DU) (ρ : ∀ i, DF i ⟶ DB i) (r : ∀ i, DB i ⟶ DU)
    (hs : ∀ i, σ i ≫ p = ρ i ≫ r i)
    (f : DU ⟶ X) (g : ∀ i, DB i ⟶ Pi i) (d : X ⟶ ⨁ Pi)
    (h : ∀ i, r i ≫ f ≫ d = g i ≫ biproduct.ι Pi i)
    (L : Retract Y X) (M : Retract (⨁ Yi) (⨁ Pi)) (T : ∀ i, Retract (Yi i) (Pi i))
    (hM : M.i = biproduct.map fun i => (T i).i)
    (hf : p ≫ f ≫ L.r ≫ L.i = p ≫ f)
    (hg : ∀ i, ρ i ≫ g i ≫ (T i).r ≫ (T i).i = ρ i ≫ g i) :
    biproduct.desc σ ≫ (p ≫ f ≫ L.r) ≫ L.i ≫ d ≫ M.r =
      biproduct.map fun i => ρ i ≫ g i ≫ (T i).r := by
  refine biproduct.hom_ext' _ _ fun i => ?_
  have e1 : (p ≫ f ≫ L.r) ≫ L.i ≫ d ≫ M.r = (p ≫ f) ≫ d ≫ M.r := by
    rw [← hf]
    simp only [Category.assoc]
  have e2 : biproduct.ι Yi i ≫ M.i = (T i).i ≫ biproduct.ι Pi i := by
    rw [hM, biproduct.ι_map]
  have e3 : (T i).i ≫ biproduct.ι Pi i ≫ M.r = biproduct.ι Yi i := by
    rw [← Category.assoc, ← e2, Category.assoc, M.retract, Category.comp_id]
  calc biproduct.ι DF i ≫ biproduct.desc σ ≫ (p ≫ f ≫ L.r) ≫ L.i ≫ d ≫ M.r
      = (σ i ≫ p) ≫ f ≫ d ≫ M.r := by
        rw [biproduct.ι_desc_assoc, e1]
        simp only [Category.assoc]
    _ = ρ i ≫ (r i ≫ f ≫ d) ≫ M.r := by
        rw [hs]
        simp only [Category.assoc]
    _ = (ρ i ≫ g i) ≫ biproduct.ι Pi i ≫ M.r := by
        rw [h]
        simp only [Category.assoc]
    _ = (ρ i ≫ g i ≫ (T i).r ≫ (T i).i) ≫ biproduct.ι Pi i ≫ M.r := by rw [hg]
    _ = (ρ i ≫ g i ≫ (T i).r) ≫ (T i).i ≫ biproduct.ι Pi i ≫ M.r := by
        simp only [Category.assoc]
    _ = (ρ i ≫ g i ≫ (T i).r) ≫ biproduct.ι Yi i := by rw [e3]
    _ = biproduct.ι DF i ≫ biproduct.map fun i => ρ i ≫ g i ≫ (T i).r := by
        rw [biproduct.ι_map]

end HodgeAtoms.Stack
