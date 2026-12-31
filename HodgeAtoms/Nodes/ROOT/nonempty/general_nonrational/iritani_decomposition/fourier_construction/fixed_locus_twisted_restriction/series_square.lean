module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comb_square
public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack

/-- A component arrow lands in its weight as soon as the total arrow
does and the comparison preserves the selected projectors. -/
theorem bigJFixed_series_square {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] {J : Type*} [Finite J]
    {DW DU X Y : C} {DF DB Pi Yi : J → C}
    (σ : ∀ i, DF i ⟶ DW) (p : DW ⟶ DU) (ρ : ∀ i, DF i ⟶ DB i) (r : ∀ i, DB i ⟶ DU)
    (hs : ∀ i, σ i ≫ p = ρ i ≫ r i)
    (f : DU ⟶ X) (g : ∀ i, DB i ⟶ Pi i) (d : X ⟶ ⨁ Pi)
    (h : ∀ i, r i ≫ f ≫ d = g i ≫ biproduct.ι Pi i)
    (L : Retract Y X) (M : Retract (⨁ Yi) (⨁ Pi)) (T : ∀ i, Retract (Yi i) (Pi i))
    (hM : M.i = biproduct.map fun i => (T i).i)
    (hf : p ≫ f ≫ L.r ≫ L.i = p ≫ f) (hd : d ≫ M.r ≫ M.i = L.r ≫ L.i ≫ d) :
    ∀ i, ρ i ≫ g i ≫ (T i).r ≫ (T i).i = ρ i ≫ g i := by
  intro i
  have e : ρ i ≫ g i ≫ biproduct.ι Pi i = σ i ≫ p ≫ f ≫ d := by
    rw [← h,← Category.assoc,← hs,Category.assoc]
  have k : ρ i ≫ g i ≫ biproduct.ι Pi i ≫ M.r ≫ M.i = ρ i ≫ g i ≫ biproduct.ι Pi i := by
    rw [reassoc_of% e,e,hd,reassoc_of% hf]
  have l := congrArg (fun t => t ≫ biproduct.π Pi i) k
  simp only [Category.assoc,hM,biproduct.map_π,biproduct.ι_π_self,Category.comp_id] at l
  calc
    _ = (ρ i ≫ g i) ≫ (T i).r ≫ (T i).i := by rw [Category.assoc]
    _ = _ := by rw [← l]; simp only [Category.assoc,Retract.retract_assoc]

end HodgeAtoms.Stack
