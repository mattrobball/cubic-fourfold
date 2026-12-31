module
public import TauCeti.CategoryTheory.Triangulated.Biproduct
public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack

/-- A morphism killing the complementary operator factors through the fixed projector. -/
theorem bigJFixed_projected_fixed {C : Type*} [Category* C] [Preadditive C]
    {A U L : C} (P : Retract A U) (u : U ⟶ U) (f : U ⟶ L)
    (hu : u ≫ f = 0) (iv : IsIso (u + P.r ≫ P.i)) (hr : u ≫ P.r = 0) :
    P.r ≫ P.i ≫ f = f := by
  apply (cancel_epi (u + P.r ≫ P.i)).mp
  simp only [Preadditive.add_comp, Category.assoc, hu, reassoc_of% hr,
    P.retract_assoc, zero_comp, zero_add]

/-- An equivariant boundary projects to the fixed summand and recovers
its composite with every morphism factoring through that summand. -/
theorem bigJFixed_projected_boundary {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {A U D T W L : C} (P : Retract A U) (M : Retract D T) (j : D ⊞ W ≅ T)
    (hj : j.inv ≫ biprod.fst = M.r) (d : T ⟶ U⟦(1 : ℤ)⟧)
    (hd : d ≫ P.r⟦(1 : ℤ)⟧' ≫ P.i⟦(1 : ℤ)⟧' = M.r ≫ M.i ≫ d)
    (f : U ⟶ L) (hf : P.r ≫ P.i ≫ f = f) :
    let c := M.i ≫ d ≫ P.r⟦(1 : ℤ)⟧'
    d ≫ P.r⟦(1 : ℤ)⟧' = j.inv ≫ biprod.fst ≫ c ∧
      j.inv ≫ biprod.fst ≫ c ≫ (P.i ≫ f)⟦(1 : ℤ)⟧' = d ≫ f⟦(1 : ℤ)⟧' := by
  intro c
  have h : d ≫ P.r⟦(1 : ℤ)⟧' = j.inv ≫ biprod.fst ≫ c := by
    dsimp only [c]
    rw [← Category.assoc, hj, ← Category.assoc M.i, ← Category.assoc M.r, ← hd]
    simp only [Category.assoc, ← Functor.map_comp, P.retract, Category.comp_id]
  refine ⟨h, ?_⟩
  rw [← Category.assoc biprod.fst, ← Category.assoc j.inv, ← h,
    Category.assoc, ← Functor.map_comp, hf]
end HodgeAtoms.Stack
