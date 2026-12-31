module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.biprod_triangle

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- Pass from the local cut to the prescribed models of the three curves.
The two restrictions still compute values at all surviving marks. -/
theorem bigJFixed_binary_boundary {D : Type*} [Category* D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] [HasBinaryBiproducts D]
    {A B C N A' B' C' N' : D}
    {a : A ⟶ B} {b : A ⟶ C} {p : B ⟶ N} {q : C ⟶ N} {δ : N ⟶ A⟦(1 : ℤ)⟧}
    (h : Triangle.mk (biprod.lift a b) (biprod.desc p (-q)) δ ∈ distTriang D)
    (i : A' ≅ A) (j : B' ≅ B) (k : C' ≅ C) (m : N ≅ N')
    {x : B' ⟶ N'} {y : C' ⟶ N'}
    (hx : x = j.hom ≫ p ≫ m.hom) (hy : y = k.hom ≫ q ≫ m.hom) :
    ∃ (l : A' ⟶ B') (r : A' ⟶ C') (d : N' ⟶ A'⟦(1 : ℤ)⟧),
      Triangle.mk (biprod.lift l r) (biprod.fst ≫ x - biprod.snd ≫ y) d ∈ distTriang D ∧
      l ≫ j.hom = i.hom ≫ a ∧ r ≫ k.hom = i.hom ≫ b ∧
      d = m.inv ≫ δ ≫ i.inv⟦(1 : ℤ)⟧' := by
  let l := i.hom ≫ a ≫ j.inv
  let r := i.hom ≫ b ≫ k.inv
  have hf : biprod.fst ≫ x - biprod.snd ≫ y = biprod.desc x (-y) := by
    apply biprod.hom_ext'
    · simp [Preadditive.comp_sub]
    · simp [Preadditive.comp_sub]
  refine ⟨l,r,_,?_,by simp [l],by simp [r],rfl⟩
  rw [hf]
  refine isomorphic_distinguished _ h _ (Triangle.isoMk _ _ i (biprod.mapIso j k) m.symm ?_ ?_ ?_)
  · apply biprod.hom_ext <;> simp [l,r]
  · apply biprod.hom_ext' <;> simp [hx,hy]
  · simp [← Functor.map_comp]
end HodgeAtoms.Stack
