module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.biprod_triangle

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- Pass from the local cut to the prescribed models of the three curves.
The two restrictions still compute values at all surviving marks. -/
theorem bigJFixed_binary_transport {D : Type*} [Category* D] [Preadditive D]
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
      l ≫ j.hom = i.hom ≫ a ∧ r ≫ k.hom = i.hom ≫ b := by
  let l := i.hom ≫ a ≫ j.inv
  let r := i.hom ≫ b ≫ k.inv
  have hf : biprod.fst ≫ x - biprod.snd ≫ y = biprod.desc x (-y) := by
    apply biprod.hom_ext'
    · simp [Preadditive.comp_sub]
    · simp [Preadditive.comp_sub]
  obtain ⟨d,hd⟩ := exists_biprod_triangle (𝟭 D) (a := a) (b := b) (c := p) (d := -q)
    ⟨δ,h⟩ i.symm j.symm k.symm m (a' := l) (b' := r) (c' := x) (d' := -y)
    (by simp [l]) (by simp [r]) (by simp [hx]) (by simp [hy])
  refine ⟨l,r,d,?_,by simp [l],by simp [r]⟩
  rw [hf]
  exact hd

end HodgeAtoms.Stack
