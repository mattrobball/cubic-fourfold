module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_edge

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {K B D J P Q R : C} {k : K ⟶ B} {d : B ⟶ D} {j : D ⟶ K⟦(1 : ℤ)⟧}
  {l : J ⟶ P} {e : P ⟶ Q} {t : Q ⟶ J⟦(1 : ℤ)⟧}

/-- The conormal arrow factors through the chart triangle after change of base. -/
theorem bigJFixed_loop_image (W : Triangle.mk k d j ∈ distTriang _)
    (Z : Triangle.mk l e t ∈ distTriang _) (f : B ⟶ P) (g : D ⟶ Q)
    (h : f ≫ e = d ≫ g) : ∃ r : K ⟶ J, k ≫ f = r ≫ l := by
  have hz : k ≫ d = 0 := comp_distTriang_mor_zero₁₂ _ W
  apply Triangle.coyoneda_exact₂ _ Z
  change (k ≫ f) ≫ e = 0
  rw [Category.assoc, h, ← Category.assoc, hz, zero_comp]

/-- A scalar comparison on the common chart detects the loop on the conormal
image whenever the two changes of base are injective on homology. -/
theorem bigJFixed_loop_test {A : Type*} [Category* A] (H : C ⥤ A)
    (W : Triangle.mk k d j ∈ distTriang _) (Z : Triangle.mk l e t ∈ distTriang _)
    (f : B ⟶ P) (g : D ⟶ Q) (h : f ≫ e = d ≫ g)
    (u v : P ⟶ R) (a : B ⟶ B) (s : K ⟶ K) (b : P ⟶ P)
    (hs : s ≫ k ≫ f = k ≫ f ≫ b) (ha : a ≫ f ≫ u = f ≫ v)
    (hf : Mono (H.map f)) (hu : Mono (H.map u))
    (hl : H.map (l ≫ v) = H.map (l ≫ b ≫ u)) :
    H.map (k ≫ a) = H.map (s ≫ k) := by
  obtain ⟨r,hr⟩ := bigJFixed_loop_image W Z f g h
  apply (cancel_mono (H.map f)).mp
  apply (cancel_mono (H.map u)).mp
  rw [← H.map_comp, ← H.map_comp, ← H.map_comp, ← H.map_comp,
    Category.assoc k a, Category.assoc k (a ≫ f), Category.assoc a, ha,
    Category.assoc s k f, hs, ← Category.assoc k f v, ← Category.assoc k f b,
    hr, Category.assoc r l v, Category.assoc r l b, Category.assoc r,
    Category.assoc l, H.map_comp r, hl, H.map_comp r]

end HodgeAtoms.Stack
