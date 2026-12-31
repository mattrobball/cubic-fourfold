module
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import Mathlib.CategoryTheory.Triangulated.TriangleShift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_adjust
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_octahedron
public section
open CategoryTheory Limits Pretriangulated
namespace HodgeAtoms.Stack

/-- When the two regular parameters exist, an extension triangle can be
chosen with the prescribed comparison and the given boundary. -/
theorem bigJFixed_product_correct
    {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    {X A B P Q : D} [HasBinaryBiproduct P Q]
    {p : X ⟶ A} {t : A ⟶ P} {m : P ⟶ X⟦(1 : ℤ)⟧}
    {q : X ⟶ B} {s : B ⟶ P ⊞ Q} {n : Q ⟶ X⟦(1 : ℤ)⟧}
    (ha : Triangle.mk p t m ∈ distTriang D)
    (hb : Triangle.mk q s (biprod.desc m n) ∈ distTriang D)
    (j : A ⟶ B) (hj : p ≫ j = q) (hj' : j ≫ s = t ≫ biprod.inl)
    (reg : ∀ d : P ⟶ P, ∃ l : ℤ, IsIso (𝟙 P + l • d) ∧ IsIso (𝟙 P + (1-l) • d)) :
    ∃ u : B ⟶ Q, Triangle.mk j u (n ≫ p⟦(1 : ℤ)⟧') ∈ distTriang D := by
  obtain ⟨i,hi,hi',ht⟩ := bigJFixed_product_octahedron ha hb
  obtain ⟨h,hh⟩ := Triangle.yoneda_exact₂ _ ha (j-i) (by
    change p ≫ (j-i) = 0
    rw [Preadditive.comp_sub, hj, hi, sub_self])
  change j-i = t ≫ h at hh
  let a := s ≫ biprod.fst
  have ha₀ : i ≫ a ≫ h = j-i := by simp [a, reassoc_of% hi', hh]
  have ha₁ : (j-i) ≫ a = 0 := by
    rw [show a = s ≫ biprod.fst from rfl, ← Category.assoc, Preadditive.sub_comp,
      hj', hi', sub_self, zero_comp]
  obtain ⟨l,hl,hl'⟩ := reg (h ≫ a)
  obtain ⟨e,he⟩ := bigJFixed_product_adjust a h i j ha₀ ha₁ l hl hl'
  refine ⟨e.inv ≫ s ≫ biprod.snd, isomorphic_distinguished _ ht _
    (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_)⟩
  all_goals simp [← he]

end HodgeAtoms.Stack
