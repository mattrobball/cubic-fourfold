module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_correct
public section
open CategoryTheory Limits Pretriangulated
namespace HodgeAtoms.Stack

/-- Transport the product triangle along a chosen splitting and use the
specified comparison with the first summand as the extension arrow. -/
theorem bigJFixed_product_extension
    {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    {X A B P Q V : D} [HasBinaryBiproduct P Q]
    {p : X ⟶ A} {t : A ⟶ P} {m : P ⟶ X⟦(1 : ℤ)⟧}
    {q : X ⟶ B} {s : B ⟶ V} {r : V ⟶ X⟦(1 : ℤ)⟧} {n : Q ⟶ X⟦(1 : ℤ)⟧}
    (ha : Triangle.mk p t m ∈ distTriang D)
    (hb : Triangle.mk q s r ∈ distTriang D)
    (e : P ⊞ Q ≅ V) (j : A ⟶ B) (hj : p ≫ j = q)
    (ht : t ≫ biprod.inl ≫ e.hom = j ≫ s) (hm : e.hom ≫ r = biprod.desc m n)
    (reg : ∀ d : P ⟶ P, ∃ l : ℤ, IsIso (𝟙 P + l • d) ∧ IsIso (𝟙 P + (1-l) • d)) :
    ∃ u : B ⟶ Q, Triangle.mk j u (n ≫ p⟦(1 : ℤ)⟧') ∈ distTriang D := by
  have hs : Triangle.mk q (s ≫ e.inv) (biprod.desc m n) ∈ distTriang D := by
    refine isomorphic_distinguished _ hb _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e
      ?_ ?_ ?_)
    all_goals simp [hm]
  apply bigJFixed_product_correct ha hs j hj _ reg
  rw [← Category.assoc, ← ht]
  simp
end HodgeAtoms.Stack
