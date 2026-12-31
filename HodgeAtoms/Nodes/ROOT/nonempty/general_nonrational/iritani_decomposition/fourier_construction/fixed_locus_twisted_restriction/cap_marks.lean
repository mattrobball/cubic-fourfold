module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_matching_support
public noncomputable section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
open CategoryTheory.Limits
local notation "S" => Spec (CommRingCat.of ℂ)

/-- For each mark in the glued family, evaluation is given by the coded
mark in the corresponding piece followed by its target map. -/
theorem bigJFixed_cap_marks {Y U C : Scheme.{0}} {n h : ℕ}
    {D : Fin (n+1) → Scheme.{0}} (N : Fin (n+1) → ℕ)
    (g : C ⟶ Y) (s : Fin (h+1) → (U ⟶ C))
    (p : ∀ j, D j ⟶ Y) (m : ∀ j, Fin (N j) → (U ⟶ D j))
    (a : ∀ j, D j ⟶ C)
    (part : Fin (h+1) → Fin (n+1)) (lab : ∀ i, Fin (N (part i)))
    (maps : ∀ j, a j ≫ g = p j)
    (mark : ∀ i, m (part i) (lab i) ≫ a (part i) = s i)
    (i : Fin (h+1)) (j : Fin (n+1)) (l : Fin (N j))
    (hc : (⟨part i,lab i⟩ : Σ z, Fin (N z)) = ⟨j,l⟩) :
    s i ≫ g = m j l ≫ p j := by
  let val := fun d : Σ z, Fin (N z) => m d.1 d.2 ≫ p d.1
  refine Eq.trans ?_ (congrArg val hc)
  rw [← mark, Category.assoc, maps]

end HodgeAtoms
