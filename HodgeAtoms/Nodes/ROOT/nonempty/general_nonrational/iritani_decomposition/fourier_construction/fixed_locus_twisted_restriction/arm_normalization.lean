module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.composite_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_triangle

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- Normalize the first summand and retain the last arm, keeping both evaluations. -/
theorem bigJFixed_arm_normalization
    {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    {A B C H N P : D} {a : A ⟶ B ⊞ H} {b : B ⊞ H ⟶ N} {u : N ⟶ A⟦(1 : ℤ)⟧}
    {c : B ⟶ C} {d : C ⟶ P} {v : P ⟶ B⟦(1 : ℤ)⟧}
    (h : Triangle.mk a b u ∈ distTriang D) (k : Triangle.mk c d v ∈ distTriang D)
    (e : C ⊞ H ⟶ N) (he : biprod.map c (𝟙 H) ≫ e = b) :
    ∃ δ : P ⊞ N ⟶ A⟦(1 : ℤ)⟧, Triangle.mk (a ≫ biprod.map c (𝟙 H))
      (biprod.lift (biprod.fst ≫ d) e) δ ∈ distTriang D := by
  let i : P⟦(-1 : ℤ)⟧ ⟶ B := -v⟦(-1 : ℤ)⟧' ≫ (shiftEquiv D 1).unitIso.inv.app B
  let l := (shiftEquiv D 1).counitIso.app P
  have hk : Triangle.mk i c (d ≫ l.inv) ∈ distTriang D := inv_rot_of_distTriang _ k
  have haug := bigJFixed_augmented_triangle hk (Iso.refl (C ⊞ H))
  simp only [Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp] at haug
  refine bigJFixed_composite_normalization h (v := l.inv ≫ (-(i ≫ (biprod.inl : B ⟶ B ⊞ H))⟦(1 : ℤ)⟧')) ?_ e he
  refine isomorphic_distinguished _ ((rotate_distinguished_triangle _).mp haug) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) l.symm ?_ ?_ ?_)
  · simp
  · simp
  · simp
end HodgeAtoms.Stack
