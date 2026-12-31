module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_normalization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_single

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasFiniteBiproducts C]
  {A : C}

/-- With no arms an intertwining restriction isomorphism gives the normalization for every scalar. -/
theorem bigJFixed_equivariant_base (B : Fin 1 → C) (Z : Fin 0 → C)
    (x : A ⟶ A) (d : ∀ i, B i ⟶ B i) (e : ∀ j, Z j ⟶ Z j)
    (r : ∀ i, A ⟶ B i) (b : ∀ j, B 0 ⟶ Z j) (c : ∀ j, B j.succ ⟶ Z j)
    (h : IsIso (r 0)) (hr : x ≫ r 0 = r 0 ≫ d 0) :
    bigJFixed_equivariant_normalization B Z x d e r b c := by
  apply (bigJFixed_equivariant_normalization_iff ..).mpr
  intro σ hσ _
  apply bigJFixed_weight_single _ _ _ _ _ _ _ _ h
  rw [Preadditive.sub_comp,Preadditive.comp_sub,hr,hσ]

end HodgeAtoms.Stack
