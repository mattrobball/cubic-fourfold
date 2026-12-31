module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

/-- For every degree `i` and Chern index `j` there is a stable pair for `i` whose codimension
bound also makes it stable for `i - j` (take the codimension larger than both bounds). -/
theorem exists_stablePair_both (Z : AffineEquivariantDMStack k r) (j : ℕ) (i : ℤ) :
    ∃ b : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension,
      Z.toStackOver.chowDimension - (i - (j : ℤ)) < (b.codim : ℤ) := by
  obtain ⟨c, hc⟩ := exists_nat_gt
    (max (Z.toStackOver.chowDimension - i) (Z.toStackOver.chowDimension - (i - (j : ℤ))))
  exact ⟨mkStandardStablePair i Z.toStackOver.chowDimension c
      (lt_of_le_of_lt (le_max_left _ _) hc),
    lt_of_le_of_lt (le_max_right _ _) hc⟩

end HodgeAtoms.Stack
