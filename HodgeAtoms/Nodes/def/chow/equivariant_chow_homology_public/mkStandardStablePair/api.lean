module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair

public section

namespace HodgeAtoms.Stack

universe u

/-- There are stable pairs of arbitrarily large codimension. -/
theorem exists_stablePair_codim_gt {k : Type u} [Field k] {r : ℕ} (v d n : ℤ) :
    ∃ b : EdidinGrahamStablePair (K := k) r v d, n < (b.codim : ℤ) := by
  have hc : d - v < (((max (d - v) n + 1).toNat : ℕ) : ℤ) := by omega
  refine ⟨mkStandardStablePair v d (max (d - v) n + 1).toNat hc, ?_⟩
  change n < (((max (d - v) n + 1).toNat : ℕ) : ℤ)
  omega

end HodgeAtoms.Stack
