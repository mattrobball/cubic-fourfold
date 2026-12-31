module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation

@[expose] public section

open CategoryTheory

universe u

namespace HodgeAtoms

/-- In the Borel stage `n`, the classes `[v, y]` whose vector `v` vanishes in its first `n`
coordinates, so that only the last coordinate is nonzero. -/
@[blueprint "finite_model_last_point_locus"]
def finiteModelLastPointLocus (Y : Type u) [TopologicalSpace Y] [MulAction ℂˣ Y] (n : ℕ) :
    Set (borelApproximation Y n) :=
  {x | ∃ (e : ↥(Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ))) (y : Y),
    x = (TauCeti.BalancedProduct.mk ℂˣ e y : borelApproximation Y n) ∧ ∀ i : Fin (n + 1), i.val < n → e.val i = 0}

end HodgeAtoms
