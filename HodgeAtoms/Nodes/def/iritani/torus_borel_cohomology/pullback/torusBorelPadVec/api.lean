module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.torusBorelPadVec
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.torusBorelPadVec

public section

namespace HodgeAtoms

/-- Applying family padding gives the zero-padding of the vector at each coordinate. -/
@[blueprint "torus_borel_pad_vec_apply"]
theorem torusBorelPadVec_apply (ι : Type) {n m : ℕ} (h : n ≤ m)
    (v : TorusVectors ι n) :
    torusBorelPadVec ι h v = fun i => padNonzero h (v i) := by
  rfl

end HodgeAtoms
