module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.Convex.RegionBetween
public import TauCeti.Analysis.Convex.SimplicialComplex.Rectilinear

public section

open Set Topology

namespace HodgeAtoms

/-- Vertical interpolation between the heights `F ≤ G` along the parameter given by the
position between `a` and `b`: at a point where `a = b` it returns the lower height `F`. -/
noncomputable def vertInterp {E : Type*} (F G a b : E → ℝ) (p : E × ℝ) : E × ℝ :=
  (p.1, if a p.1 = b p.1 then F p.1
    else F p.1 + (p.2 - a p.1) / (b p.1 - a p.1) * (G p.1 - F p.1))

end HodgeAtoms
