module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular

/-!
# Regular cone complexes with integral structure

A regular cone complex is cone complex data (`HodgeAtoms.PreConeComplex`) satisfying the laws
`HodgeAtoms.PreConeComplex.IsRegular`. The cone of a cell `c` is the positive orthant of
`K.rays c → ℝ` with its lattice `K.rays c → ℤ`, and `K.faceLE d c` says that the cone of `d` is
the face of the cone of `c` spanned by the rays of `d`. This is a conical polyhedral complex with
integral structure all of whose cones are regular (KKMS, Toroidal Embeddings I, Ch. II, §1).
-/

public section

namespace HodgeAtoms

universe u

/-- A regular cone complex: cone complex data together with the finiteness and face laws. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex"]
structure ConeComplex extends PreConeComplex.{u} where
  /-- The data satisfies the finiteness and face laws. -/
  isRegular : toPreConeComplex.IsRegular

end HodgeAtoms
