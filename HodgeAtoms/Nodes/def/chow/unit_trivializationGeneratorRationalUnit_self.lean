module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
import HodgeAtoms.Nodes.«def».chow.api.rationalFunction_apply

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace Topology

universe u

namespace HodgeAtoms.Chow

/-- Reading a trivialization's distinguished basis section against the same trivialization gives
the unit rational function. -/
@[blueprint "unit_trivializationGeneratorRationalUnit_self"]
theorem trivializationGeneratorRationalUnit_self {W : Scheme.{u}} [IsIntegral W]
    (M : W.Modules) [SheafOfModules.isInvertible W M] {U : W.Opens} [Nonempty U]
    (e : _root_.SheafOfModules.free (R := W.ringCatSheaf.over U) PUnit ≅ M.over U)
    (hU : Dense (U : Set W)) :
    AlgebraicGeometry.Scheme.Modules.trivializationGeneratorRationalUnit M e hU e = 1 := by
  have : Nonempty (U ⊓ U : W.Opens) := Opens.nonempty_coeSort.mpr
    (hU.inter_open_nonempty U U.isOpen (Opens.nonempty_coeSort.mp ‹Nonempty U›))
  apply Units.ext
  rw [AlgebraicGeometry.Scheme.Modules.coe_trivializationGeneratorRationalUnit]
  have hrat := AlgebraicGeometry.Scheme.Modules.rationalFunction_apply
    (M := M) (e := e) (hU := hU) (V := U)
    (s := AlgebraicGeometry.Scheme.Modules.trivializationGenerator M e)
  rw [hrat]
  simp

end HodgeAtoms.Chow
