module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
import all TauCeti.AlgebraicGeometry.Modules.RationalEmbedding

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IrreducibleSpace X]

/-- Evaluating a section's rational function amounts to restricting to the overlap with the
chosen trivializing open, taking its coordinate there, and then taking its generic-point germ. -/
@[blueprint "rationalFunction_apply"]
theorem rationalFunction_apply (M : X.Modules) {U : X.Opens}
    (e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U)
    (hU : Dense (U : Set X)) (V : X.Opens) [Nonempty V] [Nonempty (V ⊓ U : X.Opens)]
    (s : Γ(M, V)) :
    rationalFunction M e hU V s = X.germToFunctionField (V ⊓ U)
      (trivializationCoordinate M e (homOfLE (inf_le_right : V ⊓ U ≤ U))
        (M.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op s)) := by
  rw [trivializationCoordinate_apply]
  rfl

end AlgebraicGeometry.Scheme.Modules
