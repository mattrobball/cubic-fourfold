module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms.BlowupCoefficientRings

/-- The dual of the free rank-two sheaf of modules on `Spec K`: the internal Hom of the free
sheaf on two generators into the structure sheaf. This is a pure renaming of that term, kept
transparent (`abbrev`) so that the dual-free basis comparison and quasi-coherence instance for
the internal Hom apply to it directly. -/
@[blueprint "exceptional_fiber_dual_free_rank_two"]
noncomputable abbrev exceptionalFiberDualFreeRankTwo (K : Type) [Field K] :
    (Spec (CommRingCat.of K)).Modules :=
  (ihom (SheafOfModules.free
      (R := TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf)
      (Fin 2))).obj
    (𝟙_ (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf)))

end HodgeAtoms.BlowupCoefficientRings
