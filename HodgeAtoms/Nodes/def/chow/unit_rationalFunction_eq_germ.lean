module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
import HodgeAtoms.Nodes.«def».chow.api.rationalFunction_apply
import HodgeAtoms.Nodes.«def».chow.unit_trivialization_coordinate_restrict

public section

open AlgebraicGeometry

universe u

namespace HodgeAtoms.Chow

/-- With the canonical structure-sheaf trivialization, a regular function represents its own
function-field germ. -/
@[blueprint "unit_rationalFunction_eq_germ"]
theorem rationalFunction_unit_eq_germ {W : Scheme.{u}} [IsIntegral W]
    {U : W.Opens} (hU : Dense (U : Set W)) {V : W.Opens} [Nonempty V]
    (a : Γ(W, V)) :
    AlgebraicGeometry.Scheme.Modules.rationalFunction (SheafOfModules.unit W.ringCatSheaf)
      (TauCeti.SheafOfModules.freePUnitIsoUnit (W.ringCatSheaf.over U)) hU V a =
      W.germToFunctionField V a := by
  have : Nonempty (V ⊓ U : W.Opens) := TopologicalSpace.Opens.nonempty_coeSort.mpr
    (hU.inter_open_nonempty V V.isOpen (TopologicalSpace.Opens.nonempty_coeSort.mp ‹_›))
  rw [AlgebraicGeometry.Scheme.Modules.rationalFunction_apply
    (M := SheafOfModules.unit W.ringCatSheaf)
    (U := U)
    (e := TauCeti.SheafOfModules.freePUnitIsoUnit (W.ringCatSheaf.over U))
    (hU := hU) (V := V)
    (s := a)]
  rw [HodgeAtoms.Chow.unit_trivialization_coordinate_restrict
    (W := W) (A := V ⊓ U) (U := U) (V := V)
    (CategoryTheory.homOfLE (inf_le_right : V ⊓ U ≤ U))
    (CategoryTheory.homOfLE (inf_le_left : V ⊓ U ≤ V)) a]
  exact W.presheaf.germ_res_apply
    (CategoryTheory.homOfLE (inf_le_left : V ⊓ U ≤ V)) (genericPoint W)
    (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (V ⊓ U)) a

end HodgeAtoms.Chow
