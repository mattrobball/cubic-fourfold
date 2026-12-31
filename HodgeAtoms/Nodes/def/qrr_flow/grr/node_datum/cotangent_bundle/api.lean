module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

/-- The marked cotangent bundle is characterized by its ranks and its étale comparison. -/
theorem QrrFlowGRRCotangentBundle_iff (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y)) (i : Fin n)
    (L : StackFiniteLocallyFreeModule M(Y,n,β).X) :
  QrrFlowGRRCotangentBundle Y n β i L ↔
  let hM := (stableMapDMRealization_dm Y n β).1
  let p := chosenStableMapMarkedCotangentPresentation Y n β hM
  (∀ x t, (L.pullback x).rank t = 1) ∧
    Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale L) ≅ stackSectionCotangentModule hM p.hU p.π (p.σ i)) := Iff.rfl

end HodgeAtoms
