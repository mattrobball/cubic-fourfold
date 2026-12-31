module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorTotalSpace

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Every changing-base arrow between torsors in the classifying stack
identifies the source total scheme with the pullback of the target total scheme. -/
@[blueprint "torsor_total_space_cartesian_square"]
theorem torsorTotalSpaceCartesianSquare {S : Scheme.{u}} (G : Grp (Over S))
    {x y : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck} (m : x ⟶ y) :
    let r : QuotientStackObj G.X (Over.mk (𝟙 S)) x.base := x.fiber
    let t : QuotientStackObj G.X (Over.mk (𝟙 S)) y.base := y.fiber
    IsPullback ((torsorTotalSpace G).map m).hom r.π t.π m.base := by
  intro r t
  let k : r ⟶ QuotientStack.pullbackObj m.base t := m.fiber
  have second : k.u ≫ pullback.snd t.π m.base = r.π := k.overT
  change IsPullback (k.u ≫ pullback.fst t.π m.base) r.π t.π m.base
  apply IsPullback.of_iso_pullback _ (asIso k.u) rfl second
  refine ⟨?_⟩
  calc
    (k.u ≫ pullback.fst t.π m.base) ≫ t.π = k.u ≫ pullback.fst t.π m.base ≫ t.π := Category.assoc _ _ _
    _ = k.u ≫ pullback.snd t.π m.base ≫ m.base := congrArg (k.u ≫ ·) pullback.condition
    _ = (k.u ≫ pullback.snd t.π m.base) ≫ m.base := (Category.assoc _ _ _).symm
    _ = r.π ≫ m.base := congrArg (· ≫ m.base) second

end HodgeAtoms.Stack
