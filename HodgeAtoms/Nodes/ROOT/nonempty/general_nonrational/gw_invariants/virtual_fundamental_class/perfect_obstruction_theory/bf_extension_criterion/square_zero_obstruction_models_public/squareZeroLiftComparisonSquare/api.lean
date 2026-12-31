module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftComparisonSquare
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftComparisonSquare

/-!
# The components of the restriction comparison of lifting diagrams
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Fibre" X:max T:max => (StackInGroupoids.toSchPseudofunctor X).obj (.mk (op T))

variable {X S : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'}
  {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b) (p : StackInGroupoids.Hom X S) (x : Fibre X T')

/-- The first component of the restriction comparison is the comparison of the two restrictions. -/
theorem squareZeroLiftComparisonRestrictionIso_hom_app_fst :
    ((squareZeroLiftComparisonRestrictionIso w p).hom.app x).fst =
      (squareZeroRestrictionSquareIso X w).hom.app x := by
  exact rfl

/-- The second component of the restriction comparison is the naturality of `p` along `b`. -/
theorem squareZeroLiftComparisonRestrictionIso_hom_app_snd :
    ((squareZeroLiftComparisonRestrictionIso w p).hom.app x).snd =
      (p.naturality b.op.toLoc).inv.toNatTrans.app x := by
  exact rfl

/-- The first component of the inverse restriction comparison. -/
theorem squareZeroLiftComparisonRestrictionIso_inv_app_fst :
    ((squareZeroLiftComparisonRestrictionIso w p).inv.app x).fst =
      (squareZeroRestrictionSquareIso X w).inv.app x := by
  exact rfl

/-- The second component of the inverse restriction comparison. -/
theorem squareZeroLiftComparisonRestrictionIso_inv_app_snd :
    ((squareZeroLiftComparisonRestrictionIso w p).inv.app x).snd =
      (p.naturality b.op.toLoc).hom.toNatTrans.app x := by
  exact rfl

end HodgeAtoms.Stack
