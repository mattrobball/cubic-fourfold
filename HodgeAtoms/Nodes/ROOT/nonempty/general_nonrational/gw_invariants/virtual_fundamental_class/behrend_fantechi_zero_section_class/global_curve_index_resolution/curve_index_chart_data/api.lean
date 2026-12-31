module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.curve_index_chart_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.curve_index_chart_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "Cell(" A "," B ";" u "," v ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor A)
    (G := StackInGroupoids.toSchPseudofunctor B)) u v

/-- Unfolding `curveChartPresents`: `(D, p, q, α)` presents `U ×_X T` iff there is a
2-cartesian square for `f` and `t` with apex `schemeStack D`, projections `q` and
`schemeStackMap p`, and 2-cell `α`. -/
theorem curveChartPresents_iff {U X : StackInGroupoids.{0}} (f : StackInGroupoids.Hom U X)
    {D T : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack T) X) (p : D ⟶ T)
    (q : StackInGroupoids.Hom (schemeStack D) U)
    (α : Cell(schemeStack D,X; q.vcomp f,(schemeStackMap p).vcomp t)) :
    curveChartPresents f t p q α ↔
      ∃ C : TwoCartesianSquare f t,
        C.apex = (schemeStack D).toSchPseudofunctor ∧
          HEq C.fst q ∧ HEq C.snd (schemeStackMap p) ∧ HEq C.comm α :=
  Iff.rfl

end HodgeAtoms.Stack
