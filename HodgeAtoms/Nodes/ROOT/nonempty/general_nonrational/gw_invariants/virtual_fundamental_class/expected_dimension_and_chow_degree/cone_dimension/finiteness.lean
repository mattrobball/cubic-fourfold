module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_scheme_cotangent_degree_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_chart_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The cotangent model of every relative cone embedding chart is finite locally free. -/
theorem isFiniteLocallyFree_cotangent_of_chartCotangentDifferential
    {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
    {B : Scheme.{u}} {pX : StackInGroupoids.Hom X (schemeStack B)}
    (M : CotangentNormalSheafCharts p pX) (c : RelativeConeEmbeddingChart p) :
    Scheme.Modules.isFiniteLocallyFree c.U (M.cotangent c).obj := by
  have h := M.cotangentModel c
  have hV := congrArg Sigma.fst h.eq_model
  have aux : ∀ {Q : c.P.Modules → Prop}
      (H : ∃ Ω : c.P.Modules, Scheme.Modules.isFiniteLocallyFree c.P Ω ∧ Q Ω),
      Scheme.Modules.isFiniteLocallyFree c.U ((Scheme.Modules.pullback c.i).obj H.choose) := by
    intro Q H
    have := ((FiniteLocallyFreeSheaf.pullback c.i).obj
      ⟨H.choose, H.choose_spec.1⟩).property
    rwa [FiniteLocallyFreeSheaf.pullback_obj_obj] at this
  refine Eq.mpr (congrArg (Scheme.Modules.isFiniteLocallyFree c.U) hV) ?_
  exact aux _

end HodgeAtoms.Stack
