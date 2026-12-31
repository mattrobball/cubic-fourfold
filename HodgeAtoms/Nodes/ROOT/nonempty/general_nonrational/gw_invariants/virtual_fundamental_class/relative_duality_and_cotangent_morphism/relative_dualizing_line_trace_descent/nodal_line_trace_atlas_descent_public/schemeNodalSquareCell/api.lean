module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.schemeNodalSquareCell
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.schemeNodalSquareCell
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u v u₁ v₁

theorem schemeNodalSquareCell_eq {C T C' T' : Scheme.{u}}
    {p : C ⟶ T} {r : C' ⟶ T'} {g : T' ⟶ T} {k : C' ⟶ C}
    (sq : IsPullback k r p g) :
    schemeNodalSquareCell sq = HodgeAtoms.Stack.schemeStackSquareCell p g r k sq := by
  unfold schemeNodalSquareCell
  rfl


/-- Unfolding of the canonical 2-cell on representable stacks attached to a
Cartesian square of schemes. -/
theorem schemeStackSquareCell_eq {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g) :
    HodgeAtoms.Stack.schemeStackSquareCell f g f' g' sq =
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C').toSchPseudofunctor)
        (G := (schemeStack S).toSchPseudofunctor))
        ((schemeStackMap g').vcomp (schemeStackMap f))
        ((schemeStackMap f').vcomp (schemeStackMap g))
        ((schemeStackMap_comp_eq g' f).symm.trans
          ((congrArg schemeStackMap sq.w).trans (schemeStackMap_comp_eq f' g))) := by
  unfold HodgeAtoms.Stack.schemeStackSquareCell
  rfl

end HodgeAtoms
