module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_cocycle.normalized_comparison_comp

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The normalized determinant comparisons compose under the canonical pullback isomorphism.
The same equation holds after any further étale pullback. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_cocycle"]
theorem local_orientation_comparison_cocycle
    {S C : Scheme.{u}}
    (f : C ⟶ S) [TauCeti.AlgebraicGeometry.PrestableFamily f]
    (A B D : LCICurveChart f)
    (r : B.W ⟶ A.W) (s : D.W ⟶ B.W) [Etale r] [Etale s]
    (hr : r ≫ A.e = B.e) (hs : s ≫ B.e = D.e) :
    let L (P : LCICurveChart f) :=
      letI := P.smooth
      localDeterminantLine P.p P.i P.d P.smooth P.positive P.regular P.conormalRank
    let θr := (local_orientation_comparison_exists f A B r hr).exists.choose
    let θs := (local_orientation_comparison_exists f B D s hs).exists.choose
    let θsr := (local_orientation_comparison_exists f A D (s ≫ r)
      (by rw [Category.assoc, hr, hs])).exists.choose
    let composite := ((Scheme.Modules.pullbackComp s r).app (L A)).symm ≪≫
      (Scheme.Modules.pullback s).mapIso θr ≪≫ θs
    θsr = composite ∧
      ∀ {V : Scheme.{u}} (t : V ⟶ D.W) [Etale t],
        (Scheme.Modules.pullback t).mapIso θsr = (Scheme.Modules.pullback t).mapIso composite := by
  intro L θr θs θsr composite
  have h : θsr = composite :=
    (local_orientation_comparison_exists f A D (s ≫ r)
      (by rw [Category.assoc, hr, hs])).unique
      (local_orientation_comparison_exists f A D (s ≫ r)
        (by rw [Category.assoc, hr, hs])).exists.choose_spec
      (normalizedLCIChartComparison_comp r s hr hs θr θs
        (local_orientation_comparison_exists f A B r hr).exists.choose_spec
        (local_orientation_comparison_exists f B D s hs).exists.choose_spec)
  exact ⟨h, fun t _ => congrArg (fun e => (Scheme.Modules.pullback t).mapIso e) h⟩

end HodgeAtoms
