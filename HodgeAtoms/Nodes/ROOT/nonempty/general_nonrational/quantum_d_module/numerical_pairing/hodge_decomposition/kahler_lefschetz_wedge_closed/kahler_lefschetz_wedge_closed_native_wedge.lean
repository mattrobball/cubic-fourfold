module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.to_tau_ceti_smooth_form
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.wedge_algebra.fibre_wedge_eq_paired_wedge
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.wedge_algebra_public.wedgeAlgebra

public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Transport the shuffle-normalized wedge in every pair of degrees to the native smooth wedge. -/
@[blueprint "kahler_lefschetz_wedge_closed.native_wedge"]
theorem kahlerLefschetzWedgeClosed_nativeWedge
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] {k l : ℕ}
    (a : (complexValuedForms I M).1 k) (b : (complexValuedForms I M).1 l) :
    toTauCetiSmoothForm I M (k + l) ((wedgeAlgebra I M).1 k l a b) =
      TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
        (toTauCetiSmoothForm I M k a) (toTauCetiSmoothForm I M l b) := by
  apply Subtype.ext
  funext x
  change ((wedgeAlgebra I M).1 k l a b).1 x =
    (TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
      (toTauCetiSmoothForm I M k a) (toTauCetiSmoothForm I M l b)).1 x
  rw [(wedgeAlgebra I M).2.1 k l a b x, TauCeti.SmoothForm.coe_wedgeWith,
    TauCeti.RoughForm.wedgeWith_apply']
  exact fibreWedge_eq_pairedWedge E _ _

end HodgeAtoms
