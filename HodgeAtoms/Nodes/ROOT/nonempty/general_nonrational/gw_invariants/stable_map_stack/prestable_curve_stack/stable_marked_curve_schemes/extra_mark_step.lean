module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.extra_mark_step.universal_family

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- One induction step in the construction of the moduli scheme of stable genus-zero marked
curves: from a universal stable `r`-marked curve over a scheme `M` locally of finite
presentation over `S`, produce a scheme `M'` locally of finite presentation over `S` carrying
a universal stable `(r + 1)`-marked curve. The new moduli scheme is the total curve of the
universal family, the new universal curve is obtained by adding the diagonal section as a
new marking after stabilizing, and forgetting the last marking contracts the components that
become unstable. -/
@[blueprint "stable_marked_curve_extra_mark_step"]
theorem exists_universalStableMarkedCurve_succ {S : Scheme.{u}} {r : ℕ} (hr : 3 ≤ r)
    (M : Over S) [LocallyOfFinitePresentation M.hom] (U : universalStableMarkedCurve M r) :
    ∃ M' : Over S, LocallyOfFinitePresentation M'.hom ∧
      Nonempty (universalStableMarkedCurve M' (r + 1)) := by
  obtain ⟨hlfp, hU⟩ := exists_universalStableMarkedCurve_succ_total hr M U
  exact ⟨Over.mk (U.family.obj.of.obj.curve.toBase ≫ M.hom), hlfp, hU⟩

end HodgeAtoms.Stack
