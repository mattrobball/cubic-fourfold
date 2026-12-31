module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.moduli_dimension_induction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.of_moduli_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_scheme_smooth_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.nodal_deformations_and_dimension.universal_stable_marked_curve_smooth

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Over an algebraically closed field, the stack of genus-zero prestable curves with `n`
markings has dimension `n - 3` at every geometric point. -/
@[blueprint "prestable_curve_stack_relative_dimension"]
theorem prestableCurveStack_relativeDimension (n : ℕ) (K : Type u) [Field K] [IsAlgClosed K]
    (hG : ∀ T : (Over (Spec (CommRingCat.of K)))ᵒᵖ,
      IsGroupoid ((prestableCurveStack n (Spec (CommRingCat.of K))).obj ⟨T⟩))
    (hS : (prestableCurveStack n (Spec (CommRingCat.of K))).IsStack
      (Scheme.fppfTopology.over (Spec (CommRingCat.of K))))
    (x : GeometricPoint
      (StackOver.ofSlice (prestableCurveStack n (Spec (CommRingCat.of K))) hG hS).X) :
    HasDimensionAt (StackOver.ofSlice (prestableCurveStack n (Spec (CommRingCat.of K))) hG hS) x
      ((n : ℤ) - 3) := by
  classical
  refine prestableCurveStack_relativeDimension_of_smooth n K hG hS x ?_
  intro r hr M U
  haveI hSmooth : Smooth M.hom := universalStableMarkedCurve_smooth r hr M U
  have hdim := universalStableMarkedCurve_topologicalKrullDimAt r hr M U
  have hpure : TauCeti.AlgebraicGeometry.PureRelativeDimension (r - 3) M.hom :=
    pureRelativeDimension_of_field_of_forall_topologicalKrullDimAt_eq M.hom hdim
  exact (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
    M.hom).mpr ⟨hSmooth, hpure⟩

end HodgeAtoms.Stack
