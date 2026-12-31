module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change_slice_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
/-- Transport a slice inclusion along the identification of the stable-map realization with
the slice extension of its defining subcategory. -/
theorem stableMapTransfer_isSliceInclusion_cast
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (hP : sliceExtension (degreeStableMapProperty Y n β).fullsubcategory =
      (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (i : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory))
    (hi : IsSliceInclusion.{1, 0, 0, 1}
      (degreeStableMapProperty Y n β).fullsubcategory i) :
    IsSliceInclusion.{1, 0, 0, 1}
      (degreeStableMapProperty Y n β).fullsubcategory
      (Eq.rec (motive := fun X _ =>
        (degreeStableMapProperty Y n β).fullsubcategory ⟶
          (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp X) i hP) := by
  cases hP
  exact hi


end HodgeAtoms.Stack
