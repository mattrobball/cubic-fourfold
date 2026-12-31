module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.prestable_curve_stack_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.slice_restriction_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.pot_of_comparison

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.stable_map_relabeling_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.slice_comparison

import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.coherent_slice_comparison
public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
/-- Choose obstruction data on the same square on which the target lift admits relabelings. -/
theorem relabelDataOfCanonicalComparison
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
          (tautologicalCurve Y n β).1))
    (eAbs : HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
        (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (b₀ : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ))))
    (hp₀ : p.vcomp b₀ = (stableMapDMRealization Y n β).toBase)
    (hq₀ : q.vcomp b₀ = h)
    (hdim : IsAlgebraicStack B →
      SmoothAlgebraicStackOfDimension (⟨B, b₀⟩ : StackOver (Spec (.of ℂ))) ((n : ℤ) - 3))
    (hcmp : cotangentObstructionComparisonOnTests Y n β p q h iU eAbs)
    (hr : ∀ F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme),
      IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F →
      Nonempty (StableMapRelabelingData Y n β σ b₀ h p q F (twoFibreProductComm p q))) :
      ∃ D : StableMapRelativePOTData (U := twoFibreProductStack p q)
          Y.structureMap ((n : ℤ) - 3) (stableMapDMRealization Y n β) p q
          (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
          (twoFibreProductComm p q)
          (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F),
        D.h = h ∧ IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs D.F ∧
          Nonempty (StableMapRelabelingData Y n β σ D.b D.h p q D.F (twoFibreProductComm p q)) := by
  have hd := stableMapRelativePOT_of_comparison Y n β p q h iU eAbs b₀ hp₀ hq₀ hdim hcmp
  refine hd.elim fun D hD => ?_
  refine ⟨D, hD.2.1, hD.2.2, ?_⟩
  rw [hD.1, hD.2.1]
  exact hr D.F hD.2.2

end HodgeAtoms.Stack
