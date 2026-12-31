module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_slice_clauses

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_slice_clauses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.slice_pot
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_pot
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.projection_cell_genusZero_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.projection_cell_nodal_spread
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.projection_cell_fppf_descent
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u₁ u₂

/-- Compare slice classes on a common base with isomorphic curve maps. -/
theorem StableMapSliceClauses.eq_of_iso_squares
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p p' : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q q' : StackInGroupoids.Hom C B)
    (eq : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := C.toSchPseudofunctor) (G := B.toSchPseudofunctor)) q q')
    {z z' : RationalChowDegreeFamily (stableMapDMRealization Y n β).X}
    (hz : StableMapSliceClauses Y d n β z p q)
    (hz' : StableMapSliceClauses Y d n β z' p' q') :
    z = z' := by
  rw [StableMapSliceClauses_def] at hz hz'
  refine IsVirtualFundamentalClassOnSlice.eq_of_pot_comparison Y d n β
    (stableMapDMRealization Y n β) p p' q q' _ _ _ _ _ _ _ _ hz hz' ?_
  intro D D'
  refine universal_lift_pot_of_inertia_descent Y n β p p' q q' eq D D' ?_
  intro π M δ
  have hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β) := ⟨D'.hM, D'.hSep, D'.hFT⟩
  have hf := universalStableMapLift_genusZeroFibres Y n β p' q' D'.hM D'.hU D'.h D'.F D'.valid.1 D'.hc
  exact projection_cell_fppf_descent (M := stableMapDMRealization Y n β)
    (U := twoFibreProductStack p' q') (B := B) _ _ _ δ D'.hc
    (projection_cell_nodal_spread (M := stableMapDMRealization Y n β)
      (U := twoFibreProductStack p' q') (B := B) _ _ _ δ hM D'.hU D'.hB D'.hc
      (projection_cell_genusZero_points (M := stableMapDMRealization Y n β)
        (U := twoFibreProductStack p' q') (B := B) _ _ _ δ hM D'.hU D'.hB hf))

end HodgeAtoms.Stack
