module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.support_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.boundary_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.node_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_splitting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.boundary_exists.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.trr_marks
public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

open Stack

open scoped Classical

open TauCeti.AlgebraicGeometry.Chow (ChowGroup)

set_option backward.isDefEq.respectTransparency false

/-- The first cotangent class on the virtual cycle before other powers or evaluation. -/
@[blueprint "HodgeAtoms.trrFirstPsi_boundary"]
theorem trrFirstPsi_boundary
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (s : ℕ) (hβ : β ∈ projectiveEffectiveCurveHomology Y.over)
    (D : Finset (AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)))
    (hD : ∀ δ, δ ∈ D ↔ δ ∈ projectiveEffectiveCurveHomology Y.over ∧
      β - δ ∈ projectiveEffectiveCurveHomology Y.over) :
    ∃ Z : (AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) →
        Finset (Fin s) → ∀ m : ℤ, rationalChowGroup (stableMapDMRealization Y (s + 3) β).X m,
      (∀ δ ∈ D, ∀ I ∈ (Finset.univ : Finset (Finset (Fin s))).filter
        (fun I => δ ≠ 0 ∨ 3 ≤ I.card + 2), trrBoundaryCycle Y β δ I (Z δ I)) ∧
      stableMapPsiPowerStep Y (s + 3) β 0 (fun m => virtualFundamentalClass Y (s + 3) β m) =
        ∑ δ ∈ D, ∑ I ∈ (Finset.univ : Finset (Finset (Fin s))).filter
          (fun I => δ ≠ 0 ∨ 3 ≤ I.card + 2), Z δ I := by
  choose e el er using fun I : Finset (Fin s) => trrMarks_exists I
  have cut (δ) (I : Finset (Fin s)) := oneNodeCut_exists Y δ (β - δ) β (add_sub_cancel δ β)
    (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) (e I)
  let C (δ) (I : Finset (Fin s)) := Classical.choice (cut δ I)
  exact ⟨fun δ I => (C δ I).push (C δ I).splitClass,
    fun δ _ I _ => (C δ I).trrBoundaryCycle Y β δ I (e I) (el I) (er I),
    trrFirstPsi_nodeSum Y β s hβ D hD e el er C _
      fun δ I => (C δ I).splitClass_isNodeClass (add_sub_cancel δ β)⟩

end HodgeAtoms
