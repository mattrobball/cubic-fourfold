module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total
import all HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass

public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- In nonnegative degree the total class is the class in `H_{2k}`. In negative degree it is zero. -/
@[blueprint "projective_cycle_class_total_apply"]
theorem projectiveCycleClassTotal_apply
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))] :
    (∀ (k : ℕ) (z : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (Int.ofNat k))),
      projectiveCycleClassTotal X (Int.ofNat k) z =
        DirectSum.lof ℚ ℕ (fun i => ↥(Homology ℚ (TopCat.of (ComplexPoint X)) i)) (2 * k)
          (projectiveCycleClass X (Int.ofNat k) z)) ∧
    ∀ (k : ℕ) (z : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (Int.negSucc k))),
      projectiveCycleClassTotal X (Int.negSucc k) z = 0 := by
  exact ⟨fun _ _ => by rfl, fun _ _ => by rfl⟩

end HodgeAtoms
