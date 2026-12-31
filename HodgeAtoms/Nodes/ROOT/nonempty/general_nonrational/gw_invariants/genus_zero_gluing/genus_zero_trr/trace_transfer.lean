module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.RealizationBlockAction

public section

open CategoryTheory Stacks.WeilCohomology
open Stacks.WeilCohomology.SmoothProjectiveScheme Stacks.WeilCohomology.WeilData

namespace HodgeAtoms

/-- Trace base change for a node map against an arbitrary class on the other branch.
The inserted class on L is allowed to be inhomogeneous. -/
@[blueprint "HodgeAtoms.trrTrace_transfer"]
theorem trrTrace_transfer {k F : Type*} [Field k] [Field F] {W : WeilData k F}
    (hBa : W.KunnethIsomorphism) (hK : W.KunnethTrace)
    {L Y Z : (SmoothProjectiveScheme k).FullSubcategory} {d e f : ℕ}
    (hL : IsNonemptyEquidimensional L d) (hY : IsNonemptyEquidimensional Y e)
    (hZ : IsNonemptyEquidimensional Z f) (a : L ⟶ Y)
    (u : W.H L) (v : W.H Y)
    (hu : ∀ y, W.traceProj Y e hY (v * y) = W.traceProj L d hL (u * W.pull a y))
    (b : W.H (SmoothProjectiveScheme.prod Y Z)) :
    W.traceProj (SmoothProjectiveScheme.prod L Z) (d + f) (isNonemptyEquidimensional_prod hL hZ)
        (W.pull (fst L Z) u * W.pull (prodLift (fst L Z ≫ a) (snd L Z)) b) =
      W.traceProj (SmoothProjectiveScheme.prod Y Z) (e + f) (isNonemptyEquidimensional_prod hY hZ)
        (W.pull (fst Y Z) v * b) := by
  obtain ⟨t, rfl⟩ := (hBa Y Z).2 b
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => simp only [map_add, mul_add, ht, ht']
  | tmul y z =>
    have key : W.pull (fst L Z) u *
        W.pull (prodLift (fst L Z ≫ a) (snd L Z)) (W.pull (fst Y Z) y * W.pull (snd Y Z) z) =
        W.pull (fst L Z) (u * W.pull a y) * W.pull (snd L Z) z := by
      simp only [map_mul, pull_pull, prodLift_fst, prodLift_snd, mul_assoc]
    rw [kunnethMap_tmul, key, traceProj_pull_fst_mul_pull_snd hK hL hZ,
      ← mul_assoc, ← map_mul, traceProj_pull_fst_mul_pull_snd hK hY hZ, hu]

end HodgeAtoms
