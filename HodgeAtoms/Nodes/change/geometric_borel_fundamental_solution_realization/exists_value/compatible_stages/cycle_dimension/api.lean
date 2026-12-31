module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_marking_symmetry.value_perm.api
import all HodgeAtoms.Nodes.«def».iritani.borel_marking_symmetry.value_perm.api
import TauCeti.Topology.KrullDimension.Basic

public section

open AlgebraicGeometry HodgeAtoms.Stack TauCeti.AlgebraicGeometry.Chow
open scoped ENat

namespace HodgeAtoms

variable {C : Type*} {n a b : ℕ} {Y B : TopCat}
    (D : FiniteBorelDescendantStage C n a b Y B) (c : C) (k : Fin n → ℕ)

/-- Each letter of the cotangent word drops the virtual dimension by one. -/
theorem stageCappedCycle_dimension :
    (stageCappedCycle D c k).1 = D.v c + a - ∑ i, (k i : ℤ) := by
  have aux (l : List (Fin n)) (z : Σ r : ℤ, rationalChowGroup (D.M c).X r) :
      (l.foldl (fun (y : Σ r : ℤ, rationalChowGroup (D.M c).X r) i =>
        ⟨y.1 - 1, D.psi c i y.1 y.2⟩) z).1 = z.1 - l.length := by
    induction l generalizing z with
    | nil => simp
    | cons i l ih =>
      rw [List.foldl_cons, ih, List.length_cons]
      push_cast
      ring
  have hlen : ((List.ofFn fun i : Fin n => List.replicate (k i) i).flatten).length =
      ∑ i, k i := by
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => List.length_replicate
  dsimp only [stageCappedCycle]
  rw [aux, hlen, Nat.cast_sum]

/-- Above the dimension of the target the evaluation pushforward already vanishes in Chow. -/
theorem stageEvaluationCycle_zero_of_dimension (t : ℕ)
    (ht : (stageCappedCycle D c k).1 = (t : ℤ))
    (hd : topologicalKrullDim D.P.left < (t : WithBot ℕ∞)) :
    stageEvaluationCycle D c k t ht = 0 := by
  let _ := D.noetherian
  have hz (x : ChowGroup D.P.left (t : ℤ)) : x = 0 := by
    obtain ⟨α, rfl⟩ := cycleClass_surjective x
    have he : α = 0 := by
      apply Subtype.ext
      apply Function.locallyFinsuppWithin.ext
      intro p
      apply apply_eq_zero_of_notMem_pointsOfDimension α.property
      intro hp
      obtain ⟨m, hm, he⟩ := mem_pointsOfDimension.mp hp
      obtain rfl : m = t := by exact_mod_cast he
      have h := TauCeti.height_le_topologicalKrullDim p
      rw [hm] at h
      exact hd.not_ge (by exact_mod_cast h)
    rw [he, map_zero]
  have hz' (x : TensorProduct ℤ ℚ (ChowGroup D.P.left (t : ℤ))) : x = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul q z => rw [hz z, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  dsimp only [stageEvaluationCycle]
  exact (congrArg _ (hz' _)).trans (map_zero _)

end HodgeAtoms
