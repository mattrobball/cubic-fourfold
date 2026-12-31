module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Module.GradedModule.Internal
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading.api

@[expose] public noncomputable section

namespace HodgeAtoms


/-- The classes whose components in the degrees `k` with `k = w` vanish. -/
private def borelVanishAt {R : Type} [CommRing R] (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (w : ℤ) : Submodule R (BorelCohomologyRing Y R) where
  carrier := {x | ∀ k : ℕ, (k : ℤ) = w → x k = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy k h => by
    rw [DirectSum.add_apply, hx k h, hy k h, add_zero]
  smul_mem' := fun c x hx k h => by
    rw [DirectSum.smul_apply, hx k h, smul_zero]

/-- The degree pieces other than `w` all vanish in the degrees equal to `w`. -/
private theorem iSup_ne_le_borelVanishAt {R : Type} [CommRing R] (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (w : ℤ) :
    (⨆ (j : ℤ) (_ : j ≠ w), borelIntegerDegree (R := R) Y j) ≤ borelVanishAt (R := R) Y w := by
  refine iSup₂_le fun j hj => ?_
  intro y hy
  show ∀ k : ℕ, (k : ℤ) = w → y k = 0
  intro k hk
  exact (mem_borelIntegerDegree_iff Y j y).mp hy k (fun h => hj (h.symm.trans hk))

/-- A single component sits in the piece of its own degree. -/
private theorem of_mem_borelIntegerDegree {R : Type} [CommRing R] (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (k : ℕ)
    (v : (borelCohomology (ModuleCat.of R R) Y k : Type)) :
    DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type)) k v ∈
      borelIntegerDegree (R := R) Y (k : ℤ) := by
  classical
  rw [mem_borelIntegerDegree_iff]
  intro k' hk'
  exact DirectSum.of_eq_of_ne _ _ _ (fun h => hk' (by rw [h]))

/-- The cohomological degrees form an internal grading of `H_T^*(Y)`. -/
@[blueprint "borel_integer_degree_is_internal"]
theorem borelIntegerDegree_isInternal {R : Type} [CommRing R] (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    DirectSum.IsInternal (borelIntegerDegree (R := R) Y) := by
  classical
  let : AddCommGroup (BorelCohomologyRing Y R) := Module.addCommMonoidToAddCommGroup R
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (R := R) (M := BorelCohomologyRing Y R) (A := borelIntegerDegree (R := R) Y) ?_ ?_
  · rw [iSupIndep_def]
    intro w
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have hv := iSup_ne_le_borelVanishAt (R := R) Y w hx'
    refine DirectSum.ext fun k => ?_
    rw [DirectSum.zero_apply]
    by_cases hk : (k : ℤ) = w
    · exact (show ∀ k : ℕ, (k : ℤ) = w → x k = 0 from hv) k hk
    · exact (mem_borelIntegerDegree_iff Y w x).mp hx k hk
  · rw [eq_top_iff]
    intro x _
    rw [← DirectSum.sum_support_of x]
    refine sum_mem fun k _ => ?_
    exact Submodule.mem_iSup_of_mem (k : ℤ) (of_mem_borelIntegerDegree Y k (x k))





end HodgeAtoms
