module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Module.GradedModule.Internal
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree.api

@[expose] public noncomputable section

namespace HodgeAtoms





/-- The polynomial classes whose components of total degree `w` vanish. -/
private def borelLoopVanishAt {R : Type} [CommRing R] (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (w : ℤ) :
    Submodule R (BorelLoopCohomologyRing Y R) where
  carrier := {p | ∀ n k : ℕ, (k : ℤ) + 2 * (n : ℤ) = w → (p.coeff n) k = 0}
  zero_mem' := fun n k _ => by rw [Polynomial.coeff_zero]; rfl
  add_mem' := fun {p q} hp hq n k h => by
    rw [Polynomial.coeff_add, DirectSum.add_apply, hp n k h, hq n k h, add_zero]
  smul_mem' := fun c p hp n k h => by
    change (c • p.coeff n) k = 0
    rw [DirectSum.smul_apply, hp n k h, smul_zero]

/-- The total-degree pieces other than `w` all vanish in total degree `w`. -/
private theorem iSup_ne_le_borelLoopVanishAt {R : Type} [CommRing R] (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (w : ℤ) :
    (⨆ (j : ℤ) (_ : j ≠ w), borelLoopIntegerDegree (R := R) Y j) ≤
      borelLoopVanishAt (R := R) Y w := by
  refine iSup₂_le fun j hj => ?_
  intro y hy
  show ∀ n k : ℕ, (k : ℤ) + 2 * (n : ℤ) = w → (y.coeff n) k = 0
  intro n k hk
  exact (mem_borelLoopIntegerDegree_iff Y j y).mp hy n k (fun h => hj (h.symm.trans hk))

/-- A monomial with a single homogeneous coefficient sits in the piece of its total degree. -/
private theorem monomial_of_mem_borelLoopIntegerDegree {R : Type} [CommRing R] (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (n k : ℕ)
    (v : (borelCohomology (ModuleCat.of R R) Y k : Type)) :
    Polynomial.monomial n
        (DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type)) k v) ∈
      borelLoopIntegerDegree (R := R) Y ((k : ℤ) + 2 * (n : ℤ)) := by
  classical
  rw [mem_borelLoopIntegerDegree_iff]
  intro n' k' h
  by_cases hn : n = n'
  · subst hn
    rw [Polynomial.coeff_monomial_same]
    exact DirectSum.of_eq_of_ne _ _ _ (fun hk => h (by rw [hk]))
  · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm hn)]
    rfl

/-- The total degrees form an internal grading of `H_T^*(Y; R)[z]`. -/
@[blueprint "borel_loop_integer_degree_is_internal"]
theorem borelLoopIntegerDegree_isInternal {R : Type} [CommRing R] (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    DirectSum.IsInternal (borelLoopIntegerDegree (R := R) Y) := by
  classical
  let : AddCommGroup (BorelLoopCohomologyRing Y R) := Module.addCommMonoidToAddCommGroup R
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (R := R) (M := BorelLoopCohomologyRing Y R) (A := borelLoopIntegerDegree (R := R) Y) ?_ ?_
  · rw [iSupIndep_def]
    intro w
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have hv := iSup_ne_le_borelLoopVanishAt (R := R) Y w hx'
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n => DirectSum.ext fun k => ?_)
    rw [Polynomial.coeff_zero, DirectSum.zero_apply]
    by_cases hk : (k : ℤ) + 2 * (n : ℤ) = w
    · exact (show ∀ n k : ℕ, (k : ℤ) + 2 * (n : ℤ) = w → (x.coeff n) k = 0 from hv) n k hk
    · exact (mem_borelLoopIntegerDegree_iff Y w x).mp hx n k hk
  · rw [eq_top_iff]
    intro x _
    rw [Polynomial.as_sum_support x]
    refine sum_mem fun n _ => ?_
    rw [← DirectSum.sum_support_of (x.coeff n), map_sum]
    refine sum_mem fun k _ => ?_
    exact Submodule.mem_iSup_of_mem _ (monomial_of_mem_borelLoopIntegerDegree Y n k _)


end HodgeAtoms
