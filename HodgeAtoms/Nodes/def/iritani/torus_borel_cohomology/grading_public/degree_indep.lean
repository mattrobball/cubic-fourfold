module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology

public section

namespace HodgeAtoms

/-- Subspaces of torus-equivariant Borel cohomology of pure degree have direct sum mapping
injectively to it. -/
@[blueprint "torus_borel_degree_indep"]
theorem torusBorelDegree_coe_injective (ι Y : Type) [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
    (D : ℤ → Submodule ℂ (torusBorelCohomology ι Y))
    (hD : ∀ (w : ℤ) (x : torusBorelCohomology ι Y),
      x ∈ D w ↔ ∀ (n k : ℕ), (k : ℤ) ≠ w → (x.val n) k = 0) :
    Function.Injective (DirectSum.coeAddMonoidHom D) := by
  classical
  have key : ∀ (f : DirectSum ℤ fun w => D w) (n k : ℕ),
      ((DirectSum.coeAddMonoidHom D f).val n) k = ((f k : torusBorelCohomology ι Y).val n) k := by
    intro f n k
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
    have e1 : ∀ s : Finset ℤ, ((∑ w ∈ s, (f w : torusBorelCohomology ι Y)).val n) k =
        ∑ w ∈ s, ((f w : torusBorelCohomology ι Y).val n) k := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        rfl
    rw [e1, Finset.sum_eq_single (k : ℤ)]
    · intro v _ hv
      exact (hD v _).mp (f v).2 n k (Ne.symm hv)
    · intro hk
      rw [DFinsupp.notMem_support_iff.mp hk]
      rfl
  intro f g h
  ext w : 1
  refine Subtype.ext (Subtype.ext (funext fun n => DirectSum.ext fun k => ?_))
  change ((f w : torusBorelCohomology ι Y).val n) k = ((g w : torusBorelCohomology ι Y).val n) k
  by_cases hk : (k : ℤ) = w
  · subst hk
    rw [← key f n k, ← key g n k, h]
  · rw [(hD w _).mp (f w).2 n k hk, (hD w _).mp (g w).2 n k hk]

end HodgeAtoms
