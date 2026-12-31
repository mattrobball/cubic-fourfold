module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
public import TauCeti.Algebra.Module.GradedModule.Internal
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading_public.degree_indep
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading_public.degree_span

public noncomputable section

namespace HodgeAtoms

/-- The degree-`w` part of torus-equivariant Borel cohomology. -/
def torusBorelDegree (ι Y : Type) [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] (w : ℤ) :
    Submodule ℂ (torusBorelCohomology ι Y) where
  carrier := {x | ∀ (n k : ℕ), (k : ℤ) ≠ w → (x.val n) k = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun {x y} hx hy n k h => by
    change (x.val n + y.val n) k = 0
    rw [DirectSum.add_apply, hx n k h, hy n k h, add_zero]
  smul_mem' := fun c x hx n k h => by
    change (c • x.val n) k = 0
    rw [DirectSum.smul_apply, hx n k h, smul_zero]

/-- The cohomological degrees form an internal grading of torus-equivariant Borel cohomology. -/
@[blueprint "torus_borel_degree_is_internal"]
theorem torusBorelDegree_isInternal (ι Y : Type) [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] :
    DirectSum.IsInternal (torusBorelDegree ι Y) := by
  have hD : ∀ (w : ℤ) (x : torusBorelCohomology ι Y),
      x ∈ torusBorelDegree ι Y w ↔ ∀ (n k : ℕ), (k : ℤ) ≠ w → (x.val n) k = 0 :=
    fun _ _ => Iff.rfl
  exact ⟨torusBorelDegree_coe_injective ι Y _ hD, torusBorelDegree_coe_surjective ι Y _ hD⟩

/-- Membership in a pure-degree subspace of torus-equivariant Borel cohomology, componentwise. -/
@[blueprint "torus_borel_degree_mem_iff"]
theorem torusBorelDegree_mem_iff (ι Y : Type) [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
    {w : ℤ} {x : torusBorelCohomology ι Y} :
    x ∈ torusBorelDegree ι Y w ↔ ∀ (n k : ℕ), (k : ℤ) ≠ w → (x.val n) k = 0 :=
  Iff.rfl

/-- The internal grading of torus-equivariant Borel cohomology by cohomological degree.
`ℂ` is the coefficient ring of `torusBorelCohomology` (and of the torus `(ℂˣ)^ι`), not a
specialization of `TauCeti.InternalGrading ℂ _ ℤ`, which is general over any ring. -/
@[blueprint "torus_borel_grading"]
def torusBorelGrading (ι Y : Type) [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] :
    TauCeti.InternalGrading ℂ (torusBorelCohomology ι Y) ℤ :=
  ⟨torusBorelDegree ι Y, torusBorelDegree_isInternal ι Y⟩

/-- The product of a class of pure degree `a` and a class of pure degree `b` has pure
degree `a + b`. -/
@[blueprint "torus_borel_degree_mul_mem"]
theorem torusBorelDegree_mul_mem (ι Y : Type) [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
    {a b : ℤ} {x y : torusBorelCohomology ι Y}
    (hx : x ∈ torusBorelDegree ι Y a) (hy : y ∈ torusBorelDegree ι Y b) :
    x * y ∈ torusBorelDegree ι Y (a + b) := by
  classical
  rw [torusBorelDegree_mem_iff] at hx hy ⊢
  intro n k hk
  change (x.val n * y.val n) k = 0
  rw [DirectSum.mul_eq_sum_support_ghas_mul, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hpx := DFinsupp.mem_support_iff.mp (Finset.mem_product.mp hp).1
  have hpy := DFinsupp.mem_support_iff.mp (Finset.mem_product.mp hp).2
  have ha : (p.1 : ℤ) = a := by
    by_contra hne
    exact hpx (hx n p.1 hne)
  have hb : (p.2 : ℤ) = b := by
    by_contra hne
    exact hpy (hy n p.2 hne)
  exact DirectSum.of_eq_of_ne _ _ _ (by
    intro h
    apply hk
    rw [h, Nat.cast_add, ha, hb])

end HodgeAtoms
