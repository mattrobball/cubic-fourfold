module

public import StacksFrontier.RingTheory.Norm.BaseChangeProduct
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal

public section

open AlgebraicGeometry CategoryTheory Order
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

/-- The product of branch norms over one support commutes with extension of
its function field when the generic algebra splits into the new branch fields. -/
theorem regularSpecialization_groupedNorm {K M : Type*} [Field K] [Field M] [Algebra K M]
    {I J : Type*} [Fintype I] [Fintype J]
    (L : I → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [∀ i, FiniteDimensional K (L i)]
    (N : J → Type*) [∀ j, Field (N j)] [∀ j, Algebra M (N j)] [∀ j, FiniteDimensional M (N j)]
    (e : M ⊗[K] (∀ i, L i) ≃ₐ[M] (∀ j, N j))
    (t : ∀ i, (L i)ˣ) (s : ∀ j, (N j)ˣ)
    (he : ∀ j, e ((1 : M) ⊗ₜ[K] (fun i => (t i).val)) j = (s j).val) :
    Units.map (algebraMap K M).toMonoidHom
        (∏ i, Units.map (Algebra.norm K : L i →* K) (t i)) =
      ∏ j, Units.map (Algebra.norm M : N j →* M) (s j) := by
  apply Units.ext
  change algebraMap K M (Units.coeHom K (∏ i, Units.map (Algebra.norm K : L i →* K) (t i))) =
    Units.coeHom M (∏ j, Units.map (Algebra.norm M : N j →* M) (s j))
  rw [map_prod (Units.coeHom K), map_prod (Units.coeHom M)]
  have h := Stacks.Norm.norm_tmul_one (R := K) (A := M) (S := ∀ i, L i) (fun i => (t i).val)
  rw [← Algebra.norm_eq_of_algEquiv e, funext he, Stacks.Norm.norm_pi_apply,
    Stacks.Norm.norm_pi_apply] at h
  exact h.symm

/-- Combine all rational functions with the same image support before
computing the pushed principal cycle. -/
theorem regularSpecialization_groupedDivisor {Y : Scheme.{0}} {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] (p : J → I)
    (W : I → Scheme.{0}) [∀ i, AlgebraicGeometry.IsIntegral (W i)]
    [∀ i, IsLocallyNoetherian (W i)]
    (e : ∀ i, W i ⟶ Y) [∀ i, QuasiCompact (e i)]
    (t : ∀ j, (W (p j)).functionFieldˣ) :
    let r := fun i (j : {j // p j = i}) =>
      (show (W i).functionFieldˣ from j.property ▸ t j.val)
    (∑ j, AlgebraicCycle.map (e (p j)) height height (AlgebraicCycle.div (t j))) =
      ∑ i, AlgebraicCycle.map (e i) height height (AlgebraicCycle.div (∏ j, r i j)) := by
  intro r
  rw [← Fintype.sum_fiberwise p]
  refine Finset.sum_congr rfl fun i _ => ?_
  have add : ∀ a b : (W i).functionFieldˣ,
      AlgebraicCycle.map (e i) height height (AlgebraicCycle.div (a * b)) =
      AlgebraicCycle.map (e i) height height (AlgebraicCycle.div a) +
      AlgebraicCycle.map (e i) height height (AlgebraicCycle.div b) := by
    intro a b
    rw [AlgebraicCycle.div_mul, AlgebraicCycle.map_add]
  have group : ∀ S : Finset {j // p j = i},
      AlgebraicCycle.map (e i) height height (AlgebraicCycle.div (∏ j ∈ S, r i j)) =
      ∑ j ∈ S, AlgebraicCycle.map (e i) height height (AlgebraicCycle.div (r i j)) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, AlgebraicCycle.div_one, Finset.sum_empty]
      let f : AlgebraicCycle (W i) ℤ →+ AlgebraicCycle Y ℤ :=
        AddMonoidHom.mk' (AlgebraicCycle.map (e i) height height)
          (AlgebraicCycle.map_add (e i) height height)
      exact map_zero f
    | @insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, add, ih]
  rw [group]
  refine Finset.sum_congr rfl ?_
  rintro ⟨j, rfl⟩ _
  rfl

end HodgeAtoms
