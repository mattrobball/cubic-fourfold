module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Algebra
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCup_gradedMonoid_mk_smul_one
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCup_smul_one_gradedMonoid_mk

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace HodgeAtoms

section

variable (X : TopCat.{u}) (k : Type u) [CommRing k]








/-- The graded cohomology ring `⨁ₙ Hⁿ(X; k)` of `singularCohomologyGSemiring` is a graded
`k`-algebra: `r ∈ k` acts as `r` times the unit class. -/
noncomputable instance singularCohomologyGAlgebra :
    DirectSum.GAlgebra k (fun n : ℕ ↦ X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) where
  toFun :=
    { toFun := fun r ↦ r • (X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ 0
          (X.constSingularCocycle k (𝟙 _))
      map_zero' := zero_smul k _
      map_add' := fun r s ↦ add_smul r s _ }
  map_one := one_smul k _
  map_mul r s := by
    change GradedMonoid.mk (A := fun n : ℕ ↦ X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) 0 ((r * s) • (X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ 0
          (X.constSingularCocycle k (𝟙 _))) =
      GradedMonoid.mk (0 + 0) (X.singularCup k (λ_ _).inv (λ_ _).hom 0 0 (0 + 0) rfl
        (r • (X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ 0
          (X.constSingularCocycle k (𝟙 _))) (s • (X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ 0
          (X.constSingularCocycle k (𝟙 _))))
    rw [mul_smul]
    exact (singularCup_smul_one_gradedMonoid_mk X k r _).symm
  commutes r := fun ⟨_, a⟩ ↦ (singularCup_smul_one_gradedMonoid_mk X k r a).trans
    (singularCup_gradedMonoid_mk_smul_one X k r a).symm
  smul_def r := fun ⟨_, a⟩ ↦ (singularCup_smul_one_gradedMonoid_mk X k r a).symm

end

end HodgeAtoms
