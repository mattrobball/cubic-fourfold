module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Algebra
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCup_gradedMonoid_mk_assoc
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCup_gradedMonoid_mk_one
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCup_one_gradedMonoid_mk

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace HodgeAtoms

section

variable (X : TopCat.{u}) (k : Type u) [CommRing k]





/-- **The graded cohomology ring of a space** (G1). The singular cohomology groups
`Hⁿ(X; k)` of a space `X` with coefficients in a commutative ring `k` (Tau Ceti's
`TopCat.singularCohomology` with coefficients `ModuleCat.of k k`, the monoidal unit of `ModuleCat k`) form a graded
semiring: the product of `a ∈ Hᵖ` and `b ∈ H^q` is the Tau Ceti cup product
`TopCat.singularCup` along the left unitor, the unit is the class of the constant `0`-cocycle
with value `1` (`TopCat.constSingularCocycle`). The laws are Tau Ceti's: bilinearity of
`singularCup`, `TopCat.singularCup_assoc` and `TopCat.singularCup_constSingularCocycle_left/right`.
-/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring"]
noncomputable instance singularCohomologyGSemiring :
    DirectSum.GSemiring (fun n : ℕ ↦
      X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :=
  letI : GradedMonoid.GOne (fun n : ℕ ↦
      X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :=
    ⟨(X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ 0
      (X.constSingularCocycle k (𝟙 _))⟩
  letI : GradedMonoid.GMul (fun n : ℕ ↦
      X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :=
    ⟨fun a b ↦ X.singularCup k (λ_ _).inv (λ_ _).hom _ _ _ rfl a b⟩
  { one_mul := fun ⟨_, a⟩ ↦ singularCup_one_gradedMonoid_mk X k a
    mul_one := fun ⟨_, a⟩ ↦ singularCup_gradedMonoid_mk_one X k a
    mul_assoc := fun ⟨_, a⟩ ⟨_, b⟩ ⟨_, c⟩ ↦ singularCup_gradedMonoid_mk_assoc X k a b c
    mul_zero := fun _ ↦ map_zero _
    zero_mul := fun _ ↦ LinearMap.map_zero₂ _ _
    mul_add := fun _ _ _ ↦ map_add _ _ _
    add_mul := fun _ _ _ ↦ LinearMap.map_add₂ _ _ _ _
    natCast := fun n ↦ n • (X.singularCochainComplex (ModuleCat.of k k) k
      (ModuleCat.of k k)).homologyπ 0 (X.constSingularCocycle k (𝟙 _))
    natCast_zero := zero_nsmul _
    natCast_succ := fun n ↦ succ_nsmul _ n }




end

end HodgeAtoms
