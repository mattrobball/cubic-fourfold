module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.geometric_lift_fiber_power_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.geometric_lift_count_as_closed_image

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The locus where a geometric fibre of `p` has at least `m` distinct points is closed. -/
@[blueprint "geometric_lift_count_locus_closed"]
theorem geometric_lift_count_locus_closed {I T : Scheme.{u}} (p : I ⟶ T)
    [IsFinite p]
    (hdiag : IsOpenImmersion (Limits.pullback.diagonal p) ∧
      IsClosedImmersion (Limits.pullback.diagonal p)) (m : ℕ) :
    IsClosed {s : T | ∃ K : Type u, ∃ hK : Field K,
      letI : Field K := hK
      ∃ hAlg : IsAlgClosed K,
        letI : IsAlgClosed K := hAlg
        ∃ g : Spec (.of K) ⟶ T, g default = s ∧
          Nonempty (Fin m ↪ {σ : Spec (.of K) ⟶ I // σ ≫ p = g})} := by
  classical
  have hfinitePower : IsFinite (geometricLiftFiberPower p m).hom :=
    geometricLiftFiberPower_finite p m
  letI : IsFinite (geometricLiftFiberPower p m).hom := hfinitePower
  have hclosedPower : IsClosedMap (geometricLiftFiberPower p m).hom :=
    Scheme.Hom.isClosedMap (geometricLiftFiberPower p m).hom
  rcases geometricLiftCount_as_closed_image p hdiag m with ⟨C, hC, hEq⟩
  rw [hEq]
  exact hclosedPower C hC

end HodgeAtoms.Stack.IntegralSubstack

end
