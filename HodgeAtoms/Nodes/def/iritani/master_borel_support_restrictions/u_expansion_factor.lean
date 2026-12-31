module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- For a space `F` with trivial `ℂˣ`-action, if the classes `u i` expand a homogeneous Borel
class `U` in the equivariant parameter and each `u i` splits as `u 0 * c i`, then `U` factors as
the ordinary-to-Borel pullback of `u 0` times the characteristic polynomial of the `c i`. -/
theorem ordinaryToBorelCohomology_u_expansion_factor
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (r : ℕ)
    (u c : Fin (r + 1) → OrdinaryCohomologyRing F ℂ)
    (hB : ∀ i : Fin (r + 1), u i = u 0 * c i) (U : BorelCohomologyRing F ℂ)
    (hU : U = ∑ i : Fin (r + 1),
      ordinaryToBorelCohomology F htriv (u i) * (-borelLambda F ℂ) ^ (r - i.val)) :
    U = ordinaryToBorelCohomology F htriv (u 0) *
      ∑ i : Fin (r + 1),
        ordinaryToBorelCohomology F htriv (c i) * (-borelLambda F ℂ) ^ (r - i.val) := by
  have hsum : (∑ i : Fin (r + 1),
        ordinaryToBorelCohomology F htriv (u i) * (-borelLambda F ℂ) ^ (r - i.val))
      = ∑ i : Fin (r + 1),
        (ordinaryToBorelCohomology F htriv (u 0) * ordinaryToBorelCohomology F htriv (c i)) *
          (-borelLambda F ℂ) ^ (r - i.val) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB i, map_mul]
  rw [hU, hsum]
  calc ∑ i : Fin (r + 1),
        (ordinaryToBorelCohomology F htriv (u 0) * ordinaryToBorelCohomology F htriv (c i)) *
          (-borelLambda F ℂ) ^ (r - i.val)
      = ∑ i : Fin (r + 1),
        ordinaryToBorelCohomology F htriv (u 0) *
          (ordinaryToBorelCohomology F htriv (c i) * (-borelLambda F ℂ) ^ (r - i.val)) :=
        Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    _ = ordinaryToBorelCohomology F htriv (u 0) *
        ∑ i : Fin (r + 1),
          ordinaryToBorelCohomology F htriv (c i) * (-borelLambda F ℂ) ^ (r - i.val) :=
        (Finset.mul_sum Finset.univ _ _).symm

end HodgeAtoms
