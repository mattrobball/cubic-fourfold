module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module

public section

open scoped DirectSum

namespace HodgeAtoms

/-- Evaluating `DirectSum.toModule` after transporting a Pi-tuple through
`DirectSum.linearEquivFunOnFintype.symm` recovers the finite sum of the component maps. -/
@[blueprint "blowup_hs_isomorphism.direct_sum_toModule_funOnFintype"]
theorem directSum_toModule_funOnFintype
    {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (f : ι → M →ₗ[R] N) (b : ι → M) :
    let e : (⨁ _ : ι, M) ≃ₗ[R] (ι → M) := DirectSum.linearEquivFunOnFintype R ι (fun _ => M)
    DirectSum.toModule R ι N f (e.symm b) = ∑ i : ι, f i (b i) := by
  intro e
  have hb : e.symm b = ∑ i : ι, DirectSum.lof R ι (fun _ => M) i (b i) := by
    apply (LinearEquiv.symm_apply_eq e).mpr
    ext j
    rw [map_sum, Finset.sum_apply]
    have hlof : ∀ i : ι,
        e (DirectSum.lof R ι (fun _ => M) i (b i)) = Pi.single i (b i) :=
      fun i => DirectSum.linearEquivFunOnFintype_lof (R := R) (ι := ι) (M := fun _ => M) i (b i)
    simp_rw [hlof, Pi.single_apply]
    refine Eq.symm ?_
    have hswap : (∑ x : ι, if j = x then b x else 0) =
        ∑ x : ι, if x = j then b x else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [eq_comm]
    rw [hswap]
    exact (Finset.sum_ite_eq' (Finset.univ : Finset ι) j (fun x => b x)).trans
      (ite_eq_left (Finset.mem_univ j))
  rw [hb, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact DirectSum.toModule_lof (R := R) (ι := ι) (M := fun _ => M) (N := N) (φ := f) i (b i)

end HodgeAtoms
