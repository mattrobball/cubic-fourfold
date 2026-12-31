module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.pullback
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import Mathlib.Algebra.Polynomial.Eval.Defs

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- Two restrictions of a projective bundle expansion agree after setting the
equivariant parameter to minus the hyperplane class. Thus vanishing on the
hyperplane gives the ordinary relation for the coefficients on the section. -/
theorem borel_relation_of_two_restrictions
    {D Z : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (hD : ∀ (t : ℂˣ) (x : D), t • x = x) (hZ : ∀ (t : ℂˣ) (x : Z), t • x = x)
    (f : C(D, Z)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (p₂ : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (r : ℕ) (u : Fin (r + 1) → OrdinaryCohomologyRing Z ℂ)
    {ι : Type} [Fintype ι] (v : ι → BorelCohomologyRing Z ℂ) (d : ι → ℕ) :
    let p : OrdinaryCohomologyRing D ℂ := DirectSum.of _ 2 p₂
    (∑ i : Fin (r + 1), ordinaryToBorelCohomology Z hZ (u i) *
      (-borelLambda Z ℂ) ^ (r - i.val)) =
        (∑ j, v j * (-borelLambda Z ℂ) ^ d j) →
    (∑ j, borelCohomologyRingPullback (R := ℂ) f hf (v j) *
      (ordinaryToBorelCohomology D hD p) ^ d j) = 0 →
    (∑ i : Fin (r + 1), ordinaryCohomologyPullback ℂ f (u i) * p ^ (r - i.val)) = 0 := by
  intro p hu hv
  obtain ⟨e, hC, hX⟩ := borelTrivialActionPolynomial D hD
  have hcentral : ∀ a : OrdinaryCohomologyRing D ℂ, Commute a (-p) :=
    fun a => (ordinaryCohomologyRing_commute_of_even D (show Even 2 from ⟨1, rfl⟩) p₂ a).neg_right
  let ev := (Polynomial.eval₂RingHom' (RingHom.id _) (-p) hcentral).comp e.symm.toRingHom
  have hordinary (a : OrdinaryCohomologyRing D ℂ) :
      ev (ordinaryToBorelCohomology D hD a) = a := by
    rw [← hC]
    change Polynomial.eval₂ (RingHom.id _) (-p) (e.symm (e (Polynomial.C a))) = a
    rw [e.symm_apply_apply, Polynomial.eval₂_C, RingHom.id_apply]
  have hlam : ev (borelLambda D ℂ) = -p := by
    rw [← hX]
    change Polynomial.eval₂ (RingHom.id _) (-p) (e.symm (e Polynomial.X)) = -p
    rw [e.symm_apply_apply, Polynomial.eval₂_X]
  have ht := congrArg (fun x => ev (borelCohomologyRingPullback (R := ℂ) f hf x)) hu
  simp only [map_sum, map_mul, map_pow, map_neg, borelCohomologyRingPullback_lambda,
    borelCohomologyRingPullback_ordinaryToBorel hD hZ, hordinary, hlam, neg_neg] at ht
  refine ht.trans ?_
  simpa only [map_sum, map_mul, map_pow, hordinary, map_zero] using congrArg ev hv

end HodgeAtoms
