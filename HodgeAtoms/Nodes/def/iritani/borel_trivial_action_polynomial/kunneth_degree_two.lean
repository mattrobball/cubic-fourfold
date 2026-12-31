module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial.kunneth_substitution
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

local notation "H[" F "," k "]" =>
  (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k

/-- For a trivial action, the evaluation of the polynomial description at `λ = D` sends `x + c λ` to
`x + c D`. -/
theorem borelTrivialAction_eval_add_smul_lambda
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (D : OrdinaryCohomologyRing F ℂ)
    (hD : ∀ a : OrdinaryCohomologyRing F ℂ, Commute a D)
    (e : Polynomial (OrdinaryCohomologyRing F ℂ) ≃+* BorelCohomologyRing F ℂ)
    (hX : e Polynomial.X = borelLambda F ℂ)
    (hC : ∀ a, e (Polynomial.C a) = ordinaryToBorelCohomology F htriv a)
    (x : OrdinaryCohomologyRing F ℂ) (c : ℂ) (b : BorelCohomologyRing F ℂ)
    (hb : b = ordinaryToBorelCohomology F htriv x + c • borelLambda F ℂ) :
    Polynomial.eval₂RingHom' (RingHom.id _) D hD (e.symm b) = x + c • D := by
  have h1 : b = e (Polynomial.C x + Polynomial.C (c • (1 : OrdinaryCohomologyRing F ℂ)) *
      Polynomial.X) := by
    rw [map_add e, map_mul e, hC, hC, hX, map_smul (ordinaryToBorelCohomology F htriv), map_one,
      smul_mul_assoc, one_mul]
    exact hb
  rw [h1, RingEquiv.symm_apply_apply, map_add, map_mul]
  rw [Polynomial.eval₂RingHom'_apply, Polynomial.eval₂RingHom'_apply,
    Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X,
    RingHom.id_apply, RingHom.id_apply, smul_mul_assoc, one_mul]

/-- For a trivial action, the substitution `λ = D` sends the degree-two class `x + c λ` to
`x + c D`. -/
@[blueprint "borel_trivial_degree_two_substitution"]
theorem kunneth_evaluation_degree_two
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (D x : H[F,2]) (c : ℂ)
    (y : borelCohomology (ModuleCat.of ℂ ℂ) F 2)
    (h : DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
          y =
        ordinaryToBorelCohomology F htriv (DirectSum.of (fun k : ℕ =>
          ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) +
          c • borelLambda F ℂ) :
    ((DirectSum.toModule ℂ {j : ℕ // j ≤ 2 ∧ 2 * j ≤ 2} H[F,2]
        (fun j => ((TopCat.of F).singularCup ℂ
          (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom (2 - 2 * j.1) (2 * j.1) 2
          (by have hj := j.2.2; omega)).flip
          ((singularCohomologyCupPower (TopCat.of F) D).val j.1))).comp
        ((kunnethMapBijective F htriv ℂ (RingEquiv.refl ℂ)).choose 2 2).symm.toLinearMap)
        y = x + c • D := by
  let O : ℕ → Type := fun d => H[F,d]
  obtain ⟨e, heC, heX⟩ := borelTrivialActionPolynomial F htriv
  have hD := ordinaryCohomologyRing_commute_of_even F even_two D
  let O : ℕ → Type := fun d => H[F,d]
  refine DirectSum.of_injective (β := O) 2 ?_
  refine (kunneth_evaluation_eq_eval₂ F htriv D hD e heX heC 2 _).trans ?_
  refine (borelTrivialAction_eval_add_smul_lambda F htriv _ hD e heX heC (DirectSum.of O 2 x) c _
    h).trans ?_
  exact ((map_add (DirectSum.of O 2) x (c • D)).trans
    (congrArg (DirectSum.of O 2 x + ·) ((DirectSum.lof ℂ ℕ O 2).map_smul c D))).symm

end HodgeAtoms
