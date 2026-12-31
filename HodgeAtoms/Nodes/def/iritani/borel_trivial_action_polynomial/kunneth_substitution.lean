module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial.kunneth_generator
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm

public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

local notation "H[" F "," k "]" =>
  (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k

/-- For a trivial action, inverting the finite Künneth isomorphism and replacing the `j`-th power
of the equivariant parameter by the `j`-th cup power of a degree-two class `D` is the
substitution `λ = D` in the polynomial presentation of the stabilized Borel ring. -/
theorem kunneth_evaluation_eq_eval₂
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (D : H[F,2])
    (hD : ∀ a : OrdinaryCohomologyRing F ℂ,
      Commute a (DirectSum.of (fun d : ℕ => (H[F,d] : Type)) 2 D))
    (e : Polynomial (OrdinaryCohomologyRing F ℂ) ≃+* BorelCohomologyRing F ℂ)
    (hX : e Polynomial.X = borelLambda F ℂ)
    (hC : ∀ a, e (Polynomial.C a) = ordinaryToBorelCohomology F htriv a)
    (k : ℕ) (b : borelCohomology (ModuleCat.of ℂ ℂ) F k) :
    DirectSum.of (fun d : ℕ => (H[F,d] : Type)) k
        (((DirectSum.toModule ℂ {j : ℕ // j ≤ k ∧ 2 * j ≤ k} H[F,k]
          (fun j => ((TopCat.of F).singularCup ℂ
            (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom (k - 2 * j.1) (2 * j.1) k
            (by have hj := j.2.2; omega)).flip
            ((singularCohomologyCupPower (TopCat.of F) D).val j.1))).comp
          ((kunnethMapBijective F htriv ℂ (RingEquiv.refl ℂ)).choose k k).symm.toLinearMap) b) =
      Polynomial.eval₂RingHom' (RingHom.id _)
        (DirectSum.of (fun d : ℕ => (H[F,d] : Type)) 2 D) hD
        (e.symm (DirectSum.of (fun d : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) F d : Type)) k b)) := by
  classical
  obtain ⟨z, rfl⟩ := ((kunnethMapBijective F htriv ℂ (RingEquiv.refl ℂ)).choose k k).surjective b
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  let φ : DirectSum {j : ℕ // j ≤ k ∧ 2 * j ≤ k} (fun i => (H[F,k - 2 * i.1] : Type)) →+
      OrdinaryCohomologyRing F ℂ :=
    (DirectSum.of (fun d : ℕ => (H[F,d] : Type)) k).comp
      (DirectSum.toModule ℂ {j : ℕ // j ≤ k ∧ 2 * j ≤ k} H[F,k]
        (fun j => ((TopCat.of F).singularCup ℂ
          (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom (k - 2 * j.1) (2 * j.1) k
          (by have hj := j.2.2; omega)).flip
          ((singularCohomologyCupPower (TopCat.of F) D).val j.1))).toAddMonoidHom
  let ψ : DirectSum {j : ℕ // j ≤ k ∧ 2 * j ≤ k} (fun i => (H[F,k - 2 * i.1] : Type)) →+
      OrdinaryCohomologyRing F ℂ :=
    (Polynomial.eval₂RingHom' (RingHom.id _)
      (DirectSum.of (fun d : ℕ => (H[F,d] : Type)) 2 D) hD).toAddMonoidHom.comp
      (e.symm.toRingHom.toAddMonoidHom.comp
        ((DirectSum.of (fun d : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F d : Type)) k).comp
          ((kunnethMapBijective F htriv ℂ (RingEquiv.refl ℂ)).choose k k).toLinearMap.toAddMonoidHom))
  suffices h : φ = ψ from DFunLike.congr_fun h z
  refine DirectSum.addHom_ext fun j a => ?_
  have hpoly : e.symm (DirectSum.of (fun d : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) F d : Type)) k
        ((kunnethMapBijective F htriv ℂ (RingEquiv.refl ℂ)).choose k k
          (DirectSum.of (fun i : {j : ℕ // j ≤ k ∧ 2 * j ≤ k} =>
            (H[F,k - 2 * i.1] : Type)) j a))) =
      Polynomial.monomial j.1
        (DirectSum.of (fun d : ℕ => (H[F,d] : Type)) (k - 2 * j.1) a) := by
    rw [RingEquiv.symm_apply_eq, kunnethMapBijective_choose_of F htriv k j a,
      ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hX, hC]
  have heval : Polynomial.eval₂RingHom' (RingHom.id _)
      (DirectSum.of (fun d : ℕ => (H[F,d] : Type)) 2 D) hD
        (Polynomial.monomial j.1
          (DirectSum.of (fun d : ℕ => (H[F,d] : Type)) (k - 2 * j.1) a)) =
      DirectSum.of (fun d : ℕ => (H[F,d] : Type)) (k - 2 * j.1) a *
        DirectSum.of (fun d : ℕ => (H[F,d] : Type)) 2 D ^ j.1 :=
    Polynomial.eval₂_monomial _ _
  refine Eq.trans ?_ ((congrArg _ hpoly).trans heval).symm
  rw [← (singularCohomologyCupPower (TopCat.of F) D).2.2.2.1 j.1,
    ordinaryCohomologyRing_of_mul_of F (n := k) (by have := j.2.2; omega)]
  refine congrArg (DirectSum.of (fun d : ℕ => (H[F,d] : Type)) k) ?_
  exact DirectSum.toModule_lof (R := ℂ) (N := (H[F,k] : Type))
    (M := fun i : {j : ℕ // j ≤ k ∧ 2 * j ≤ k} => (H[F,k - 2 * i.1] : Type))
    (φ := fun j => ((TopCat.of F).singularCup ℂ
      (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom (k - 2 * j.1) (2 * j.1) k
      (by have hj := j.2.2; omega)).flip
      ((singularCohomologyCupPower (TopCat.of F) D).val j.1)) j a

end HodgeAtoms
