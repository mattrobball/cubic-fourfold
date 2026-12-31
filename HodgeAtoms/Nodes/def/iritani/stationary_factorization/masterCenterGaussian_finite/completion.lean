module

public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.twist_series
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.transition.api
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.RingTheory.Ideal.Quotient.Operations

public noncomputable section

namespace HodgeAtoms.QRR

/-- A complex algebra homomorphism from `Poly Γ w` into a signed series ring whose
coefficients each factor through a sufficiently high filtration stage extends to a
complex algebra homomorphism on the degreewise completed coefficient ring, with each
coefficient computed from any polynomial representative at a sufficiently high stage. -/
theorem exists_coefficientRingFamilyEvaluation {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (w : J → ℤ) (pos : J → ℕ)
    {G : Type*} [AddCommMonoid G] {T : TwistData G}
    (F : Poly Γ w →ₐ[ℂ] TwistSeries T)
    (hF : ∀ s : G, ∃ N : ℕ, ∀ n ≥ N, ∀ f g : Poly Γ w,
      Ideal.Quotient.mk (filtration ω w pos n) f = Ideal.Quotient.mk (filtration ω w pos n) g →
      (F f).coeff s = (F g).coeff s) :
    ∃ Ψ : coefficientRing degΓ ω w pos →ₐ[ℂ] TwistSeries T,
      ∀ s : G, ∃ N : ℕ, ∀ n ≥ N, ∀ x f,
        Ideal.Quotient.mk (filtration ω w pos n) f = stageProjection degΓ ω w pos n x →
        (Ψ x).coeff s = (F f).coeff s := by
  classical
  choose N hN using hF
  let π := stageProjection degΓ ω w pos
  have surj (n : ℕ) (x : coefficientRing degΓ ω w pos) :
      ∃ f : Poly Γ w, Ideal.Quotient.mk (filtration ω w pos n) f = π n x :=
    Ideal.Quotient.mk_surjective (π n x)
  choose rep hr using surj
  have down {m n : ℕ} (hmn : m ≤ n) (x : coefficientRing degΓ ω w pos) (f : Poly Γ w)
      (hf : Ideal.Quotient.mk (filtration ω w pos n) f = π n x) :
      Ideal.Quotient.mk (filtration ω w pos m) f = π m x := by
    induction n, hmn using Nat.le_induction with
    | base => exact hf
    | succ n _ ih =>
      apply ih
      exact (stageTransition_mk ω w pos n f).symm.trans
        ((congrArg (stageTransition ω w pos n) hf).trans
          (stageTransition_projection degΓ ω w pos n x))
  let ψFun (x : coefficientRing degΓ ω w pos) : TwistSeries T :=
    { coeff := fun s => (F (rep (N s) x)).coeff s
      coeff_eq_zero := fun s hs => (F (rep (N s) x)).coeff_eq_zero s hs }
  have hψ (s : G) (n : ℕ) (hn : N s ≤ n) (x : coefficientRing degΓ ω w pos) (f : Poly Γ w)
      (hf : Ideal.Quotient.mk (filtration ω w pos n) f = π n x) :
      (ψFun x).coeff s = (F f).coeff s :=
    hN s (N s) le_rfl (rep (N s) x) f ((hr (N s) x).trans (down hn x f hf).symm)
  let Ψ : coefficientRing degΓ ω w pos →ₐ[ℂ] TwistSeries T :=
    { toFun := ψFun
      map_one' := by
        refine TwistSeries.ext_of_mem fun s _ _ => ?_
        have h1 : Ideal.Quotient.mk (filtration ω w pos (N s)) (1 : Poly Γ w) = π (N s) 1 := by
          rw [map_one, map_one]
        rw [hψ s (N s) le_rfl 1 1 h1, map_one]
      map_mul' := by
        intro x y
        refine TwistSeries.ext_of_mem fun s hsK hsg => ?_
        let K (p : G × G) := max (N p.1) (N p.2)
        let n := max (N s) ((T.anti s).sup K)
        have hfg : Ideal.Quotient.mk (filtration ω w pos n) (rep n x * rep n y) =
            π n (x * y) := by
          rw [map_mul, hr n x, hr n y, map_mul]
        rw [hψ s n (le_max_left ..) (x * y) (rep n x * rep n y) hfg, map_mul,
          TwistSeries.coeff_mul (F (rep n x)) (F (rep n y)) ⟨hsK, hsg⟩,
          TwistSeries.coeff_mul (ψFun x) (ψFun y) ⟨hsK, hsg⟩]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hk : K p ≤ n := (Finset.le_sup (f := K) hp).trans (le_max_right ..)
        rw [hψ p.1 n (max_le_iff.mp hk).1 x (rep n x) (hr n x),
          hψ p.2 n (max_le_iff.mp hk).2 y (rep n y) (hr n y)]
      map_zero' := by
        refine TwistSeries.ext_of_mem fun s _ _ => ?_
        have h0 : Ideal.Quotient.mk (filtration ω w pos (N s)) (0 : Poly Γ w) = π (N s) 0 := by
          rw [map_zero, map_zero]
        rw [hψ s (N s) le_rfl 0 0 h0, map_zero]
      map_add' := by
        intro x y
        refine TwistSeries.ext_of_mem fun s _ _ => ?_
        have hfg : Ideal.Quotient.mk (filtration ω w pos (N s))
            (rep (N s) x + rep (N s) y) = π (N s) (x + y) := by
          rw [map_add, hr (N s) x, hr (N s) y, map_add]
        rw [hψ s (N s) le_rfl (x + y) (rep (N s) x + rep (N s) y) hfg, map_add,
          TwistSeries.coeff_add, TwistSeries.coeff_add]
      commutes' := by
        intro c
        refine TwistSeries.ext_of_mem fun s _ _ => ?_
        have hc : Ideal.Quotient.mk (filtration ω w pos (N s)) (algebraMap ℂ (Poly Γ w) c) =
            π (N s) (algebraMap ℂ (coefficientRing degΓ ω w pos) c) :=
          ((Ideal.Quotient.mkₐ ℂ (filtration ω w pos (N s))).commutes c).trans
            ((π (N s)).commutes c).symm
        rw [hψ s (N s) le_rfl (algebraMap ℂ (coefficientRing degΓ ω w pos) c)
          (algebraMap ℂ (Poly Γ w) c) hc, F.commutes c] }
  exact ⟨Ψ, fun s => ⟨N s, hψ s⟩⟩

end HodgeAtoms.QRR
