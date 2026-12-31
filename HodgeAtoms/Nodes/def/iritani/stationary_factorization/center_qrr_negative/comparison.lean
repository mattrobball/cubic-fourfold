module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.jStage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_nonneg.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.coordinate
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.identity
import Mathlib.Tactic

public section
open scoped Classical LaurentPolynomial TensorProduct
namespace HodgeAtoms
open QRR

/-- Stable comparison of all modes on a finite alphabet. The rank and
Novikov scalings of the correlator and the dual matrix are kept explicit. -/
theorem centerQrrBigJ_coordinate {Γ J H : Type} [AddCommMonoid Γ] [LinearOrder J]
    [Fintype J] [Ring H] [Algebra ℂ H] [Module ℚ H]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (hΓ : ∀ d, Even (degΓ d))
    (hω : ∀ d e, ω (d + e) = ω d + ω e) (hω0 : ∀ d, 0 ≤ ω d)
    (hfin : ∀ n : ℕ, {d | ω d < ((n+1 : ℕ) : ℝ)}.Finite)
    (φ : Module.Basis J ℂ H) (deg : J → ℕ) (dual : J → H) (e : H[T;T⁻¹])
    (cor : ∀ n : ℕ, Γ → (Fin n → H) → (Fin n → ℕ) → ℂ[T;T⁻¹])
    (corr : ∀ n : ℕ, Γ → (Fin n → H) → (Fin n → ℕ) → Polynomial ℂ)
    (hcp : ∀ n d (v : Fin n → J) k, Odd (∑ i, deg (v i)) → corr n d (fun i => φ (v i)) k = 0)
    (hc2 : ∀ n a k, n ≤ 2 → corr n 0 a k = 0)
    (hbound : ∀ n d, ∃ B, ∀ a k, B < ∑ i, k i → corr n d a k = 0)
    (hsymm : ∀ n d (v : Fin n → J) k (σ : Equiv.Perm (Fin n)),
      corr n d (fun i => φ (v (σ i))) (k ∘ σ) =
        bulkKoszulSign (fun i => (deg (v i) : ℤ)) σ • corr n d (fun i => φ (v i)) k)
    (φd : J → H) (M : ℕ) (c : ℕ → H) (R : ℂ[T;T⁻¹]) (ρ : Γ → ℤ) (hρ : ρ 0 = 0)
    (d : Γ) (L : ℕ) (k : ℤ) (b : J)
    (hcor : ∀ n a k, cor n d a k = R *
      (LaurentPolynomial.C ((-1 : ℂ) ^ (-(ρ d))) * LaurentPolynomial.T (-(ρ d))) *
        polyInvLambdaToLaurent (corr n d a k))
    (hY : ∀ i, AddMonoidAlgebra.map (φ.coord b).toAddMonoidHom
      (LaurentPolynomial.C (dual i) * e) * R = polyInvLambdaToLaurent
        (∑ j ∈ Finset.range (M+1), Polynomial.monomial j (φ.repr (c j * φd i) b)))
    (U : Finset (J ×ₗ (ℕ ×ₗ ℤ))) (m : ↥U →₀ ℕ)
    (w : ↥U → ℤ) (pos : ↥U → ℕ)
    (hp : ∀ j : ↥U, ((deg (bulkCls j.1) : ℤ) : ZMod 2) = w j)
    (hx0 : ∀ j, polyVar Γ w j ∈ filtration ω w pos 0)
    (hP : ∀ n, IsSuperParity (stageParity degΓ ω w pos n))
    (a : {u // Even (w u)} →₀ ℕ) (s : Finset {u // Odd (w u)})
    (ha : ∀ u h, a ⟨u,h⟩ = m u)
    (hs : ∀ u h, m u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ s then 1 else 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ f : Poly Γ w,
      Ideal.Quotient.mk (filtration ω w pos n) f =
        loopCoord ω w pos φ n k b (jStage degΓ ω w pos corr φ deg φd M c n
          (∑ u : ↥U, (HahnSeries.single (bulkPow u.1 : ℤ)
            (Ideal.Quotient.mk (filtration ω w pos n) (polyVar Γ w u))) ⊗ₜ[ℂ]
              φ (bulkCls u.1))) →
      (polyBasis Γ w).repr f ((L,d),(a,s)) =
        (-1 : ℂ) ^ ρ d * φ.repr ((twistedBigJCoefficient φ deg dual e cor d
          (m.embDomain (Function.Embedding.subtype _)) k).coeff
            (m.sum (fun u c => (c : ℤ) * bulkLam u.1) - L - ρ d)) b := by
  by_cases hk : 0 ≤ k
  · obtain ⟨t,rfl⟩ : ∃ t : ℕ, k = (t : ℤ) := ⟨k.toNat, by omega⟩
    exact centerQrrBigJ_nonneg φ deg dual e cor U ρ hρ d L m t b degΓ ω hω hω0 w pos
      corr φd M c a s ha hs
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, k = -(q : ℤ) - 1 := ⟨(-k-1).toNat, by omega⟩
  obtain ⟨N,hN⟩ := jStage_neg_coordinate degΓ ω w pos hΓ hω hω0 hfin φ deg φd M c
    corr hcp hc2 hbound hsymm hP (fun j => bulkPow j.1) (fun j => bulkCls j.1)
    hp hx0 q b L d m a s ha (by
      intro u h
      by_cases ht : (⟨u,h⟩ : {u // Odd (w u)}) ∈ s <;> simpa [ht] using hs u h)
  refine ⟨N,fun n hn f hf => (hN n hn f hf).trans ?_⟩
  have ho : (fun j => decide (Odd (w j))) =
      (fun j : ↥U => decide (Odd (deg (bulkCls j.1)))) := by
    funext j
    simp only [← odd_iff_of_cast_eq (hp j), Int.odd_natCast]
  rw [ho]
  exact (centerTwistedBigJ_neg_normalized φ deg dual e cor corr hcp hc2
    (fun i t => ∑ j ∈ Finset.range (M+1), Polynomial.monomial j (φ.repr (c j * φd t) i))
    R (ρ d) d hcor q b hY U m L).symm

end HodgeAtoms
