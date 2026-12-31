module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Fintype.BigOperators

public section

open scoped BigOperators

namespace HodgeAtoms.Stack

universe u

variable {R : Type u} [CommRing R] (Q : PowerSeries R) (n₁ n₂ k : ℕ)

/-- The **Whitney splitting of a multiplicative sequence**: the degree-`k` polynomial of the
multiplicative sequence of `Q` for alphabet `Fin n₁ ⊕ Fin n₂`, with the variables read as the
elementary symmetric polynomials of the two alphabets, is the antidiagonal convolution of the
block polynomials. This is the formal-roots input for the Whitney multiplicativity of the Todd
operations: when `0 → E' → E → E'' → 0` is a short exact sequence of finite locally free modules
of ranks `n₁` and `n₂`, both sides evaluate to the degree-`k` Todd polynomial of `E` and to
`td_p(E')·td_q(E'')` respectively. -/
@[blueprint "multiplicative_sequence_whitney"]
theorem multiplicativeSequence_whitney :
    MvPolynomial.aeval (fun i : Fin (n₁ + n₂) =>
        MvPolynomial.esymm (Fin n₁ ⊕ Fin n₂) R (i + 1))
        (Q.multiplicativeSequence (n₁ + n₂) k) =
      ∑ p ∈ Finset.antidiagonal k,
        MvPolynomial.rename Sum.inl
          (MvPolynomial.aeval (fun j : Fin n₁ => MvPolynomial.esymm (Fin n₁) R (j + 1))
            (Q.multiplicativeSequence n₁ p.1)) *
        MvPolynomial.rename Sum.inr
          (MvPolynomial.aeval (fun j : Fin n₂ => MvPolynomial.esymm (Fin n₂) R (j + 1))
            (Q.multiplicativeSequence n₂ p.2)) := by
  classical
  set e := (finSumFinEquiv : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂)) with he
  -- The coefficient of a block product, transported along a variable renaming.
  have hblock : ∀ {σ : Type} [Fintype σ] (f : σ → Fin n₁ ⊕ Fin n₂) (p : ℕ),
      MvPolynomial.rename f
          (PowerSeries.coeff p
            (∏ i : σ, PowerSeries.rescale (MvPolynomial.X i)
              (Q.map (algebraMap R (MvPolynomial σ R))))) =
        PowerSeries.coeff p
          (∏ i : σ, PowerSeries.rescale (MvPolynomial.X (f i))
            (Q.map (algebraMap R (MvPolynomial (Fin n₁ ⊕ Fin n₂) R)))) := by
    intro σ _ f p
    rw [show MvPolynomial.rename f
          (PowerSeries.coeff p
            (∏ i : σ, PowerSeries.rescale (MvPolynomial.X i)
              (Q.map (algebraMap R (MvPolynomial σ R))))) =
        PowerSeries.coeff p (PowerSeries.map ((MvPolynomial.rename f :
          MvPolynomial σ R →ₐ[R] MvPolynomial (Fin n₁ ⊕ Fin n₂) R) :
          MvPolynomial σ R →+* MvPolynomial (Fin n₁ ⊕ Fin n₂) R)
          (∏ i : σ, PowerSeries.rescale (MvPolynomial.X i)
            (Q.map (algebraMap R (MvPolynomial σ R))))) from rfl]
    rw [PowerSeries.map_prod_rescale_X Q (MvPolynomial.rename f)]
    exact congrArg _ (Finset.prod_congr rfl fun i _ =>
      congrArg (fun t => PowerSeries.rescale t
        (Q.map (algebraMap R (MvPolynomial (Fin n₁ ⊕ Fin n₂) R))))
        (MvPolynomial.rename_X f i))
  -- Left-hand side: re-express through the elementary symmetric polynomials of `Fin (n₁ + n₂)`.
  have hT : MvPolynomial.aeval (fun j : Fin (n₁ + n₂) =>
        MvPolynomial.esymm (Fin (n₁ + n₂)) R (j + 1))
        (Q.multiplicativeSequence (n₁ + n₂) k) =
      PowerSeries.coeff k (∏ i : Fin (n₁ + n₂),
        PowerSeries.rescale (MvPolynomial.X i)
          (Q.map (algebraMap R (MvPolynomial (Fin (n₁ + n₂)) R)))) :=
    PowerSeries.aeval_esymm_multiplicativeSequence Q (n₁ + n₂) k
  have hL : MvPolynomial.aeval (fun i : Fin (n₁ + n₂) =>
        MvPolynomial.esymm (Fin n₁ ⊕ Fin n₂) R (i + 1))
        (Q.multiplicativeSequence (n₁ + n₂) k) =
      PowerSeries.coeff k (∏ a : Fin n₁ ⊕ Fin n₂,
        PowerSeries.rescale (MvPolynomial.X a)
          (Q.map (algebraMap R (MvPolynomial (Fin n₁ ⊕ Fin n₂) R)))) := by
    have hren := hblock (σ := Fin (n₁ + n₂)) e.symm k
    rw [← hT] at hren
    rw [MvPolynomial.rename_aeval] at hren
    simp only [MvPolynomial.rename_esymm] at hren
    rw [hren]
    exact congrArg _ (Equiv.prod_comp e.symm
      (fun a => PowerSeries.rescale (MvPolynomial.X a)
        (Q.map (algebraMap R (MvPolynomial (Fin n₁ ⊕ Fin n₂) R)))))
  -- Right-hand side: split the big product along the sum type.
  have hsplit : PowerSeries.coeff k (∏ a : Fin n₁ ⊕ Fin n₂,
        PowerSeries.rescale (MvPolynomial.X a)
          (Q.map (algebraMap R (MvPolynomial (Fin n₁ ⊕ Fin n₂) R)))) =
      ∑ p ∈ Finset.antidiagonal k,
        PowerSeries.coeff p.1
          (∏ l : Fin n₁, PowerSeries.rescale (MvPolynomial.X (Sum.inl l))
            (Q.map (algebraMap R (MvPolynomial (Fin n₁ ⊕ Fin n₂) R)))) *
        PowerSeries.coeff p.2
          (∏ j : Fin n₂, PowerSeries.rescale (MvPolynomial.X (Sum.inr j))
            (Q.map (algebraMap R (MvPolynomial (Fin n₁ ⊕ Fin n₂) R)))) := by
    rw [Fintype.prod_sum_type (fun a => PowerSeries.rescale (MvPolynomial.X a)
      (Q.map (algebraMap R (MvPolynomial (Fin n₁ ⊕ Fin n₂) R))))]
    exact PowerSeries.coeff_mul k _ _
  rw [hL, hsplit]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PowerSeries.aeval_esymm_multiplicativeSequence,
    PowerSeries.aeval_esymm_multiplicativeSequence,
    hblock (Sum.inl : Fin n₁ → Fin n₁ ⊕ Fin n₂) p.1,
    hblock (Sum.inr : Fin n₂ → Fin n₁ ⊕ Fin n₂) p.2]

end HodgeAtoms.Stack
