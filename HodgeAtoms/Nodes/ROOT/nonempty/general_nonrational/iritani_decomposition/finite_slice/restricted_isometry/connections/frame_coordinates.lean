module

public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Analysis.Complex.Basic

public section
namespace HodgeAtoms

/-- Move the generating columns and their common coordinates through a change
of coefficients. The output projection selects the base or one center block. -/
theorem finiteSlice_frame_coordinates
    {A B J K L : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    [Fintype J] [Fintype K] (e : A ≃ₐ[ℂ] B) (ι : J ≃ K) (p : L → J)
    (T U : Module.End A (J → A)) (hT : IsUnit T) (ψ : L → K → B)
    (hψ : ∀ i j, ψ i (ι j) = e ((U * Ring.inverse T) (Pi.basisFun A J j) (p i))) :
    let a (j : J) (k : K) := e (T (Pi.basisFun A J j) (ι.symm k))
    let φ (j : J) (i : L) := e (U (Pi.basisFun A J j) (p i))
    (∀ j i, φ j i = ∑ k, a j k * ψ i k) ∧
    (∀ y : K → B, ∃ r : J → B, ∀ k, y k = ∑ j, r j * a j k) ∧
    ∀ x y : J → A, (U * Ring.inverse T) x = y →
      ∃ r : J → B, (∀ k, e (x (ι.symm k)) = ∑ j, r j * a j k) ∧
        ∀ i, e (y (p i)) = ∑ j, r j * φ j i := by
  intro a φ
  have expand (F : Module.End A (J → A)) (x : J → A) (k : J) :
      e (F x k) = ∑ j, e (x j) * e (F (Pi.basisFun A J j) k) := by
    have h := congrArg (fun v => e (F v k)) ((Pi.basisFun A J).sum_repr x)
    simpa only [Pi.basisFun_repr, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, map_mul] using h.symm
  have inv (x : J → A) : T (Ring.inverse T x) = x := by
    change (T * Ring.inverse T) x = x
    rw [Ring.mul_inverse_cancel T hT]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro j i
    rw [← Equiv.sum_comp ι (fun k => a j k * ψ i k)]
    simp only [a, φ, hψ, Equiv.symm_apply_apply]
    rw [← expand (U * Ring.inverse T) (T (Pi.basisFun A J j)) (p i)]
    change _ = e (((U * Ring.inverse T) * T) (Pi.basisFun A J j) (p i))
    rw [mul_assoc, Ring.inverse_mul_cancel T hT, mul_one]
  · intro y
    let x := fun j => e.symm (y (ι j))
    refine ⟨fun j => e (Ring.inverse T x j), fun k => ?_⟩
    simpa only [inv, x, Equiv.apply_symm_apply, AlgEquiv.apply_symm_apply, a] using
      expand T (Ring.inverse T x) (ι.symm k)
  · rintro x _ rfl
    refine ⟨fun j => e (Ring.inverse T x j), fun k => ?_, fun i => ?_⟩
    · simpa only [inv] using expand T (Ring.inverse T x) (ι.symm k)
    · exact expand U (Ring.inverse T x) (p i)

end HodgeAtoms
