module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.standard_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.frame_coordinates

public section
open scoped TensorProduct
namespace HodgeAtoms

/-- It suffices to read the derivatives of the geometric frame on the integral
graph. The derivative of the change of basis cancels by the common product rule. -/
theorem finiteSlice_standard_columns_of_integral_graph
    {A B H V J K L : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    [Fintype J] [Fintype K] [Fintype L]
    (e : A ≃ₐ[ℂ] B) (ι : J ≃ K) (p : L → J)
    (M N : Module.End A (J → A)) (hM : IsUnit M)
    (b : Module.Basis K ℂ H) (v : L → V) (ψ : L → K → B)
    (hψ : ∀ i j, ψ i (ι j) = e ((N * Ring.inverse M) (Pi.basisFun A J j) (p i)))
    (D P : B → B) (T : B ⊗[ℂ] H → B ⊗[ℂ] H) (U : B ⊗[ℂ] V → B ⊗[ℂ] V)
    (hT : ∀ x y, T (x + y) = T x + T y) (hU : ∀ x y, U (x + y) = U x + U y)
    (sT : ∀ a x, T (a • x) = D a • x + P a • T x)
    (sU : ∀ a x, U (a • x) = D a • x + P a • U x) :
    let t (x : J → A) := ∑ k, e (x (ι.symm k)) ⊗ₜ[ℂ] b k
    let u (x : J → A) := ∑ i, e (x (p i)) ⊗ₜ[ℂ] v i
    (∀ j, ∃ x y, (N * Ring.inverse M) x = y ∧
      T (t (M (Pi.basisFun A J j))) = t x ∧ U (u (N (Pi.basisFun A J j))) = u y) →
    ∀ k, ∃ s : K → B, T ((1 : B) ⊗ₜ[ℂ] b k) = ∑ k', s k' ⊗ₜ[ℂ] b k' ∧
      U (∑ i, ψ i k ⊗ₜ[ℂ] v i) = ∑ i, (∑ k', s k' * ψ i k') ⊗ₜ[ℂ] v i := by
  intro t u hder
  obtain ⟨hφ, hgen, hcoord⟩ := finiteSlice_frame_coordinates e ι p M N hM ψ hψ
  refine finiteSlice_standard_columns_of_frame b v ψ D P T U hT hU sT sU _ _ hφ hgen ?_
  intro j
  obtain ⟨x, y, hxy, hx, hy⟩ := hder j
  obtain ⟨r, hr, hr'⟩ := hcoord x y hxy
  refine ⟨r, hx.trans ?_, hy.trans ?_⟩
  · exact Finset.sum_congr rfl fun k _ => congrArg (fun a : B => a ⊗ₜ[ℂ] b k) (hr k)
  · exact Finset.sum_congr rfl fun i _ => congrArg (fun a : B => a ⊗ₜ[ℂ] v i) (hr' i)

end HodgeAtoms
