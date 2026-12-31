module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.signed_coordinate_contraction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.signed_coordinate_contraction

public section

namespace HodgeAtoms

/-- Koszul identity for a signed coordinate contraction: moving a left factor `b`
past the first coefficient vector (with the coefficientwise twist on the second
vector contributing a sign-like factor `s` that commutes with everything) pulls
`b` out to the left of `a`, at the cost of the factor `s`. -/
theorem signedCoordinateContraction_koszul {S J K : Type*} [Ring S] [Fintype J]
    (twist : J → S →+ S) (kernel : J → J → K → S)
    (a b s : S) (x y : J → S)
    (h : ∀ i j, x i ≠ 0 → x i * b = b * x i ∧
      twist i (b * y j) = s * (b * twist i (y j)))
    (hs : ∀ t : S, Commute s t) (k : K) :
    signedCoordinateContraction twist kernel (fun i => a * x i) (fun j => b * y j) k =
      s * (a * b * signedCoordinateContraction twist kernel x y k) := by
  have hexp : ∀ (x y : J → S) (k : K),
      signedCoordinateContraction twist kernel x y k =
        ∑ i, ∑ j, (x i * twist i (y j)) * kernel i j k := by
    intro x y k
    rw [signedCoordinateContraction.eq_def]
    rfl
  rw [hexp, hexp, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hx : x i = 0
  · simp [hx]
  · obtain ⟨hcomm, htw⟩ := h i j hx
    rw [htw]
    have hxs : ∀ z : S, x i * (s * z) = s * (x i * z) := fun z => by
      rw [← mul_assoc, (hs (x i)).symm.eq, mul_assoc]
    have hxa : ∀ z : S, x i * (b * z) = b * (x i * z) := fun z => by
      rw [← mul_assoc, hcomm, mul_assoc]
    have has : ∀ z : S, a * (s * z) = s * (a * z) := fun z => by
      rw [← mul_assoc, (hs a).symm.eq, mul_assoc]
    simp only [mul_assoc]
    rw [hxs, has, hxa]

end HodgeAtoms
