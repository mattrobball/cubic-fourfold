module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.PiL2

public section

namespace HodgeAtoms

/-- A finite product of real Euclidean coordinate spaces is homeomorphic to a real Euclidean
space of the sum of their dimensions. -/
@[blueprint "finite_product_euclidean_homeomorph"]
theorem exists_homeomorph_finite_product_euclidean
    (k : ℕ) {d : Fin k → ℕ} :
    Nonempty (((i : Fin k) → ℝ × EuclideanSpace ℝ (Fin (d i))) ≃ₜ
      EuclideanSpace ℝ (Fin (k + ∑ i, d i))) := by
  have hsum : k + ∑ i : Fin k, d i = ∑ i : Fin k, (d i + 1) := by
    have h1 : ∑ i : Fin k, (1 : ℕ) = k := by simp
    rw [Finset.sum_add_distrib, h1]
    omega
  have h1 := fun i => (EuclideanSpace.consEquivL ℝ (d i)).toHomeomorph
  have h2 := (PiLp.homeomorph 2
    (fun i : Fin k => PiLp 2 fun _ : Fin (d i + 1) => ℝ)).symm
  have h3 := (LinearIsometryEquiv.piLpCurry ℝ 2
    (fun (i : Fin k) (_ : Fin (d i + 1)) => ℝ)).symm.toHomeomorph
  have h4 := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSigmaFinEquiv (m := k) (n := fun i => d i + 1))).toHomeomorph
  have h5 := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hsum)).toHomeomorph
  exact ⟨((((Homeomorph.piCongrRight h1).trans h2).trans h3).trans h4).trans h5.symm⟩

end HodgeAtoms
