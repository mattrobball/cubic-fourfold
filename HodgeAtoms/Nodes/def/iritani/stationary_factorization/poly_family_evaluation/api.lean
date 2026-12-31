module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyMonomial
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyVar
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyMonomial
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyVar
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_evaluation
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Laurent

public noncomputable section

open scoped TensorProduct Classical

namespace HodgeAtoms.QRR

open HodgeAtoms

/-- There is a complex algebra homomorphism from `Poly Γ w` to the signed series ring on the
effective cone that sends the monomial `λ⁻ⁿ Q^d` to the series at `(coord (n, d), 0)` and each
variable `x_j` to the series at `(0, j)`. -/
theorem exists_polyFamilyEvaluation
    {Γ J Lam : Type} [AddCommMonoid Γ] [LinearOrder J] [AddCommGroup Lam]
    (w : J → ℤ) (Eff : AddSubmonoid Lam)
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (coord : (ℕ × Γ) →+ Lam)
    (hcoord : ∀ d, coord d ∈ Eff)
    (hfib : ∀ l, {d : ℕ × Γ | coord d = l}.Finite) :
    ∃ F : Poly Γ w →ₐ[ℂ] TwistSeries (familyTwist w (effMonomialCone (BW := J) Eff) hEff),
      (∀ (n : ℕ) (d : Γ), F (polyMonomial Γ w n d) =
        familySeries w (effMonomialCone (BW := J) Eff) hEff
          (fun s => if s = (coord (n, d), 0) then 1 else 0)) ∧
      (∀ j : J, F (polyVar Γ w j) =
        familySeries w (effMonomialCone (BW := J) Eff) hEff
          (fun s => if s = (0, Finsupp.single j 1) then 1 else 0)) := by
  classical
  let emb : Poly Γ w →ₐ[ℂ] EulerPoly (ℕ × Γ) w :=
    Algebra.TensorProduct.map
      (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ
        (AddMonoidHom.prod (0 : (ℕ × Γ) →+ ℤ) (AddMonoidHom.id (ℕ × Γ))))
      (AlgHom.id ℂ (BulkSuperPolynomialAlgebra ℂ w))
  have hemb_mon : ∀ (n : ℕ) (d : Γ),
      emb (polyMonomial Γ w n d) = eulerPolyMonomial (ℕ × Γ) w 0 (n, d) := by
    intro n d
    change (Algebra.TensorProduct.map
      (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ
        (AddMonoidHom.prod (0 : (ℕ × Γ) →+ ℤ) (AddMonoidHom.id (ℕ × Γ))))
      (AlgHom.id ℂ (BulkSuperPolynomialAlgebra ℂ w)))
      (AddMonoidAlgebra.single (n, d) (1 : ℂ) ⊗ₜ[ℂ]
        (1 : BulkSuperPolynomialAlgebra ℂ w)) =
      (AddMonoidAlgebra.single ((0 : ℤ), (n, d)) (1 : ℂ) ⊗ₜ[ℂ]
        (1 : BulkSuperPolynomialAlgebra ℂ w) :
        AddMonoidAlgebra ℂ (ℤ × (ℕ × Γ)) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ w)
    rw [Algebra.TensorProduct.map_tmul, AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomain_single, map_one]
    have hpt : (AddMonoidHom.prod (0 : (ℕ × Γ) →+ ℤ) (AddMonoidHom.id (ℕ × Γ))) (n, d) =
        (0, (n, d)) := rfl
    rw [hpt]
  have hemb_var : ∀ j : J, emb (polyVar Γ w j) = eulerPolyVar (ℕ × Γ) w j := by
    intro j
    change (Algebra.TensorProduct.map
      (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ
        (AddMonoidHom.prod (0 : (ℕ × Γ) →+ ℤ) (AddMonoidHom.id (ℕ × Γ))))
      (AlgHom.id ℂ (BulkSuperPolynomialAlgebra ℂ w)))
      ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ w j) =
      ((1 : AddMonoidAlgebra ℂ (ℤ × (ℕ × Γ))) ⊗ₜ[ℂ] bulkGenerator ℂ w j :
        AddMonoidAlgebra ℂ (ℤ × (ℕ × Γ)) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ w)
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl
  obtain ⟨Θ, hΘ_mon, hΘ_var, -⟩ :=
    HodgeAtoms.exists_stageEvaluation (Γ := ℕ × Γ) (J := J) (Lam := Lam)
      (ω := fun _ : ℕ × Γ => (0 : ℝ)) (degx := w) (pos := fun _ : J => (0 : ℕ))
      (Eff := Eff) (hEff := hEff) (coord := coord) hcoord hfib
  let R := TwistSeries (familyTwist w (effMonomialCone (BW := J) Eff) hEff)
  let evalOne : LaurentPolynomial R →ₐ[ℂ] R :=
    AddMonoidAlgebra.liftNCAlgHom (AlgHom.id ℂ R)
      (1 : Multiplicative ℤ →* R)
      (fun x y => by
        change Commute x (1 : R)
        exact Commute.one_right x)
  have evalOne_C : ∀ r : R, evalOne (LaurentPolynomial.C r) = r := by
    intro r
    rw [← LaurentPolynomial.single_eq_C r]
    change AddMonoidAlgebra.liftNC (AlgHom.id ℂ R : R →+ R)
      (1 : Multiplicative ℤ →* R) (AddMonoidAlgebra.single (0 : ℤ) r) = r
    rw [AddMonoidAlgebra.liftNC_single, MonoidHom.one_apply]
    simp
  have evalOne_T : ∀ a : ℤ, evalOne (LaurentPolynomial.T a) = 1 := by
    intro a
    change AddMonoidAlgebra.liftNC (AlgHom.id ℂ R : R →+ R)
      (1 : Multiplicative ℤ →* R) (AddMonoidAlgebra.single a (1 : R)) = 1
    rw [AddMonoidAlgebra.liftNC_single, MonoidHom.one_apply]
    simp
  refine ⟨evalOne.comp (Θ.comp emb), ?_, ?_⟩
  · intro n d
    change evalOne (Θ (emb (polyMonomial Γ w n d))) =
      familySeries w (effMonomialCone (BW := J) Eff) hEff
        (fun s => if s = (coord (n, d), 0) then 1 else 0)
    rw [hemb_mon n d, hΘ_mon 0 (n, d), LaurentPolynomial.T_zero, mul_one]
    exact evalOne_C _
  · intro j
    change evalOne (Θ (emb (polyVar Γ w j))) =
      familySeries w (effMonomialCone (BW := J) Eff) hEff
        (fun s => if s = (0, Finsupp.single j 1) then 1 else 0)
    rw [hemb_var j, hΘ_var j]
    exact evalOne_C _

end HodgeAtoms.QRR
