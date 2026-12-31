module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import HodgeAtoms.Nodes.Concepts.NonnegativeZCoefficientSubring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms.QRR

/-- Unfolding equation for `laurentPolyMonomial`. -/
theorem laurentPolyMonomial_def {Γ J : Type} [AddCommMonoid Γ] (degx : J → ℤ) (a : ℤ) (d : Γ) :
    HEq (laurentPolyMonomial Γ degx a d)
      ((AddMonoidAlgebra.single (a, d) (1 : ℂ) ⊗ₜ[ℂ] (1 : BulkSuperPolynomialAlgebra ℂ degx) :
        AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx)) := by
  rfl

/-- Unfolding equation for `laurentPolyVar`. -/
theorem laurentPolyVar_def {Γ J : Type} [AddCommMonoid Γ] (degx : J → ℤ) (j : J) :
    HEq (laurentPolyVar Γ degx j)
      (((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j :
        AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx)) := by
  rfl

theorem EulerPoly_def (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ) :
    EulerPoly Γ degx =
      (AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx) := by
  rfl

theorem eulerPolyMonomial_def (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ) (a : ℤ)
    (d : Γ) :
    HEq (eulerPolyMonomial Γ degx a d)
      ((AddMonoidAlgebra.single (a, d) (1 : ℂ) ⊗ₜ[ℂ] (1 : BulkSuperPolynomialAlgebra ℂ degx) :
        AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx)) := by
  rfl

theorem eulerPolyVar_def (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ) (j : J) :
    HEq (eulerPolyVar Γ degx j)
      (((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j :
        AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx)) := by
  rfl

theorem laurentFiltration_eq_span {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ)
    (pos : J → ℕ) (n : ℕ) :
    laurentFiltration ω degx pos n =
      TwoSidedIdeal.asIdeal
        (TwoSidedIdeal.span (laurentFiltrationGenerators ω degx pos (n + 1))) := by
  rfl

theorem eulerPolyMonomial_mul (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ)
    (a b : ℤ) (d e : Γ) :
    eulerPolyMonomial Γ degx a d * eulerPolyMonomial Γ degx b e =
      eulerPolyMonomial Γ degx (a + b) (d + e) := by
  have h :
      (AddMonoidAlgebra.single (a, d) (1 : ℂ) ⊗ₜ[ℂ] (1 : BulkSuperPolynomialAlgebra ℂ degx) :
        AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx) *
      (AddMonoidAlgebra.single (b, e) (1 : ℂ) ⊗ₜ[ℂ] (1 : BulkSuperPolynomialAlgebra ℂ degx)) =
      AddMonoidAlgebra.single (a + b, d + e) (1 : ℂ) ⊗ₜ[ℂ]
        (1 : BulkSuperPolynomialAlgebra ℂ degx) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single, mul_one, mul_one]
    rfl
  exact h

theorem eulerPolyMonomial_zero (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ) :
    eulerPolyMonomial Γ degx 0 0 = 1 := by
  rfl

theorem novikovFiltrationGenerators_def {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ)
    (degx : J → ℤ) (pos : J → ℕ) (N : ℕ) :
    novikovFiltrationGenerators ω degx pos N =
      {p | (∃ d : Γ, (N : ℝ) ≤ ω d ∧ p = eulerPolyMonomial Γ degx 0 d) ∨
        (∃ ℓ : List J, N ≤ ℓ.length ∧ (∀ j ∈ ℓ, pos j < N) ∧
          p = (ℓ.map (eulerPolyVar Γ degx)).prod) ∨
        ∃ j : J, N ≤ pos j ∧ p = eulerPolyVar Γ degx j} := by
  rfl

theorem novikovFiltration_def {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ)
    (pos : J → ℕ) (n : ℕ) :
    novikovFiltration ω degx pos n =
      TwoSidedIdeal.asIdeal (TwoSidedIdeal.span (novikovFiltrationGenerators ω degx pos (n + 1))) := by
  rfl

/-- Unfolding equation for `laurentFiltration`. -/
theorem laurentFiltration_def {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ)
    (pos : J → ℕ) (n : ℕ) :
    laurentFiltration ω degx pos n =
      TwoSidedIdeal.asIdeal
        (TwoSidedIdeal.span (laurentFiltrationGenerators ω degx pos (n + 1))) := by
  rfl

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)

theorem eulerStageTransition_def (n : ℕ) :
    eulerStageTransition ω degx pos n =
      Ideal.Quotient.factorₐ ℂ (novikovFiltration_descending ω degx pos n) := by
  rfl

theorem laurentToEulerPoly_T (k : ℤ) :
    laurentToEulerPoly Γ degx (LaurentPolynomial.T k) = eulerPolyMonomial Γ degx k 0 := by
  change (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl ℤ Γ)
    (AddMonoidAlgebra.single k (1 : ℂ))) ⊗ₜ[ℂ] (1 : BulkSuperPolynomialAlgebra ℂ degx) = _
  rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

theorem laurentToEulerStage_def (n : ℕ) :
    laurentToEulerStage ω degx pos n =
      (Ideal.Quotient.mkₐ ℂ (novikovFiltration ω degx pos n)).comp (laurentToEulerPoly Γ degx) := by
  rfl

theorem eulerStageTwist_mk (degΓ : Γ →+ ℤ) (q : ℤ) (n : ℕ) (x : EulerPoly Γ degx) :
    eulerStageTwist ω degx pos degΓ q n (Ideal.Quotient.mk (novikovFiltration ω degx pos n) x) =
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerKoszulTwist degx degΓ q x) := by
  rfl

theorem eulerLaurentTransition_apply (n : ℕ) (f : LaurentSeries (EulerStage ω degx pos (n + 1))) :
    eulerLaurentTransition ω degx pos n f = f.map (eulerStageTransition ω degx pos n) := by
  show (HahnSeries.mapAlgHom (Γ := ℤ) (eulerStageTransition ω degx pos n)).toLinearMap f = _
  rw [AlgHom.toLinearMap_apply, HahnSeries.mapAlgHom_apply]

theorem eulerLoopTransition_def (H : Type) [AddCommGroup H] [Module ℂ H] (n : ℕ) :
    eulerLoopTransition ω degx pos H n =
      TensorProduct.map (eulerLaurentTransition ω degx pos n) LinearMap.id := by
  rfl

theorem eulerLoopStagePositive_def (H : Type) [AddCommGroup H] [Module ℂ H] (n : ℕ) :
    eulerLoopStagePositive ω degx pos H n =
      Submodule.span ℂ {t | ∃ (φ : H) (f : LaurentSeries (EulerStage ω degx pos n)),
        f ∈ Nodes.Concepts.nonnegativeZCoefficientSubring (EulerStage ω degx pos n) ∧
          t = f ⊗ₜ[ℂ] φ} := by
  rfl

/-- Unfolding equation for `laurentLoopCoeff`. -/
theorem laurentLoopCoeff_def {H : Type} [AddCommGroup H] [Module ℂ H] (n : ℕ) (k : ℤ) :
    laurentLoopCoeff (H := H) ω degx pos n k =
      LinearMap.rTensor H (HahnSeries.coeff.linearMap k) := by
  rfl

theorem eulerLoopCoeff_def (H : Type) [AddCommGroup H] [Module ℂ H] (n : ℕ) (k : ℤ) :
    eulerLoopCoeff ω degx pos H n k =
      LinearMap.rTensor H (HahnSeries.coeff.linearMap k) := by
  rfl

theorem eulerStageCorrelator_def {Γ₀ H : Type} [AddCommGroup H] [Module ℂ H]
    {I : Type} [Fintype I] (degΓ : Γ →+ ℤ)
    (corr : ∀ m : ℕ, Γ₀ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (n : ℕ) {m : ℕ} (d : Γ₀)
    (t : Fin m → EulerStage ω degx pos n ⊗[ℂ] H) (k : Fin m → ℕ) :
    eulerStageCorrelator ω degx pos degΓ corr φ deg n d t k =
      ∑ i : Fin m → I,
        (List.ofFn fun j : Fin m =>
          eulerStageTwist ω degx pos degΓ (∑ l : Fin m, if l < j then (deg (i l) : ℤ) else 0) n
            ((φ.baseChange (EulerStage ω degx pos n)).repr (t j) (i j))).prod *
          laurentToEulerStage ω degx pos n (corr m d (fun j => φ (i j)) k) := by
  rfl

theorem insertLaurentClass_tmul {H : Type} [AddCommGroup H] [Module ℂ H] (n : ℕ) (k₀ : ℕ)
    (g : EulerStage ω degx pos n) (u : LaurentPolynomial ℂ) (h : H) :
    insertLaurentClass ω degx pos n k₀ g (u ⊗ₜ[ℂ] h) =
      HahnSeries.single (-(k₀ : ℤ) - 1) (laurentToEulerStage ω degx pos n u * g) ⊗ₜ[ℂ] h := by
  rfl

theorem eulerStageShift_mk (w : Multiplicative Γ →* LaurentPolynomial ℂ) (n : ℕ)
    (x : EulerPoly Γ degx) :
    eulerStageShift ω degx pos w n (Ideal.Quotient.mk (novikovFiltration ω degx pos n) x) =
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyShift degx w x) := by
  rfl

theorem eulerLoopShift_tmul {H : Type} [AddCommGroup H] [Module ℂ H]
    (w : Multiplicative Γ →* LaurentPolynomial ℂ) (n : ℕ)
    (f : LaurentSeries (EulerStage ω degx pos n)) (h : H) :
    eulerLoopShift ω degx pos H w n (f ⊗ₜ[ℂ] h) =
      f.map (eulerStageShift ω degx pos w n) ⊗ₜ[ℂ] h := by
  rfl

theorem eulerStageMapMonoid_mk {Γ₁ Γ₂ : Type} [AddCommMonoid Γ₁] [AddCommMonoid Γ₂]
    (ω₁ : Γ₁ → ℝ) (ω₂ : Γ₂ → ℝ) (f : Γ₁ →+ Γ₂) (hf : ∀ d, ω₁ d ≤ ω₂ (f d)) (n : ℕ)
    (x : EulerPoly Γ₁ degx) :
    eulerStageMapMonoid degx pos ω₁ ω₂ f hf n
        (Ideal.Quotient.mk (novikovFiltration ω₁ degx pos n) x) =
      Ideal.Quotient.mk (novikovFiltration ω₂ degx pos n) (eulerPolyMapMonoid degx f x) := by
  rfl

theorem eulerLoopMapMonoid_tmul {Γ₁ Γ₂ : Type} [AddCommMonoid Γ₁] [AddCommMonoid Γ₂]
    (ω₁ : Γ₁ → ℝ) (ω₂ : Γ₂ → ℝ) {H : Type} [AddCommGroup H] [Module ℂ H]
    (f : Γ₁ →+ Γ₂) (hf : ∀ d, ω₁ d ≤ ω₂ (f d)) (n : ℕ)
    (s : LaurentSeries (EulerStage ω₁ degx pos n)) (h : H) :
    eulerLoopMapMonoid degx pos ω₁ ω₂ H f hf n (s ⊗ₜ[ℂ] h) =
      s.map (eulerStageMapMonoid degx pos ω₁ ω₂ f hf n) ⊗ₜ[ℂ] h := by
  rfl

/-- The Koszul twist fixes every Laurent scalar: `eulerKoszulTwist` acts on
`laurentToEulerPoly u` as the identity, since these elements are supported on the zero Novikov
class and the trivial bulk element. -/
theorem eulerKoszulTwist_laurentToEulerPoly (degΓ : Γ →+ ℤ) (q : ℤ) (u : LaurentPolynomial ℂ) :
    eulerKoszulTwist degx degΓ q (laurentToEulerPoly Γ degx u) =
      laurentToEulerPoly Γ degx u := by
  have h : (eulerKoszulTwist degx degΓ q).comp (laurentToEulerPoly Γ degx) =
      laurentToEulerPoly Γ degx := by
    apply LaurentPolynomial.algHom_ext
    simp only [AlgHom.comp_apply]
    rw [laurentToEulerPoly_T]
    change eulerKoszulTwist degx degΓ q (laurentPolyMonomial Γ degx 1 0) =
      laurentPolyMonomial Γ degx 1 0
    change Algebra.TensorProduct.map _ _
        (AddMonoidAlgebra.single (1, 0) (1 : ℂ) ⊗ₜ[ℂ]
          (1 : BulkSuperPolynomialAlgebra ℂ degx)) = _
    rw [Algebra.TensorProduct.map_tmul, map_one,
      AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      AddMonoidAlgebra.toMultiplicativeAlgEquiv_single, MonoidAlgebra.charTwist_single,
      AddMonoidAlgebra.toMultiplicativeAlgEquiv_symm_single]
    simp [laurentPolyMonomial]
  exact AlgHom.congr_fun h u

/-- The stage Koszul twist fixes every Laurent scalar in `EulerStage`: applying
`eulerStageTwist` to `laurentToEulerStage u` is the identity. -/
theorem eulerStageTwist_laurentToEulerStage (degΓ : Γ →+ ℤ) (q : ℤ) (n : ℕ)
    (u : LaurentPolynomial ℂ) :
    eulerStageTwist ω degx pos degΓ q n (laurentToEulerStage ω degx pos n u) =
      laurentToEulerStage ω degx pos n u := by
  have h1 : laurentToEulerStage ω degx pos n u =
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) (laurentToEulerPoly Γ degx u) := rfl
  rw [h1, eulerStageTwist_mk, eulerKoszulTwist_laurentToEulerPoly]

/-- Every Laurent scalar is central in `EulerPoly`: `laurentToEulerPoly u` commutes with every
element, since the scalar factor lies in the commutative monoid-algebra factor and is tensored
with `1`. -/
theorem commute_laurentToEulerPoly (u : LaurentPolynomial ℂ) (x : EulerPoly Γ degx) :
    Commute (laurentToEulerPoly Γ degx u) x := by
  have hform : laurentToEulerPoly Γ degx u =
      (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl ℤ Γ) u) ⊗ₜ[ℂ]
        (1 : BulkSuperPolynomialAlgebra ℂ degx) := rfl
  rw [hform]
  induction x using TensorProduct.inductionOn with
  | tmul a' b' =>
      show ((AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl ℤ Γ) u) ⊗ₜ[ℂ]
          (1 : BulkSuperPolynomialAlgebra ℂ degx)) * (a' ⊗ₜ[ℂ] b') =
        (a' ⊗ₜ[ℂ] b') * ((AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl ℤ Γ) u) ⊗ₜ[ℂ]
          (1 : BulkSuperPolynomialAlgebra ℂ degx))
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul,
        mul_comm (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl ℤ Γ) u) a']
  | add x y hx hy => exact Commute.add_right hx hy

/-- Every Laurent scalar is central in `EulerStage`: `laurentToEulerStage u` commutes with every
element of the quotient stage. -/
theorem commute_laurentToEulerStage (n : ℕ) (u : LaurentPolynomial ℂ)
    (y : EulerStage ω degx pos n) :
    Commute (laurentToEulerStage ω degx pos n u) y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h := (commute_laurentToEulerPoly degx u x).map
    (Ideal.Quotient.mkₐ ℂ (novikovFiltration ω degx pos n))
  have h1 : laurentToEulerStage ω degx pos n u =
      Ideal.Quotient.mkₐ ℂ (novikovFiltration ω degx pos n) (laurentToEulerPoly Γ degx u) := rfl
  have h2 : Ideal.Quotient.mk (novikovFiltration ω degx pos n) x =
      Ideal.Quotient.mkₐ ℂ (novikovFiltration ω degx pos n) x := rfl
  rw [h1, h2]
  exact h

/-- A Novikov monomial `Q^d` (with `λ`-exponent `0`) is central in `EulerPoly`: it lies in the
commutative monoid-algebra factor tensored with `1`. -/
theorem eulerPolyMonomial_zero_commute {Γ J : Type} [AddCommMonoid Γ] (degx : J → ℤ) (d : Γ)
    (a : EulerPoly Γ degx) :
    eulerPolyMonomial Γ degx 0 d * a = a * eulerPolyMonomial Γ degx 0 d := by
  have key : ∀ u : AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx,
      (AddMonoidAlgebra.single (0, d) (1 : ℂ) ⊗ₜ[ℂ]
          (1 : BulkSuperPolynomialAlgebra ℂ degx)) * u =
        u * (AddMonoidAlgebra.single (0, d) (1 : ℂ) ⊗ₜ[ℂ]
          (1 : BulkSuperPolynomialAlgebra ℂ degx)) := by
    haveI : LeftDistribClass (AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ]
        BulkSuperPolynomialAlgebra ℂ degx) :=
      inferInstanceAs (LeftDistribClass (EulerPoly Γ degx))
    haveI : RightDistribClass (AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ]
        BulkSuperPolynomialAlgebra ℂ degx) :=
      inferInstanceAs (RightDistribClass (EulerPoly Γ degx))
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul x y =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          mul_comm (AddMonoidAlgebra.single (0, d) (1 : ℂ)) x]
    | add u v hu hv =>
        rw [mul_add, add_mul, hu, hv]
  exact key a

/-- A bulk generator times anything lies in the left ideal it generates: even generators commute
with everything (the polynomial factor is commutative and they are tensored with `1`), and odd
generators graded-commute with tensor factors by the exterior involution formula. -/
theorem bulkGenerator_mul_mem_span_singleton {R : Type*} [CommRing R] {J : Type}
    (degx : J → ℤ) (j : J)
    (r : BulkSuperPolynomialAlgebra R degx) :
    bulkGenerator R degx j * r ∈ Ideal.span {bulkGenerator R degx j} := by
  induction r using TensorProduct.inductionOn with
  | tmul e o =>
      rw [Ideal.mem_span_singleton']
      by_cases hj : Even (degx j)
      · refine ⟨e ⊗ₜ[R] o, ?_⟩
        have hbg : bulkGenerator R degx j =
            MvPolynomial.X ⟨j, hj⟩ ⊗ₜ[R]
              (1 : ExteriorAlgebra R ({j' : J // Odd (degx j')} →₀ R)) := by
          simp [bulkGenerator, hj]
        rw [hbg]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          mul_comm e (MvPolynomial.X ⟨j, hj⟩)]
      · refine ⟨e ⊗ₜ[R] CliffordAlgebra.involute (Q := (0 : QuadraticForm R
          ({j' : J // Odd (degx j')} →₀ R))) o, ?_⟩
        have hbg : bulkGenerator R degx j =
            (1 : MvPolynomial {j' : J // Even (degx j')} R) ⊗ₜ[R]
              ExteriorAlgebra.ι R (Finsupp.single ⟨j, Int.not_even_iff_odd.mp hj⟩ (1 : R)) := by
          simp [bulkGenerator, hj]
        rw [hbg]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          ExteriorAlgebra.ι_mul_eq_involute_mul]
  | add r₁ r₂ h₁ h₂ =>
      rw [mul_add]
      exact add_mem h₁ h₂

/-- A product of bulk generators times anything lies in the left ideal it generates, by induction
on the list using the single-generator case. -/
theorem bulkGeneratorProd_mul_mem_span_singleton {R : Type*} [CommRing R] {J : Type}
    (degx : J → ℤ) (ℓ : List J)
    (r : BulkSuperPolynomialAlgebra R degx) :
    (ℓ.map (bulkGenerator R degx)).prod * r ∈
      Ideal.span {(ℓ.map (bulkGenerator R degx)).prod} := by
  induction ℓ generalizing r with
  | nil =>
      simp only [List.map_nil, List.prod_nil, one_mul]
      exact Ideal.mem_span_singleton'.mpr ⟨r, mul_one r⟩
  | cons j ℓ ih =>
      simp only [List.map_cons, List.prod_cons]
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (ih r)
      obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton'.mp
        (bulkGenerator_mul_mem_span_singleton degx j a)
      refine Ideal.mem_span_singleton'.mpr ⟨a', ?_⟩
      rw [mul_assoc, ← ha, ← mul_assoc, ← mul_assoc, ← ha', mul_assoc]

/-- A product of Euler variables times anything lies in the left ideal it generates. -/
theorem eulerPolyVarProd_mul_mem_span_singleton {Γ J : Type} [AddCommMonoid Γ] (degx : J → ℤ)
    (ℓ : List J) (a : EulerPoly Γ degx) :
    (ℓ.map (eulerPolyVar Γ degx)).prod * a ∈
      Ideal.span {(ℓ.map (eulerPolyVar Γ degx)).prod} := by
  have hform : ∀ ℓ' : List J, (ℓ'.map (eulerPolyVar Γ degx)).prod =
      (1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] (ℓ'.map (bulkGenerator ℂ degx)).prod := by
    intro ℓ'
    induction ℓ' with
    | nil =>
        simp only [List.map_nil, List.prod_nil]
        exact Algebra.TensorProduct.one_def
    | cons j ℓ' ih =>
        have h : ((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j) *
            ((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ]
              (ℓ'.map (bulkGenerator ℂ degx)).prod) =
            (1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ]
              (bulkGenerator ℂ degx j * (ℓ'.map (bulkGenerator ℂ degx)).prod) := by
          simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        simp only [List.map_cons, List.prod_cons, ih]
        exact h
  have key : ∀ u : AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx,
      ((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] (ℓ.map (bulkGenerator ℂ degx)).prod) * u ∈
        Ideal.span {((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ]
          (ℓ.map (bulkGenerator ℂ degx)).prod)} := by
    haveI : LeftDistribClass (AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ]
        BulkSuperPolynomialAlgebra ℂ degx) :=
      inferInstanceAs (LeftDistribClass (EulerPoly Γ degx))
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul l r =>
        obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp
          (bulkGeneratorProd_mul_mem_span_singleton degx ℓ r)
        rw [Ideal.mem_span_singleton']
        exact ⟨l ⊗ₜ[ℂ] t, by
          simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ht]⟩
    | add u v hu hv =>
        rw [mul_add]
        exact add_mem hu hv
  rw [hform ℓ]
  exact key a

/-- A Novikov monomial commutes with a single Euler variable (they live in opposite tensor
factors). -/
theorem eulerPolyMonomial_zero_mul_eulerPolyVar_comm {Γ J : Type} [AddCommMonoid Γ]
    (degx : J → ℤ) (d : Γ) (j : J) :
    eulerPolyMonomial Γ degx 0 d * eulerPolyVar Γ degx j =
      eulerPolyVar Γ degx j * eulerPolyMonomial Γ degx 0 d := by
  have h : (AddMonoidAlgebra.single (0, d) (1 : ℂ) ⊗ₜ[ℂ]
        (1 : BulkSuperPolynomialAlgebra ℂ degx)) *
        ((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j) =
      ((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j) *
        (AddMonoidAlgebra.single (0, d) (1 : ℂ) ⊗ₜ[ℂ]
          (1 : BulkSuperPolynomialAlgebra ℂ degx)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact h


/-- The Euler shift of a monomial `λ^k Q^d` multiplies it by the shifted Novikov factor. -/
theorem eulerPolyShift_monomial (w : Multiplicative Γ →* LaurentPolynomial ℂ) (k : ℤ) (d : Γ) :
    eulerPolyShift degx w (eulerPolyMonomial Γ degx k d) =
      eulerPolyMonomial Γ degx k d * laurentToEulerPoly Γ degx (w (Multiplicative.ofAdd d)) := by
  change Algebra.TensorProduct.map _ (AlgHom.id ℂ _)
      (AddMonoidAlgebra.single (k, d) (1 : ℂ) ⊗ₜ[ℂ] (1 : BulkSuperPolynomialAlgebra ℂ degx)) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AddMonoidAlgebra.lift_single]
  simp only [one_smul]
  have hmul : (AddMonoidAlgebra.single (k, d) (1 : ℂ) ⊗ₜ[ℂ]
        (1 : BulkSuperPolynomialAlgebra ℂ degx)) *
      (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl ℤ Γ)
          (w (Multiplicative.ofAdd d)) ⊗ₜ[ℂ] (1 : BulkSuperPolynomialAlgebra ℂ degx)) =
      (AddMonoidAlgebra.single (k, d) (1 : ℂ) *
        AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl ℤ Γ)
          (w (Multiplicative.ofAdd d))) ⊗ₜ[ℂ] (1 : BulkSuperPolynomialAlgebra ℂ degx) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  exact hmul.symm

/-- The Euler shift fixes every Laurent scalar in `EulerPoly`. -/
theorem eulerPolyShift_laurentToEulerPoly (w : Multiplicative Γ →* LaurentPolynomial ℂ)
    (u : LaurentPolynomial ℂ) :
    eulerPolyShift degx w (laurentToEulerPoly Γ degx u) = laurentToEulerPoly Γ degx u := by
  have hcomp : (eulerPolyShift degx w).comp (laurentToEulerPoly Γ degx) =
      laurentToEulerPoly Γ degx := by
    apply LaurentPolynomial.algHom_ext
    rw [AlgHom.comp_apply, laurentToEulerPoly_T, eulerPolyShift_monomial]
    simp
  exact DFunLike.congr_fun hcomp u

/-- The stage Euler shift fixes every Laurent scalar in `EulerStage`. -/
theorem eulerStageShift_laurentToEulerStage (w : Multiplicative Γ →* LaurentPolynomial ℂ)
    (n : ℕ) (u : LaurentPolynomial ℂ) :
    eulerStageShift ω degx pos w n (laurentToEulerStage ω degx pos n u) =
      laurentToEulerStage ω degx pos n u := by
  have hmk : laurentToEulerStage ω degx pos n u =
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) (laurentToEulerPoly Γ degx u) := rfl
  rw [hmk, eulerStageShift_mk, eulerPolyShift_laurentToEulerPoly]

/-- The Euler shift commutes with the Koszul twist on `EulerPoly`: on the monomial basis the
Koszul twist is a scalar and the shift multiplies a monomial by a Laurent scalar, which the
Koszul twist fixes. -/
theorem eulerKoszulTwist_eulerPolyShift_commute [LinearOrder J] (degΓ : Γ →+ ℤ) (q : ℤ)
    (w : Multiplicative Γ →* LaurentPolynomial ℂ) (x : EulerPoly Γ degx) :
    eulerPolyShift degx w (eulerKoszulTwist degx degΓ q x) =
      eulerKoszulTwist degx degΓ q (eulerPolyShift degx w x) := by
  classical
  have hbasis : ∀ i, laurentPolyBasis Γ degx i =
      AddMonoidAlgebra.single i.1 (1 : ℂ) ⊗ₜ[ℂ]
        ((MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ) i.2.1 ⊗ₜ[ℂ]
          (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra
            i.2.2) := by
    intro i
    change ((AddMonoidAlgebra.basis (ℤ × Γ) ℂ).tensorProduct
      ((MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra)) i = _
    rw [Module.Basis.tensorProduct_apply', Module.Basis.tensorProduct_apply',
      AddMonoidAlgebra.basis_apply]
  have hkos : ∀ i, ∃ c : ℂ, eulerKoszulTwist degx degΓ q (laurentPolyBasis Γ degx i) =
      c • laurentPolyBasis Γ degx i := by
    intro i
    have hmem : laurentPolyBasis Γ degx i ∈
        (laurentPolyGrading degΓ degx).piece (laurentPolyDegree degΓ degx i) := by
      rw [laurentPolyGrading, TauCeti.InternalGrading.mem_map_piece_iff]
      simpa using (TauCeti.InternalGrading.single_mem_finsupp_piece
        (g := laurentPolyDegree degΓ degx) i (1 : ℂ))
    have h := TauCeti.InternalGrading.koszulTwist_apply_of_mem
      (laurentPolyGrading degΓ degx) hmem q
    rw [laurentPolyGrading_koszulTwist] at h
    exact ⟨_, h⟩
  have hshiftbasis : ∀ i, eulerPolyShift degx w (laurentPolyBasis Γ degx i) =
      laurentPolyBasis Γ degx i *
        laurentToEulerPoly Γ degx (w (Multiplicative.ofAdd i.1.2)) := by
    intro i
    rw [hbasis i]
    have hlaur : laurentToEulerPoly Γ degx (w (Multiplicative.ofAdd i.1.2)) =
        (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl ℤ Γ)
            (w (Multiplicative.ofAdd i.1.2))) ⊗ₜ[ℂ]
          (1 : BulkSuperPolynomialAlgebra ℂ degx) := rfl
    rw [hlaur]
    change Algebra.TensorProduct.map _ (AlgHom.id ℂ _) _ = _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AddMonoidAlgebra.lift_single]
    simp only [one_smul]
    have hmul : (AddMonoidAlgebra.single i.1 (1 : ℂ) ⊗ₜ[ℂ]
          ((MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ) i.2.1 ⊗ₜ[ℂ]
            (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra
              i.2.2)) *
        (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl ℤ Γ)
            (w (Multiplicative.ofAdd i.1.2)) ⊗ₜ[ℂ] (1 : BulkSuperPolynomialAlgebra ℂ degx)) =
      (AddMonoidAlgebra.single i.1 (1 : ℂ) *
        AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl ℤ Γ)
          (w (Multiplicative.ofAdd i.1.2))) ⊗ₜ[ℂ]
        ((MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ) i.2.1 ⊗ₜ[ℂ]
          (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra
            i.2.2) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    exact hmul.symm
  have hlin : ((eulerPolyShift degx w).comp (eulerKoszulTwist degx degΓ q)).toLinearMap =
      ((eulerKoszulTwist degx degΓ q).comp (eulerPolyShift degx w)).toLinearMap := by
    apply (laurentPolyBasis Γ degx).ext
    intro i
    obtain ⟨c, hc⟩ := hkos i
    simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply]
    rw [hc, map_smul, hshiftbasis i, map_mul, hc,
      eulerKoszulTwist_laurentToEulerPoly, smul_mul_assoc]
  exact LinearMap.congr_fun hlin x

/-- The stage Euler shift commutes with the stage Koszul twist. -/
theorem eulerStageShift_eulerStageTwist_commute [LinearOrder J]
    (w : Multiplicative Γ →* LaurentPolynomial ℂ) (degΓ : Γ →+ ℤ) (q : ℤ) (n : ℕ)
    (y : EulerStage ω degx pos n) :
    eulerStageShift ω degx pos w n (eulerStageTwist ω degx pos degΓ q n y) =
      eulerStageTwist ω degx pos degΓ q n (eulerStageShift ω degx pos w n y) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := novikovFiltration ω degx pos n) y
  rw [eulerStageTwist_mk, eulerStageShift_mk, eulerStageShift_mk, eulerStageTwist_mk,
    eulerKoszulTwist_eulerPolyShift_commute]



/-- The Novikov monoid map of a monomial `λ^k Q^d` is the monomial at the mapped class. -/
theorem eulerPolyMapMonoid_monomial {Γ₁ Γ₂ : Type} [AddCommMonoid Γ₁] [AddCommMonoid Γ₂]
    (f : Γ₁ →+ Γ₂) (k : ℤ) (d : Γ₁) :
    eulerPolyMapMonoid degx f (eulerPolyMonomial Γ₁ degx k d) =
      eulerPolyMonomial Γ₂ degx k (f d) := by
  change Algebra.TensorProduct.map _ (AlgHom.id ℂ _)
      (AddMonoidAlgebra.single (k, d) (1 : ℂ) ⊗ₜ[ℂ] (1 : BulkSuperPolynomialAlgebra ℂ degx)) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

/-- The Novikov monoid map fixes every Laurent scalar in `EulerPoly`. -/
theorem eulerPolyMapMonoid_laurentToEulerPoly {Γ₁ Γ₂ : Type} [AddCommMonoid Γ₁] [AddCommMonoid Γ₂]
    (f : Γ₁ →+ Γ₂) (u : LaurentPolynomial ℂ) :
    eulerPolyMapMonoid degx f (laurentToEulerPoly Γ₁ degx u) = laurentToEulerPoly Γ₂ degx u := by
  have hcomp : (eulerPolyMapMonoid degx f).comp (laurentToEulerPoly Γ₁ degx) =
      laurentToEulerPoly Γ₂ degx := by
    apply LaurentPolynomial.algHom_ext
    rw [AlgHom.comp_apply, laurentToEulerPoly_T, eulerPolyMapMonoid_monomial]
    simp only [map_zero, laurentToEulerPoly_T]
  exact DFunLike.congr_fun hcomp u

/-- The stage Novikov monoid map fixes every Laurent scalar in `EulerStage`. -/
theorem eulerStageMapMonoid_laurentToEulerStage {Γ₁ Γ₂ : Type} [AddCommMonoid Γ₁] [AddCommMonoid Γ₂]
    (ω₁ : Γ₁ → ℝ) (ω₂ : Γ₂ → ℝ) (f : Γ₁ →+ Γ₂) (hf : ∀ d, ω₁ d ≤ ω₂ (f d)) (n : ℕ)
    (u : LaurentPolynomial ℂ) :
    eulerStageMapMonoid degx pos ω₁ ω₂ f hf n (laurentToEulerStage ω₁ degx pos n u) =
      laurentToEulerStage ω₂ degx pos n u := by
  have hmk1 : laurentToEulerStage ω₁ degx pos n u =
      Ideal.Quotient.mk (novikovFiltration ω₁ degx pos n) (laurentToEulerPoly Γ₁ degx u) := rfl
  have hmk2 : laurentToEulerStage ω₂ degx pos n u =
      Ideal.Quotient.mk (novikovFiltration ω₂ degx pos n) (laurentToEulerPoly Γ₂ degx u) := rfl
  rw [hmk1, eulerStageMapMonoid_mk, eulerPolyMapMonoid_laurentToEulerPoly, ← hmk2]

/-- Composition of Novikov monoid maps on `EulerPoly`. -/
theorem eulerPolyMapMonoid_comp_apply {Γ₁ Γ₂ Γ₃ : Type} [AddCommMonoid Γ₁] [AddCommMonoid Γ₂]
    [AddCommMonoid Γ₃] (f₁ : Γ₁ →+ Γ₂) (f₂ : Γ₂ →+ Γ₃) (x : EulerPoly Γ₁ degx) :
    eulerPolyMapMonoid degx f₂ (eulerPolyMapMonoid degx f₁ x) =
      eulerPolyMapMonoid degx (f₂.comp f₁) x := by
  have hcomp : (eulerPolyMapMonoid degx f₂).comp (eulerPolyMapMonoid degx f₁) =
      eulerPolyMapMonoid degx (f₂.comp f₁) := by
    show (Algebra.TensorProduct.map _ _).comp (Algebra.TensorProduct.map _ _) =
      Algebra.TensorProduct.map _ _
    rw [← Algebra.TensorProduct.map_comp, ← AddMonoidAlgebra.mapDomainAlgHom_comp]
    have hprod : (AddMonoidHom.prodMap (AddMonoidHom.id ℤ) f₂).comp
        (AddMonoidHom.prodMap (AddMonoidHom.id ℤ) f₁) =
        AddMonoidHom.prodMap (AddMonoidHom.id ℤ) (f₂.comp f₁) := by
      ext ⟨a, d⟩ <;> rfl
    rw [hprod]
    simp
  exact DFunLike.congr_fun hcomp x

/-- The Novikov monoid identity map on `EulerPoly` is the identity. -/
theorem eulerPolyMapMonoid_id_apply (x : EulerPoly Γ degx) :
    eulerPolyMapMonoid degx (AddMonoidHom.id Γ) x = x := by
  have hid : eulerPolyMapMonoid degx (AddMonoidHom.id Γ) = AlgHom.id ℂ _ := by
    show Algebra.TensorProduct.map _ _ = _
    have hprod : AddMonoidHom.prodMap (AddMonoidHom.id ℤ) (AddMonoidHom.id Γ) =
        AddMonoidHom.id (ℤ × Γ) := by
      ext ⟨a, d⟩ <;> rfl
    rw [hprod, AddMonoidAlgebra.mapDomainAlgHom_id, Algebra.TensorProduct.map_id]
    rfl
  exact DFunLike.congr_fun hid x

/-- Composition of stage Novikov monoid maps. -/
theorem eulerStageMapMonoid_comp_apply {Γ₁ Γ₂ Γ₃ : Type} [AddCommMonoid Γ₁] [AddCommMonoid Γ₂]
    [AddCommMonoid Γ₃] (ω₁ : Γ₁ → ℝ) (ω₂ : Γ₂ → ℝ) (ω₃ : Γ₃ → ℝ)
    (f₁ : Γ₁ →+ Γ₂) (f₂ : Γ₂ →+ Γ₃) (hf₁ : ∀ d, ω₁ d ≤ ω₂ (f₁ d))
    (hf₂ : ∀ d, ω₂ d ≤ ω₃ (f₂ d)) (hf : ∀ d, ω₁ d ≤ ω₃ ((f₂.comp f₁) d)) (n : ℕ)
    (y : EulerStage ω₁ degx pos n) :
    eulerStageMapMonoid degx pos ω₂ ω₃ f₂ hf₂ n
        (eulerStageMapMonoid degx pos ω₁ ω₂ f₁ hf₁ n y) =
      eulerStageMapMonoid degx pos ω₁ ω₃ (f₂.comp f₁) hf n y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := novikovFiltration ω₁ degx pos n) y
  rw [eulerStageMapMonoid_mk, eulerStageMapMonoid_mk, eulerStageMapMonoid_mk,
    eulerPolyMapMonoid_comp_apply]

/-- The stage Novikov monoid identity map is the identity. -/
theorem eulerStageMapMonoid_id_apply (ω : Γ → ℝ) (n : ℕ)
    (hf : ∀ d, ω d ≤ ω ((AddMonoidHom.id Γ) d)) (y : EulerStage ω degx pos n) :
    eulerStageMapMonoid degx pos ω ω (AddMonoidHom.id Γ) hf n y = y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := novikovFiltration ω degx pos n) y
  rw [eulerStageMapMonoid_mk, eulerPolyMapMonoid_id_apply]

/-- Composition of loop Novikov monoid maps. -/
theorem eulerLoopMapMonoid_comp_apply {Γ₁ Γ₂ Γ₃ : Type} [AddCommMonoid Γ₁] [AddCommMonoid Γ₂]
    [AddCommMonoid Γ₃] (ω₁ : Γ₁ → ℝ) (ω₂ : Γ₂ → ℝ) (ω₃ : Γ₃ → ℝ)
    {H : Type} [AddCommGroup H] [Module ℂ H]
    (f₁ : Γ₁ →+ Γ₂) (f₂ : Γ₂ →+ Γ₃) (hf₁ : ∀ d, ω₁ d ≤ ω₂ (f₁ d))
    (hf₂ : ∀ d, ω₂ d ≤ ω₃ (f₂ d)) (hf : ∀ d, ω₁ d ≤ ω₃ ((f₂.comp f₁) d)) (n : ℕ)
    (x : EulerLoopStage ω₁ degx pos H n) :
    eulerLoopMapMonoid degx pos ω₂ ω₃ H f₂ hf₂ n
        (eulerLoopMapMonoid degx pos ω₁ ω₂ H f₁ hf₁ n x) =
      eulerLoopMapMonoid degx pos ω₁ ω₃ H (f₂.comp f₁) hf n x := by
  induction x using TensorProduct.inductionOn with
  | tmul s h =>
      rw [eulerLoopMapMonoid_tmul, eulerLoopMapMonoid_tmul, eulerLoopMapMonoid_tmul]
      congr 1
      ext c
      simp only [HahnSeries.map_coeff]
      exact eulerStageMapMonoid_comp_apply degx pos ω₁ ω₂ ω₃ f₁ f₂ hf₁ hf₂ hf n _
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The loop Novikov monoid identity map is the identity. -/
theorem eulerLoopMapMonoid_id_apply (ω : Γ → ℝ) {H : Type} [AddCommGroup H] [Module ℂ H]
    (hf : ∀ d, ω d ≤ ω ((AddMonoidHom.id Γ) d)) (n : ℕ) (x : EulerLoopStage ω degx pos H n) :
    eulerLoopMapMonoid degx pos ω ω H (AddMonoidHom.id Γ) hf n x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul s h =>
      rw [eulerLoopMapMonoid_tmul]
      congr 1
      ext c
      simp only [HahnSeries.map_coeff]
      exact eulerStageMapMonoid_id_apply degx pos ω n hf _
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The Koszul twist commutes with a Novikov monoid map compatible with the degree
homomorphisms: on the monomial basis both twists are the same scalar. -/
theorem eulerKoszulTwist_eulerPolyMapMonoid_commute [LinearOrder J]
    {Γ₁ Γ₂ : Type} [AddCommMonoid Γ₁] [AddCommMonoid Γ₂]
    (degΓ₁ : Γ₁ →+ ℤ) (degΓ₂ : Γ₂ →+ ℤ) (f : Γ₁ →+ Γ₂)
    (hdeg : ∀ d, degΓ₂ (f d) = degΓ₁ d) (q : ℤ) (x : EulerPoly Γ₁ degx) :
    eulerKoszulTwist degx degΓ₂ q (eulerPolyMapMonoid degx f x) =
      eulerPolyMapMonoid degx f (eulerKoszulTwist degx degΓ₁ q x) := by
  classical
  have hbasis : ∀ {Γa : Type} [AddCommMonoid Γa] (i : LaurentPolyIndex Γa degx),
      laurentPolyBasis Γa degx i =
        AddMonoidAlgebra.single i.1 (1 : ℂ) ⊗ₜ[ℂ]
          ((MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ) i.2.1 ⊗ₜ[ℂ]
            (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra
              i.2.2) := by
    intro Γa _ i
    change ((AddMonoidAlgebra.basis (ℤ × Γa) ℂ).tensorProduct
      ((MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra)) i = _
    rw [Module.Basis.tensorProduct_apply', Module.Basis.tensorProduct_apply',
      AddMonoidAlgebra.basis_apply]
  have hkos : ∀ {Γa : Type} [AddCommMonoid Γa] (degΓa : Γa →+ ℤ)
      (i : LaurentPolyIndex Γa degx),
      eulerKoszulTwist degx degΓa q (laurentPolyBasis Γa degx i) =
        (((q * laurentPolyDegree degΓa degx i).negOnePow : ℤ) : ℂ) •
          laurentPolyBasis Γa degx i := by
    intro Γa _ degΓa i
    have hmem : laurentPolyBasis Γa degx i ∈
        (laurentPolyGrading degΓa degx).piece (laurentPolyDegree degΓa degx i) := by
      rw [laurentPolyGrading, TauCeti.InternalGrading.mem_map_piece_iff]
      simpa using (TauCeti.InternalGrading.single_mem_finsupp_piece
        (g := laurentPolyDegree degΓa degx) i (1 : ℂ))
    have h := TauCeti.InternalGrading.koszulTwist_apply_of_mem
      (laurentPolyGrading degΓa degx) hmem q
    rw [laurentPolyGrading_koszulTwist] at h
    exact h
  have hmapbasis : ∀ i, eulerPolyMapMonoid degx f (laurentPolyBasis Γ₁ degx i) =
      laurentPolyBasis Γ₂ degx ⟨(i.1.1, f i.1.2), i.2⟩ := by
    intro i
    rw [hbasis, hbasis]
    change Algebra.TensorProduct.map _ (AlgHom.id ℂ _) _ = _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl
  have hlin : ((eulerKoszulTwist degx degΓ₂ q).comp (eulerPolyMapMonoid degx f)).toLinearMap =
      ((eulerPolyMapMonoid degx f).comp (eulerKoszulTwist degx degΓ₁ q)).toLinearMap := by
    apply (laurentPolyBasis Γ₁ degx).ext
    intro i
    simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply]
    have hdeg' : laurentPolyDegree degΓ₂ degx ⟨(i.1.1, f i.1.2), i.2⟩ =
        laurentPolyDegree degΓ₁ degx i := by
      show 2 * i.1.1 + degΓ₂ (f i.1.2) + i.2.1.sum (fun j n => (n : ℤ) * degx j) +
          ∑ j ∈ i.2.2, degx j =
        2 * i.1.1 + degΓ₁ i.1.2 + i.2.1.sum (fun j n => (n : ℤ) * degx j) +
          ∑ j ∈ i.2.2, degx j
      rw [hdeg]
    rw [hmapbasis i, hkos degΓ₂ ⟨(i.1.1, f i.1.2), i.2⟩, hkos degΓ₁ i, map_smul,
      hmapbasis i, hdeg']
  exact LinearMap.congr_fun hlin x

/-- The stage Novikov monoid map commutes with the stage Koszul twists for
degree-compatible maps. -/
theorem eulerStageMapMonoid_eulerStageTwist_commute [LinearOrder J]
    {Γ₁ Γ₂ : Type} [AddCommMonoid Γ₁] [AddCommMonoid Γ₂]
    (ω₁ : Γ₁ → ℝ) (ω₂ : Γ₂ → ℝ) (f : Γ₁ →+ Γ₂) (hf : ∀ d, ω₁ d ≤ ω₂ (f d))
    (degΓ₁ : Γ₁ →+ ℤ) (degΓ₂ : Γ₂ →+ ℤ) (hdeg : ∀ d, degΓ₂ (f d) = degΓ₁ d)
    (q : ℤ) (n : ℕ) (y : EulerStage ω₁ degx pos n) :
    eulerStageTwist ω₂ degx pos degΓ₂ q n (eulerStageMapMonoid degx pos ω₁ ω₂ f hf n y) =
      eulerStageMapMonoid degx pos ω₁ ω₂ f hf n (eulerStageTwist ω₁ degx pos degΓ₁ q n y) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := novikovFiltration ω₁ degx pos n) y
  rw [eulerStageMapMonoid_mk, eulerStageTwist_mk, eulerStageTwist_mk, eulerStageMapMonoid_mk,
    eulerKoszulTwist_eulerPolyMapMonoid_commute degx degΓ₁ degΓ₂ f hdeg q x]

/-- The first-component Euler shift fixes the image of the second-component Novikov map on
`EulerPoly`: a monomial `Q^(0,d)` has first-component weight `w 0 = 1`. -/
theorem eulerPolyShift_fst_eulerPolyMapMonoid_inr [LinearOrder J]
    (w : Multiplicative Γ →* LaurentPolynomial ℂ) (x : EulerPoly Γ degx) :
    eulerPolyShift degx (w.comp (AddMonoidHom.fst Γ Γ).toMultiplicative)
        (eulerPolyMapMonoid degx (AddMonoidHom.inr Γ Γ) x) =
      eulerPolyMapMonoid degx (AddMonoidHom.inr Γ Γ) x := by
  classical
  have hbasis : ∀ {Γa : Type} [AddCommMonoid Γa] (i : LaurentPolyIndex Γa degx),
      laurentPolyBasis Γa degx i =
        AddMonoidAlgebra.single i.1 (1 : ℂ) ⊗ₜ[ℂ]
          ((MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ) i.2.1 ⊗ₜ[ℂ]
            (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra
              i.2.2) := by
    intro Γa _ i
    change ((AddMonoidAlgebra.basis (ℤ × Γa) ℂ).tensorProduct
      ((MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra)) i = _
    rw [Module.Basis.tensorProduct_apply', Module.Basis.tensorProduct_apply',
      AddMonoidAlgebra.basis_apply]
  have hmapbasis : ∀ i, eulerPolyMapMonoid degx (AddMonoidHom.inr Γ Γ)
        (laurentPolyBasis Γ degx i) =
      laurentPolyBasis (Γ × Γ) degx ⟨(i.1.1, AddMonoidHom.inr Γ Γ i.1.2), i.2⟩ := by
    intro i
    rw [hbasis, hbasis]
    change Algebra.TensorProduct.map _ (AlgHom.id ℂ _) _ = _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl
  have hshiftbasis : ∀ i, eulerPolyShift degx (w.comp (AddMonoidHom.fst Γ Γ).toMultiplicative)
        (laurentPolyBasis (Γ × Γ) degx i) =
      laurentPolyBasis (Γ × Γ) degx i *
        laurentToEulerPoly (Γ × Γ) degx
          ((w.comp (AddMonoidHom.fst Γ Γ).toMultiplicative) (Multiplicative.ofAdd i.1.2)) := by
    intro i
    rw [hbasis i]
    have hlaur : laurentToEulerPoly (Γ × Γ) degx
          ((w.comp (AddMonoidHom.fst Γ Γ).toMultiplicative) (Multiplicative.ofAdd i.1.2)) =
        (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl ℤ (Γ × Γ))
            ((w.comp (AddMonoidHom.fst Γ Γ).toMultiplicative)
              (Multiplicative.ofAdd i.1.2))) ⊗ₜ[ℂ]
          (1 : BulkSuperPolynomialAlgebra ℂ degx) := rfl
    rw [hlaur]
    change Algebra.TensorProduct.map _ (AlgHom.id ℂ _) _ = _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AddMonoidAlgebra.lift_single]
    simp only [one_smul]
    have hmul : (AddMonoidAlgebra.single i.1 (1 : ℂ) ⊗ₜ[ℂ]
          ((MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ) i.2.1 ⊗ₜ[ℂ]
            (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra
              i.2.2)) *
        (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl ℤ (Γ × Γ))
            ((w.comp (AddMonoidHom.fst Γ Γ).toMultiplicative)
              (Multiplicative.ofAdd i.1.2)) ⊗ₜ[ℂ]
          (1 : BulkSuperPolynomialAlgebra ℂ degx)) =
      (AddMonoidAlgebra.single i.1 (1 : ℂ) *
        AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl ℤ (Γ × Γ))
          ((w.comp (AddMonoidHom.fst Γ Γ).toMultiplicative)
            (Multiplicative.ofAdd i.1.2))) ⊗ₜ[ℂ]
        ((MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ) i.2.1 ⊗ₜ[ℂ]
          (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra
            i.2.2) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    exact hmul.symm
  have hlin : ((eulerPolyShift degx (w.comp (AddMonoidHom.fst Γ Γ).toMultiplicative)).comp
        (eulerPolyMapMonoid degx (AddMonoidHom.inr Γ Γ))).toLinearMap =
      (eulerPolyMapMonoid degx (AddMonoidHom.inr Γ Γ)).toLinearMap := by
    apply (laurentPolyBasis Γ degx).ext
    intro i
    simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply]
    have hw1 : (w.comp (AddMonoidHom.fst Γ Γ).toMultiplicative)
        (Multiplicative.ofAdd (AddMonoidHom.inr Γ Γ i.1.2)) = 1 := by
      have e1 : (AddMonoidHom.fst Γ Γ).toMultiplicative
          (Multiplicative.ofAdd (AddMonoidHom.inr Γ Γ i.1.2)) =
          Multiplicative.ofAdd (0 : Γ) := rfl
      rw [MonoidHom.comp_apply, e1]
      exact map_one w
    have hidx : (⟨(i.1.1, AddMonoidHom.inr Γ Γ i.1.2), i.2⟩ :
        LaurentPolyIndex (Γ × Γ) degx).1.2 = AddMonoidHom.inr Γ Γ i.1.2 := rfl
    rw [hmapbasis i, hshiftbasis, hidx, hw1, map_one, mul_one]
  exact LinearMap.congr_fun hlin x

/-- The first-component stage Euler shift fixes the image of the second-component stage
Novikov map. -/
theorem eulerStageShift_fst_eulerStageMapMonoid_inr [LinearOrder J]
    (ω : Γ → ℝ) (w : Multiplicative Γ →* LaurentPolynomial ℂ)
    (hf : ∀ d, ω d ≤ (fun p : Γ × Γ => ω p.1 + ω p.2) (AddMonoidHom.inr Γ Γ d)) (n : ℕ)
    (y : EulerStage ω degx pos n) :
    eulerStageShift (fun p : Γ × Γ => ω p.1 + ω p.2) degx pos
        (w.comp (AddMonoidHom.fst Γ Γ).toMultiplicative) n
        (eulerStageMapMonoid degx pos ω _ (AddMonoidHom.inr Γ Γ) hf n y) =
      eulerStageMapMonoid degx pos ω _ (AddMonoidHom.inr Γ Γ) hf n y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := novikovFiltration ω degx pos n) y
  rw [eulerStageMapMonoid_mk, eulerStageShift_mk,
    eulerPolyShift_fst_eulerPolyMapMonoid_inr degx w x]

/-- The first-component loop Euler shift fixes the image of the second-component loop
Novikov map. -/
theorem eulerLoopShift_fst_eulerLoopMapMonoid_inr [LinearOrder J]
    (ω : Γ → ℝ) {H : Type} [AddCommGroup H] [Module ℂ H]
    (w : Multiplicative Γ →* LaurentPolynomial ℂ)
    (hf : ∀ d, ω d ≤ (fun p : Γ × Γ => ω p.1 + ω p.2) (AddMonoidHom.inr Γ Γ d)) (n : ℕ)
    (x : EulerLoopStage ω degx pos H n) :
    eulerLoopShift (fun p : Γ × Γ => ω p.1 + ω p.2) degx pos H
        (w.comp (AddMonoidHom.fst Γ Γ).toMultiplicative) n
        (eulerLoopMapMonoid degx pos ω _ H (AddMonoidHom.inr Γ Γ) hf n x) =
      eulerLoopMapMonoid degx pos ω _ H (AddMonoidHom.inr Γ Γ) hf n x := by
  induction x using TensorProduct.inductionOn with
  | tmul s h =>
      rw [eulerLoopMapMonoid_tmul, eulerLoopShift_tmul]
      congr 1
      ext c
      simp only [HahnSeries.map_coeff]
      exact eulerStageShift_fst_eulerStageMapMonoid_inr degx pos ω w hf n _
  | add x y hx hy => simp only [map_add, hx, hy]


end HodgeAtoms.QRR
