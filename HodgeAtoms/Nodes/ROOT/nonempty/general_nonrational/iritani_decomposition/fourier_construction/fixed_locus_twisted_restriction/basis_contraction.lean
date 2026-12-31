module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.three_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.laurent_adjoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pair_restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cohomology_parity

public section
open AlgebraicGeometry CategoryTheory
open scoped MonObj
namespace HodgeAtoms
open QRR

theorem bigJFixed_form_ext {F : SmoothProjectiveComplexVariety}
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (a b : CohomologyRing F)
    (h : ∀ y, cohomologyForm F (a*y) = cohomologyForm F (b*y)) : a = b := by
  have hc (z : CohomologyRing F) (i : I) :
      cohomologyForm F (z * dualVectors F φ i) = φ.repr z i := by
    conv_lhs => rw [← φ.sum_repr z]
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, cohomologyForm_dual,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply φ.repr.injective
  ext i
  rw [← hc, ← hc, h]

variable (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

local notation "M" => BorelCohomologyRing (ComplexPoint Y.over) ℂ
local notation "Λ" => Polynomial ℂ

/-- Contract the two three-point tables against the dual basis. Only their
values on pairs with a supported second insertion enter the restriction. -/
theorem bigJFixed_basis_contraction (F : SmoothProjectiveComplexVariety)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    {N : ℕ} :
    letI : Module Λ M := Module.compHom M
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) Λ M) (bd : Fin N → M)
      (_hbd : ∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
        (if i = j then 1 else 0))
      (P : M ≃ₗ[Λ] Module.Dual Λ M)
      (_hP : ∀ x y : M, IsGeometricBorelDescendantValue Y 3 0 ![x, y, 1] (fun _ => 0) (P x y))
      (C : Bool → (Fin 3 → Fin N) → LaurentPolynomial ℂ)
      (_hC : ∀ idx : Fin 3 → Fin N, ∃ p : Λ,
        IsGeometricBorelDescendantValue Y 3 0 (fun l => b (idx l)) (fun _ => 0) p ∧
        Polynomial.toLaurent p = C false idx + C true idx)
      (res : M →+ Polynomial (CohomologyRing F))
      (_hr : ∀ (p : Λ) (x : M), res (p • x) = p.map (algebraMap ℂ _) * res x)
      (supported : M → Prop)
      (_lift : ∀ y : CohomologyRing F, ∃ (u : M) (n : ℕ), supported u ∧
        (res u).toLaurent = LaurentPolynomial.C y * LaurentPolynomial.T n)
      (e inv : LaurentPolynomial (CohomologyRing F)) (_hi : inv * e = 1)
      (_hloc : ∀ a u, supported u → ∀ l : ℤ,
        (∑ i, ∑ j, ∑ k, Polynomial.toLaurent (b.repr a i * b.repr u j * b.repr 1 k) *
          (C false ![i,j,k] + C true ![i,j,k])).coeff l =
        cohomologyForm F (((res a).toLaurent * inv * (res u).toLaurent).coeff l))
      (v : CohomologyRing F),
      ∃ L : Module.Dual Λ M,
        (∀ x n, (L x).coeff n = cohomologyForm F (v * (res x).coeff n)) ∧
        P (∑ j, L (bd j) • b j) = L ∧
        (res (∑ j, L (bd j) • b j)).toLaurent = LaurentPolynomial.C v * e := by
  let : Module Λ M := Module.compHom M
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro b bd hbd P hP C hC res hr supported lift e inv hi hloc v
  obtain ⟨L,hL⟩ := bigJFixed_pair_restrict res hr
    ((cohomologyForm F).comp (LinearMap.mulLeft ℂ v))
  have h := bigJFixed_basis_adjoint Y b bd hbd P hP L
  refine ⟨L, hL, h, bigJFixed_laurent_adjoint (fun a u => P a u) res supported
    (cohomologyForm F) (bigJFixed_form_ext φ) e inv hi v _ ?_ lift ?_⟩
  · intro u n
    rw [h]
    exact hL u n
  · intro a u hu l
    rw [bigJFixed_three_point Y b P hP C hC]
    exact hloc a u hu l

end HodgeAtoms
