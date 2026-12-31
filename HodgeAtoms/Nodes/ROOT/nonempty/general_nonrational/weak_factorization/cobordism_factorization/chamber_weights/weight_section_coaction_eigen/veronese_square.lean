module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_monomial_span
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear

public section

open scoped TensorProduct

namespace HodgeAtoms

variable {R B C H : Type} [CommRing R] [CommRing B] [CommRing C] [CommRing H]
  [Algebra R B] [Algebra R C] [Algebra R H]
  {M : Type} [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M]
  {MC : Type} [AddCommGroup MC] [Module C MC] [Module R MC] [IsScalarTower R C MC]
  {N : Type} [AddCommGroup N] [Module B N] [Module R N] [IsScalarTower R B N]
  {NC : Type} [AddCommGroup NC] [Module C NC] [Module R NC] [IsScalarTower R C NC]

omit [Algebra R C] [Module R MC] [IsScalarTower R C MC] [Module R N] [IsScalarTower R B N]
  [Module R NC] [IsScalarTower R C NC] in
/-- The retraction composed with the quadratic Veronese and the semilinear pullback of
sections sends a symmetric-algebra element to its Veronese image tensored with `1`,
provided this holds on algebra scalars and on generators. -/
theorem retraction_veronese_psi
    {σ : B →+* C} (ψN : N →ₛₗ[σ] NC)
    (V : SymmetricAlgebra B N →ₐ[B] SymmetricAlgebra B M)
    (VC : SymmetricAlgebra C NC →ₐ[C] SymmetricAlgebra C MC)
    (J : SymmetricAlgebra C MC →+* (SymmetricAlgebra B M ⊗[R] H))
    (hAlg : ∀ b : B, J (algebraMap C (SymmetricAlgebra C MC) (σ b)) =
      (algebraMap B (SymmetricAlgebra B M) b) ⊗ₜ[R] 1)
    (hι : ∀ n : N, J (VC (SymmetricAlgebra.ι C NC (ψN n))) =
      (V (SymmetricAlgebra.ι B N n)) ⊗ₜ[R] 1)
    (x : SymmetricAlgebra B N) :
    J (VC (SymmetricAlgebra.mapₛₗ ψN x)) = (V x) ⊗ₜ[R] 1 := by
  induction x using SymmetricAlgebra.induction with
  | algebraMap b =>
    calc J (VC (SymmetricAlgebra.mapₛₗ ψN (algebraMap B (SymmetricAlgebra B N) b)))
        = J (algebraMap C (SymmetricAlgebra C MC) (σ b)) :=
          (congrArg (fun z => J (VC z)) (SymmetricAlgebra.mapₛₗ_algebraMap ψN b)).trans
            (congrArg J (AlgHom.commutes VC (σ b)))
      _ = (algebraMap B (SymmetricAlgebra B M) b) ⊗ₜ[R] 1 := hAlg b
      _ = (V (algebraMap B (SymmetricAlgebra B N) b)) ⊗ₜ[R] 1 :=
          congrArg (· ⊗ₜ[R] 1) (AlgHom.commutes V b).symm
  | «ι» n =>
    rw [SymmetricAlgebra.mapₛₗ_ι]
    exact hι n
  | mul u v ihu ihv =>
    calc J (VC (SymmetricAlgebra.mapₛₗ ψN (u * v)))
        = J (VC (SymmetricAlgebra.mapₛₗ ψN u)) * J (VC (SymmetricAlgebra.mapₛₗ ψN v)) :=
          (congrArg (fun z => J (VC z)) (map_mul _ _ _)).trans
            ((congrArg J (map_mul VC _ _)).trans (map_mul J _ _))
      _ = (V u) ⊗ₜ[R] 1 * ((V v) ⊗ₜ[R] 1) := congrArg₂ (· * ·) ihu ihv
      _ = (V (u * v)) ⊗ₜ[R] 1 := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_mul]
  | add u v ihu ihv =>
    calc J (VC (SymmetricAlgebra.mapₛₗ ψN (u + v)))
        = J (VC (SymmetricAlgebra.mapₛₗ ψN u)) + J (VC (SymmetricAlgebra.mapₛₗ ψN v)) :=
          (congrArg (fun z => J (VC z)) (map_add _ _ _)).trans
            ((congrArg J (map_add VC _ _)).trans (map_add J _ _))
      _ = (V u) ⊗ₜ[R] 1 + ((V v) ⊗ₜ[R] 1) := congrArg₂ (· + ·) ihu ihv
      _ = (V (u + v)) ⊗ₜ[R] 1 := by
          rw [← TensorProduct.add_tmul, map_add]

omit [Algebra R C] [Module R MC] [IsScalarTower R C MC] [Module R N] [IsScalarTower R B N]
  [Module R NC] [IsScalarTower R C NC] in
/-- The retraction composed with the quadratic Veronese and the linearized pullback of
sections sends a symmetric-algebra element to the symmetric weight coaction of its
Veronese image, provided this holds on algebra scalars and on generators. -/
theorem retraction_veronese_lam
    {σ : B →+* C} (lamN : N →ₛₗ[σ] NC)
    {ρ : M →ₗ[R] M ⊗[R] H} (hρB : ∀ (b : B) (m : M), ρ (b • m) = b • ρ m)
    (V : SymmetricAlgebra B N →ₐ[B] SymmetricAlgebra B M)
    (VC : SymmetricAlgebra C NC →ₐ[C] SymmetricAlgebra C MC)
    (J : SymmetricAlgebra C MC →+* (SymmetricAlgebra B M ⊗[R] H))
    (hAlg : ∀ b : B, J (algebraMap C (SymmetricAlgebra C MC) (σ b)) =
      symmetricWeightCoaction ρ hρB (algebraMap B (SymmetricAlgebra B M) b))
    (hι : ∀ n : N, J (VC (SymmetricAlgebra.ι C NC (lamN n))) =
      symmetricWeightCoaction ρ hρB (V (SymmetricAlgebra.ι B N n)))
    (x : SymmetricAlgebra B N) :
    J (VC (SymmetricAlgebra.mapₛₗ lamN x)) =
      symmetricWeightCoaction ρ hρB (V x) := by
  induction x using SymmetricAlgebra.induction with
  | algebraMap b =>
    calc J (VC (SymmetricAlgebra.mapₛₗ lamN (algebraMap B (SymmetricAlgebra B N) b)))
        = J (algebraMap C (SymmetricAlgebra C MC) (σ b)) :=
          (congrArg (fun z => J (VC z)) (SymmetricAlgebra.mapₛₗ_algebraMap lamN b)).trans
            (congrArg J (AlgHom.commutes VC (σ b)))
      _ = symmetricWeightCoaction ρ hρB (algebraMap B (SymmetricAlgebra B M) b) := hAlg b
      _ = symmetricWeightCoaction ρ hρB (V (algebraMap B (SymmetricAlgebra B N) b)) :=
          congrArg _ (AlgHom.commutes V b).symm
  | «ι» n =>
    rw [SymmetricAlgebra.mapₛₗ_ι]
    exact hι n
  | mul u v ihu ihv =>
    calc J (VC (SymmetricAlgebra.mapₛₗ lamN (u * v)))
        = J (VC (SymmetricAlgebra.mapₛₗ lamN u)) * J (VC (SymmetricAlgebra.mapₛₗ lamN v)) :=
          (congrArg (fun z => J (VC z)) (map_mul _ _ _)).trans
            ((congrArg J (map_mul VC _ _)).trans (map_mul J _ _))
      _ = symmetricWeightCoaction ρ hρB (V u) * symmetricWeightCoaction ρ hρB (V v) :=
          congrArg₂ (· * ·) ihu ihv
      _ = symmetricWeightCoaction ρ hρB (V (u * v)) :=
          (map_mul _ _ _).symm.trans (congrArg _ (map_mul V u v)).symm
  | add u v ihu ihv =>
    calc J (VC (SymmetricAlgebra.mapₛₗ lamN (u + v)))
        = J (VC (SymmetricAlgebra.mapₛₗ lamN u)) + J (VC (SymmetricAlgebra.mapₛₗ lamN v)) :=
          (congrArg (fun z => J (VC z)) (map_add _ _ _)).trans
            ((congrArg J (map_add VC _ _)).trans (map_add J _ _))
      _ = symmetricWeightCoaction ρ hρB (V u) + symmetricWeightCoaction ρ hρB (V v) :=
          congrArg₂ (· + ·) ihu ihv
      _ = symmetricWeightCoaction ρ hρB (V (u + v)) :=
          (map_add _ _ _).symm.trans (congrArg _ (map_add V u v)).symm


end HodgeAtoms
