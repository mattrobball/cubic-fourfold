module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.«def».iritani.z_poincare_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Antidiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.pairing_transfer
import HodgeAtoms.Nodes.«def».iritani.z_poincare_pairing.coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.homogeneous_sums

/-!
The coefficients of the graded pairing of two sections over the cone-bulk completion are the
coefficients of the pairing of the associated families of polynomials in `z`.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})

open scoped Classical in
/-- Let `f` and `g` be two finite families of elements of the cone-bulk completion, giving two
sections with cohomology coefficients in homogeneous classes `b i`, and let `F` and `G` be their
families of polynomials in `z`. Then the coefficient of the graded pairing of the two sections is,
up to the sign of the bulk monomial, the coefficient of the finsum of the pairings of the values
of `F` and `G` over all decompositions of the exponents. -/
theorem sectionPairing_coefficient
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (coeffS : ℕ → ℤ → S →ₗ[ℂ] ℂ)
    (hS : ∀ (x y : S) (z : ℕ) (k : ℤ),
      (Function.support fun a : ℤ => ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y).Finite ∧
      coeffS z k (x * y) = ∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y)
    (Y : SmoothProjectiveComplexVariety)
    {K L N : Type} [Fintype K] [Add L] [Add N]
    (b : K → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (deg : K → ℕ)
    (hb : ∀ i, ∃ α, b i = DirectSum.of _ (deg i) α)
    (val : M → L) (hval : Function.Injective val)
    (hvadd : ∀ x y : M, val (x + y) = val x + val y)
    (exp : Idx[d] → N) (hexp : Function.Injective exp)
    (hsplit : ∀ ν ν₁ ν₂ : Idx[d], exp ν₁ + exp ν₂ = exp ν ↔
      ν₁.1 + ν₂.1 = ν.1 ∧ ν₁.2 ⊆ ν.2 ∧ ν₂.2 = ν.2 \ ν₁.2)
    (sgn : Idx[d] → ℤ) (ks : L × ℤ → N → N → ℂ)
    (f g : K → coneBulkCompletedAlgebra data)
    (zNeg parity : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data)
    (hz : ∀ β ν z k x, coeffS z k (coneBulkCoefficient data β ν (zNeg x)) =
      (-1 : ℂ) ^ z * coeffS z k (coneBulkCoefficient data β ν x))
    (hp : ∀ (β : M) (ν : Idx[d]) z k x, coeffS z k (coneBulkCoefficient data β ν (parity x)) =
      (-1 : ℂ) ^ ν.2.card * coeffS z k (coneBulkCoefficient data β ν x))
    (F G : L × ℤ → N → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hF : ∀ β ν z k, (F (val β, k) (exp ν)).coeff z =
      sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (f i)) • b i)
    (hG : ∀ β ν z k, (G (val β, k) (exp ν)).coeff z =
      sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (g i)) • b i)
    (hF0 : ∀ l m, F l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range exp)
    (hG0 : ∀ l m, G l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range exp)
    (hks : ∀ i β (ν ν₁ ν₂ : Idx[d]) a z, exp ν₁ + exp ν₂ = exp ν →
      coeffS z a (coneBulkCoefficient data β ν₁ (f i)) ≠ 0 →
      ks (val β, a) (exp ν₁) (exp ν₂) * ((sgn ν₁ : ℂ) * (sgn ν₂ : ℂ)) =
        (sgn ν : ℂ) * (oddMonomialSign d ν₁.2 ν₂.2 : ℂ) * (-1 : ℂ) ^ (deg i * ν₂.2.card))
    (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ) (T : (L × ℤ) × (L × ℤ) × N × N → Polynomial ℂ)
    (hT : ∀ x, x.1.1 + x.2.1.1 = val β → x.1.2 + x.2.1.2 = k → x.2.2.1 + x.2.2.2 = exp ν →
      T x = ks x.1 x.2.2.1 x.2.2.2 • zPoincarePairing Y (F x.1 x.2.2.1) (G x.2.1 x.2.2.2))
    (hT0 : ∀ x, ¬ (x.1.1 + x.2.1.1 = val β ∧ x.1.2 + x.2.1.2 = k ∧ x.2.2.1 + x.2.2.2 = exp ν) →
      T x = 0)
    (hfin : (Function.support T).Finite) :
    (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν
        (gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing Y)
          zNeg parity (∑ i, b i ⊗ₜ[ℂ] f i) (∑ j, b j ⊗ₜ[ℂ] g j))) =
      (∑ᶠ x, T x).coeff z := by
  have hzero : ∀ (F : L × ℤ → N → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
      (∀ l m, F l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range exp) →
      ∀ (z : ℕ) l m, (F l m).coeff z ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range exp :=
    fun F h z l m hne => h l m fun h0 => hne (by rw [h0, Polynomial.coeff_zero])
  rw [gradedPairingExtension_sum (ordinaryPoincarePairing Y) zNeg parity b deg hb f g]
  refine (coneBulk_pairing_coefficient data coeffS hS (ordinaryPoincarePairing Y) b deg val hval
    hvadd exp hexp hsplit sgn ks f g zNeg parity hz hp (fun z l m => (F l m).coeff z)
    (fun z l m => (G l m).coeff z) (fun z β k ν => hF β ν z k) (fun z β k ν => hG β ν z k)
    (hzero F hF0) (hzero G hG0) hks β ν z k).trans ?_
  refine Eq.trans ?_ ((Polynomial.lcoeff ℂ z).toAddMonoidHom.map_finsum hfin).symm
  refine finsum_congr fun x => ?_
  by_cases h : x.1.1 + x.2.1.1 = val β ∧ x.1.2 + x.2.1.2 = k ∧ x.2.2.1 + x.2.2.2 = exp ν
  · rw [ite_eq_left h, hT x h.1 h.2.1 h.2.2]
    simp only [LinearMap.toAddMonoidHom_coe, map_smul, Polynomial.lcoeff_apply,
      zPoincarePairing_coeff, smul_eq_mul]
  · rw [ite_eq_right h, hT0 x h]
    exact (map_zero _).symm

end HodgeAtoms.BlowupCoefficientRings
