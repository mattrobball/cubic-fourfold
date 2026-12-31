module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_completion_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_agrees
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_substitution_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_substitution_derivations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_coefficient_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_change_props
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_fixed


public section

open CategoryTheory HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

local notation "Pos" => {n : ℕ // 0 < n}
local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIdx[" d "]" => (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]

/-- An invertible degree-preserving linear substitution of finitely many bulk variables in
an actual Laurent presentation with positive curve weight acts by a bicontinuous algebra
automorphism. Both directions preserve grading, parity and the filtration topology.
The forward map preserves scalar coefficient limits, zero restriction and coefficient
vanishing at each curve class, and intertwines the bulk, curve and Euler operators. -/
theorem exists_bulkLinear_automorphism
    {C : Type} [AddCommMonoid C] {d : Pos → ℕ} {L : ℕ}
    (j : Fin (L + 1) → Pos) (hj : Function.Injective j)
    (M N : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (degC : C →+ ℤ) (wt : C →+ ℝ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    {A : AlgCat.{0} ℂ} (hA : A = degreewiseBulkCoordinateCompletion data.quotData)
    {τ : TopologicalSpace A} {z a : A} {Q : C → A} {b : Pos → A}
    (hc : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b)
    (ops : @LaurentConeBulkOperators A _ _ τ C _ d z a Q b)
    (hwt : ∀ q : C, q ≠ 0 → 0 < wt q)
    (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A)
    (F : ℕ → Ideal A)
    (hs : letI : CommRing laur.1 := laur.2.1
          letI : Algebra ℂ laur.1 := laur.2.2.1
          IsActualConeBulkStructure data (eqToIso hA).toAlgEquiv grading 𝒜 F)
    (hM : ∀ β α, M β α ≠ 0 → d (j β) = d (j α))
    (hN : ∀ β α, N β α ≠ 0 → d (j β) = d (j α))
    (hMN : M * N = 1) (hNM : N * M = 1) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let e := (eqToIso hA).toAlgEquiv
    ∃ θ : A ≃ₐ[ℂ] A,
      @Continuous _ _ τ τ θ ∧ @Continuous _ _ τ τ θ.symm ∧
      IsBulkFreeSubstitution ops θ.toAlgHom (bulkLinearSubstitution b j M) ∧
      IsBulkFreeSubstitution ops θ.symm.toAlgHom (bulkLinearSubstitution b j N) ∧
      ((∀ w p x, x ∈ grading (w, p) → θ x ∈ grading (w, p)) ∧
       (∀ p x, x ∈ 𝒜 p → θ x ∈ 𝒜 p) ∧
       ∀ n, ∃ m, ∀ x ∈ F m, θ x ∈ F n) ∧
      ((∀ w p x, x ∈ grading (w, p) → θ.symm x ∈ grading (w, p)) ∧
       (∀ p x, x ∈ 𝒜 p → θ.symm x ∈ 𝒜 p) ∧
       ∀ n, ∃ m, ∀ x ∈ F m, θ.symm x ∈ F n) ∧
      (∀ (S₀ : Submodule ℂ laur.1) x, IsConeBulkCoefficientLimit data e S₀ x →
        IsConeBulkCoefficientLimit data e S₀ (θ x)) ∧
      (∀ x, coneBulkZeroRestriction data (e (θ x)) = coneBulkZeroRestriction data (e x)) ∧
      (∀ α x, ops.bulkDerivative (j α) (θ x) =
        θ (∑ β, M β α • ops.bulkDerivative (j β) x)) ∧
      (∀ χ w x, ops.curveDerivation χ w (θ x) = θ (ops.curveDerivation χ w x)) ∧
      (∀ x, ops.zEuler (θ x) = θ (ops.zEuler x)) ∧
      (∀ x, (∀ c mb, mb ≠ (0, ∅) → coneBulkCoefficient data c mb (e x) = 0) →
        θ x = x) ∧
      (∀ (f : laur.1 →ₗ[ℂ] ℂ) (c : C) (mb : BulkIdx[d]) x,
        (∀ mb', f (coneBulkCoefficient data c mb' (e x)) = 0) →
        f (coneBulkCoefficient data c mb (e (θ x))) = 0) := by
  letI : TopologicalSpace A := τ
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  let e := (eqToIso hA).toAlgEquiv
  obtain ⟨θ, hθ, hi, hsub, hinv⟩ :=
    exists_bulkLinearSubstitution_algEquiv ops j hj M N hM hN hMN hNM
  obtain ⟨φ, T, ht, hφ, hcT, hctrl, -⟩ :=
    exists_bulkLinearCompletionAlgHom data (hj := hj) hM
  obtain ⟨ψ, U, hu, hψ, hcU, hctrl', -⟩ :=
    exists_bulkLinearCompletionAlgHom data (hj := hj) hN
  have htθ : ∀ x, e (θ x) = T (e x) :=
    bulkLinearLift_agrees j hj M degA hdegA laur degC wt data hA hc hsub hφ ht hcT
  have huθ : ∀ x, e (θ.symm x) = U (e x) :=
    bulkLinearLift_agrees j hj N degA hdegA laur degC wt data hA hc hinv hψ hu hcU
  refine ⟨θ, hθ, hi, hsub, hinv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bulkLinearLift_preserves_structure j hj M hM data hφ hcT hctrl
      e grading 𝒜 F hs θ htθ
  · exact bulkLinearLift_preserves_structure j hj N hN data hψ hcU hctrl'
      e grading 𝒜 F hs θ.symm huθ
  · intro S₀ x hx
    exact bulkLinearLift_coefficientLimit j hj M hM data hφ hcT hctrl e S₀ (htθ x) hx
  · intro x
    rw [htθ]
    exact bulkLinearLift_zeroRestriction j hj M hwt data hφ hcT ht (e x)
  · exact bulkDerivative_bulkLinearSubstitution_algEquiv ops j hj M hM θ hsub
  · exact curveDerivation_bulkLinearSubstitution_algEquiv ops j hj M θ hsub
  · exact zEuler_bulkLinearSubstitution_algEquiv ops j hj M θ hsub
  · intro x hx
    apply e.injective
    rw [htθ]
    exact bulkLinearLift_fixed_of_bulk_support j hj M hM data hφ hcT hctrl (e x) hx
  · intro f c mb x hx
    rw [htθ]
    exact coneBulkCoefficient_map_vanish j hj M hM data hφ hcT hctrl f c mb (e x) hx

end HodgeAtoms
