module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.is_unit_localized_lambda
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.Polynomial.Laurent.Basic

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Two `ℂ`-algebra homomorphisms from `ℂ[λ, λ⁻¹] ⊗ H^*(F; ℂ)` to the localized Borel loop
cohomology of a trivial `ℂˣ`-space `F` that agree on `λ` and on `H^*(F; ℂ)` are equal. This does
not assume that the target ring is commutative. -/
theorem laurentTensor_algHom_ext (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (h₁ h₂ : (LaurentPolynomial ℂ ⊗[ℂ] OrdinaryCohomologyRing F ℂ) →ₐ[ℂ]
        LocalizedBorelLoopCohomology F ℂ),
      h₁ (LaurentPolynomial.T 1 ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) =
        localizedLambda F →
      h₂ (LaurentPolynomial.T 1 ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) =
        localizedLambda F →
      (∀ b, h₁ ((1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ] b) = embedOrdinaryToLocalized F b) →
      (∀ b, h₂ ((1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ] b) = embedOrdinaryToLocalized F b) →
      h₁ = h₂ := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro h₁ h₂ h₁lam h₂lam h₁ord h₂ord
  have hφ : h₁.comp (Algebra.TensorProduct.includeLeft (R := ℂ)
        (A := LaurentPolynomial ℂ) (B := OrdinaryCohomologyRing F ℂ)) =
      h₂.comp (Algebra.TensorProduct.includeLeft (R := ℂ)
        (A := LaurentPolynomial ℂ) (B := OrdinaryCohomologyRing F ℂ)) := by
    apply LaurentPolynomial.algHom_ext
    simp [Algebra.TensorProduct.includeLeft_apply, h₁lam, h₂lam]
  have hp : ∀ p : LaurentPolynomial ℂ,
      h₁ (p ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) =
        h₂ (p ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) := by
    intro p
    have h := DFunLike.congr_fun hφ p
    simpa [Algebra.TensorProduct.includeLeft_apply] using h
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p b =>
      have hfactor : (p ⊗ₜ[ℂ] b) =
          (p ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) *
            ((1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ] b) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        simp
      rw [hfactor, map_mul, map_mul, hp p, h₁ord b, h₂ord b]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- A product of two localized Laurent classes is a localized Laurent class, with the product of
the images. -/
theorem isLocalizedLaurentClass_mul (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ {x y : LaurentPolynomial ℂ ⊗[ℂ] OrdinaryCohomologyRing F ℂ}
      {a b : LocalizedBorelLoopCohomology F ℂ},
      IsLocalizedLaurentClass F x a → IsLocalizedLaurentClass F y b →
      IsLocalizedLaurentClass F (x * y) (a * b) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro x y a b hx hy
  rw [isLocalizedLaurentClass_def] at hx hy ⊢
  obtain ⟨hxhom, hxlam, hxord, hxval⟩ := hx
  obtain ⟨hyhom, hylam, hyord, hyval⟩ := hy
  have hhom : hxhom = hyhom :=
    laurentTensor_algHom_ext F hxhom hyhom hxlam hylam hxord hyord
  refine ⟨hxhom, hxlam, hxord, ?_⟩
  rw [map_mul, hxval, hhom, hyval]

end HodgeAtoms
