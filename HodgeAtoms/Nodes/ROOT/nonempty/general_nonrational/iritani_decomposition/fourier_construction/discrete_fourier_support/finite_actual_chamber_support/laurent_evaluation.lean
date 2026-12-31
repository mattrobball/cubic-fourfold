module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Defs.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
public import HodgeAtoms.Nodes.def.iritani.fixed_divisor_borel_laurent_evaluation.api
public import HodgeAtoms.Nodes.def.iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
public import HodgeAtoms.Nodes.def.iritani.master_normal_chern_factors_public.localizedZ.api
public import HodgeAtoms.Nodes.def.iritani.fixed_divisor_borel_laurent_evaluation.injective
public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api

public noncomputable section

open CategoryTheory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

/-- A Laurent polynomial is the finite sum of monomials `C a * T k` over its support. -/
theorem laurent_eq_sum_C_mul_T (R : Type*) [Semiring R]
    (q : LaurentPolynomial R) :
    q = ∑ k ∈ q.coeff.support, LaurentPolynomial.C (q.coeff k) * LaurentPolynomial.T k := by
  have h := (AddMonoidAlgebra.sum_coeff_single q).symm
  rw [Finsupp.sum, Finset.sum_congr rfl (g := fun k => LaurentPolynomial.C (q.coeff k) *
    LaurentPolynomial.T k) ?_] at h
  · exact h
  · intro k _
    exact (LaurentPolynomial.single_eq_C_mul_T (q.coeff k) k)

variable (F : Type) [TopologicalSpace F]

/-- The `z`-unit in the localized ring through `HomogeneousParameterLocalization`. -/
noncomputable def zHomogUnit :
    (HomogeneousParameterLocalization ℂ)ˣ :=
  (IsLocalization.map_units (S := HomogeneousParameterLocalization ℂ)
    (⟨MvPolynomial.X false, Submonoid.subset_closure
      ⟨MvPolynomial.X_ne_zero false, 1, MvPolynomial.isHomogeneous_X ℂ false⟩⟩ :
      Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})).unit

theorem zHomogUnit_val :
    (zHomogUnit : HomogeneousParameterLocalization ℂ) =
      algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
        (MvPolynomial.X false) := IsUnit.unit_spec _

/-- On a trivial `ℂˣ`-space the evaluation of the loop monomial `T k` is the `k`-th power of
the `z`-unit. -/
theorem fixedDivisorBorelLaurentEvaluation_T :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ k : ℤ, fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T k) =
      algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
        ((zHomogUnit ^ k : (HomogeneousParameterLocalization ℂ)ˣ) :
          HomogeneousParameterLocalization ℂ) := by
  intro k
  exact (fixedDivisorBorelLaurentEvaluation_spec F).2.1 k

/-- Evaluating a Laurent polynomial along the fixed-divisor embedding gives the weighted
`z`-expansion in the localized Borel loop ring. -/
theorem fixedDivisorBorelLaurentEvaluation_eq_sum
    (q : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    fixedDivisorBorelLaurentEvaluation F q =
      ∑ k ∈ q.coeff.support, embedOrdinaryToLocalized F (q.coeff k) *
        algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
          ((zHomogUnit ^ k : (HomogeneousParameterLocalization ℂ)ˣ) :
            HomogeneousParameterLocalization ℂ) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  have hq : q = ∑ k ∈ q.coeff.support, LaurentPolynomial.C (q.coeff k) *
      LaurentPolynomial.T k := laurent_eq_sum_C_mul_T _ q
  conv_lhs => rw [hq]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_mul, (fixedDivisorBorelLaurentEvaluation_spec F).1]
  exact congrArg (embedOrdinaryToLocalized F (q.coeff k) * ·)
    ((fixedDivisorBorelLaurentEvaluation_spec F).2.1 k)

/-- The embedding of ordinary cohomology into the localized Borel loop ring of a trivial
`ℂˣ`-space is injective. -/
theorem embedOrdinaryToLocalized_injective :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    Function.Injective (embedOrdinaryToLocalized F) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro a b hab
  have hinj : Function.Injective (trivialActionLocalizedHom F (fun _ _ => rfl)) :=
    (trivialActionLocalizedHom_bijective F (fun _ _ => rfl)).1
  have hE : (trivialActionLocalizedHom F (fun _ _ => rfl)) (1 ⊗ₜ[ℂ] a) =
      (trivialActionLocalizedHom F (fun _ _ => rfl)) (1 ⊗ₜ[ℂ] b) := by
    have h1 : (trivialActionLocalizedHom F (fun _ _ => rfl)) (1 ⊗ₜ[ℂ] a) =
        embedOrdinaryToLocalized F a := by
      rw [embedOrdinaryToLocalized_spec.1 F a]
    have h2 : (trivialActionLocalizedHom F (fun _ _ => rfl)) (1 ⊗ₜ[ℂ] b) =
        embedOrdinaryToLocalized F b := by
      rw [embedOrdinaryToLocalized_spec.1 F b]
    rw [h1, h2, hab]
  have h3 := hinj hE
  have halg : Function.Injective (algebraMap ℂ (HomogeneousParameterLocalization ℂ)) := by
    have hD : Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} ≤
        nonZeroDivisors (MvPolynomial Bool ℂ) :=
      Submonoid.closure_le.mpr fun s hs => mem_nonZeroDivisors_of_ne_zero hs.1
    have hinjMv : Function.Injective
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)) :=
      IsLocalization.injective (HomogeneousParameterLocalization ℂ) hD
    have hinjC : Function.Injective (algebraMap ℂ (MvPolynomial Bool ℂ)) := by
      rw [MvPolynomial.algebraMap_eq]
      exact MvPolynomial.C_injective Bool ℂ
    intro x y hxy
    rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial Bool ℂ)
      (HomogeneousParameterLocalization ℂ)] at hxy
    exact hinjC (hinjMv hxy)
  exact (Algebra.TensorProduct.includeRight_injective
    (R := ℂ) (A := HomogeneousParameterLocalization ℂ)
    (B := OrdinaryCohomologyRing F ℂ) halg) h3

end HodgeAtoms
