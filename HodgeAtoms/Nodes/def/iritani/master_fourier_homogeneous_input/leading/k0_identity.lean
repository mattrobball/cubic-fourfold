module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

variable (Y : SmoothProjectiveComplexVariety)
  [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
  (action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : (ComplexPoint Y.over)),
      (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)

variable {J : Type} [LinearOrder J] (degree : J → ℕ)
  (bulk : J → (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

include action hbulk in
/-- The coefficient of the equivariant fundamental solution at curve class `0`
and empty bulk monomial is the identity. On a homogeneous constant loop its
expansion at infinity is the delta at `0` (the genus-zero fundamental solution
at `(0, 0)` vanishes in positive loop powers and is the identity in power `0`),
so the denominator presentation collapses to the loop itself; the result
extends by localization-linearity over all polynomial loops and then over all
pure tensors. -/
theorem equivariantFundamentalSolutionCoefficient_zero_apply
    (v : LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ) :
    equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk 0 0 v = v := by
  classical
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  let K := equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk 0 0
  have hspec := equivariantFundamentalSolutionCoefficient_atInfinity
    Y action degree bulk hbulk (0 : effectiveNumericalCurveClasses Y.structureMap)
    (0 : J →₀ ℕ)
  obtain ⟨⟨B, cor, hBC⟩, hK⟩ :=
    (equivariantFundamentalSolutionCoefficientSpec_def Y degree bulk
      (0 : effectiveNumericalCurveClasses Y.structureMap) (0 : J →₀ ℕ) K).mp hspec
  -- Step 1: identity on homogeneous constant loops.
  have hgen : ∀ (a : BorelCohomologyRing (ComplexPoint Y.over) ℂ) (n : ℕ),
      (∀ q ≠ n, a q = 0) →
      K ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a) =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a := by
    intro a n ha
    have hexp := hK B cor hBC a n ha
    have hfun : (fun i : ℤ => if i ≤ 0 then
          genusZeroFundamentalSolution B bulk (fun j => decide (degree j % 2 = 1)) cor
            a (decide (n % 2 = 1)) 0 0 (-i).toNat
          else 0) = fun i => if i = 0 then a else 0 := by
      funext i
      by_cases hi0 : i = 0
      · subst hi0
        simp [genusZeroFundamentalSolution_zero]
      by_cases hipos : 0 < i
      · have h1 : ¬ i ≤ 0 := by omega
        simp [h1, hi0]
      have hneg : i < 0 := by omega
      have h1 : i ≤ 0 := by omega
      have hne : (-i).toNat ≠ 0 := by
        rw [Ne, Int.toNat_eq_zero]
        omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
      rw [if_pos h1, hk]
      have hGFS : genusZeroFundamentalSolution B bulk (fun j => decide (degree j % 2 = 1)) cor
          a (decide (n % 2 = 1)) 0 0 (k + 1) = 0 := by
        rw [genusZeroFundamentalSolution.eq_def]
        dsimp only
        simp
      rw [hGFS]
      simp [hi0]
    rw [hfun] at hexp
    obtain ⟨-, s, p, -, hv, hconv⟩ :=
      (borelLoopExpansionAtInfinity_iff (ComplexPoint Y.over) ℂ _ _).mp hexp
    have hsum : ∀ i : ℕ, ((algebraMap (MvPolynomial Bool ℂ)
          (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ)) s.val).sum
          (fun j c => c * (if (i : ℤ) - (j : ℤ) = 0 then a else 0)) =
        ((algebraMap (MvPolynomial Bool ℂ)
          (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ)) s.val).coeff i * a := by
      intro i
      show (∑ j ∈ ((algebraMap (MvPolynomial Bool ℂ)
          (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ)) s.val).support,
          ((algebraMap (MvPolynomial Bool ℂ)
            (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ)) s.val).coeff j *
            (if (i : ℤ) - (j : ℤ) = 0 then a else 0)) = _
      by_cases hi : i ∈ ((algebraMap (MvPolynomial Bool ℂ)
          (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ)) s.val).support
      · rw [Finset.sum_eq_single_of_mem i hi]
        · simp
        · intro j _ hji
          have hne : ¬ ((i : ℤ) - (j : ℤ) = 0) := by
            intro h
            apply hji
            have h2 : (j : ℤ) = (i : ℤ) := by omega
            exact_mod_cast h2
          simp [hne]
      · have hci : ((algebraMap (MvPolynomial Bool ℂ)
            (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ)) s.val).coeff i = 0 :=
          Polynomial.notMem_support_iff.mp hi
        rw [Finset.sum_eq_zero]
        · simp [hci]
        · intro j _
          by_cases hji : j = i
          · subst hji
            simp [hci]
          · have hne : ¬ ((i : ℤ) - (j : ℤ) = 0) := by
              intro h
              apply hji
              have h2 : (j : ℤ) = (i : ℤ) := by omega
              exact_mod_cast h2
            simp [hne]
    have hp : p = (algebraMap (MvPolynomial Bool ℂ)
        (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ)) s.val * Polynomial.C a := by
      apply Polynomial.ext
      intro i
      have hc := hconv (i : ℤ)
      rw [hsum i] at hc
      simp only [Int.toNat_natCast, ge_iff_le, Int.natCast_nonneg, if_true] at hc
      rw [Polynomial.coeff_mul_C]
      exact hc.symm
    rw [hv, hp]
    have hmk : (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)) s.val *
        Localization.mk 1 s = 1 := by
      rw [Localization.mk_eq_mk'_apply]
      have hspec' : (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ))
            s.val * IsLocalization.mk' (HomogeneousParameterLocalization ℂ)
            (1 : MvPolynomial Bool ℂ) s = 1 := by
        have h := IsLocalization.mk'_spec' (HomogeneousParameterLocalization ℂ)
          (1 : MvPolynomial Bool ℂ) s
        rwa [map_one] at h
      exact hspec'
    have e1 : (algebraMap (MvPolynomial Bool ℂ)
          (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ)) s.val * Polynomial.C a =
        s.val • Polynomial.C a := (Algebra.smul_def _ _).symm
    rw [e1, ← TensorProduct.smul_tmul]
    have e2 : (s.val • (Localization.mk 1 s : HomogeneousParameterLocalization ℂ)) =
        (1 : HomogeneousParameterLocalization ℂ) := by
      rw [Algebra.smul_def]
      exact hmk
    rw [e2]
  -- Step 2: identity on all polynomial loops `1 ⊗ p`.
  have hXalg : (algebraMap (MvPolynomial Bool ℂ)
      (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ)) (MvPolynomial.X false) =
      Polynomial.X :=
    borelLoopParamCenterHom_X_false (ComplexPoint Y.over) _
  have hstep : ∀ q : BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ,
      K ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] q) =
          (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] q →
      K ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
          (q * Polynomial.X)) =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] (q * Polynomial.X) := by
    intro q hq
    have e1 : (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        (q * Polynomial.X) =
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
          (MvPolynomial.X false)) •
          ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] q) := by
      have hqX : q * Polynomial.X = (MvPolynomial.X false : MvPolynomial Bool ℂ) • q := by
        rw [Algebra.smul_def, hXalg]
        exact (Polynomial.commute_X q).eq.symm
      rw [hqX]
      simp only [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
        Algebra.algebraMap_self, RingHom.id_apply, mul_one]
      have e2 : (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ))
          (MvPolynomial.X false) =
          ((MvPolynomial.X false : MvPolynomial Bool ℂ) •
            (1 : HomogeneousParameterLocalization ℂ)) := by
        rw [Algebra.smul_def, mul_one]
      rw [e2, TensorProduct.smul_tmul (MvPolynomial.X false : MvPolynomial Bool ℂ)
        (1 : HomogeneousParameterLocalization ℂ) q, Algebra.smul_def]
    rw [e1, map_smul, hq]
  have hpoly : ∀ p : BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ,
      K ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p) =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      induction a using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, TensorProduct.tmul_add, map_add, hx, hy]
      | of k a' =>
        exact hgen _ k (fun q hq => by
          simp [DirectSum.of_apply, show k ≠ q from fun h => hq h.symm])
    | add p q hp hq =>
      rw [TensorProduct.tmul_add, map_add, hp, hq]
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc]
      exact hstep _ ih
  -- Step 3: identity on all pure tensors, then by induction on tensors.
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul c p =>
    have hc : c ⊗ₜ[MvPolynomial Bool ℂ] p =
        c • ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p) := by
      rw [TensorProduct.smul_tmul']
      simp
    rw [hc, map_smul, hpoly p]
  | add x y hx hy => rw [map_add, hx, hy]

end HodgeAtoms
