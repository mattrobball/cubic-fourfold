module

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.spec
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.lambda_power
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.genuszero
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.lambda_translate_degree
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.MvPolynomial.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

variable (Y : SmoothProjectiveComplexVariety)
  [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

/-- Given geometric Borel fundamental-solution inputs and the expansion at infinity of the
genus-zero descendant series on homogeneous constant loops, there exists a localized linear
endomorphism with the specified coefficient expansion. Uniqueness of the geometric inputs and
of the expansion at infinity identifies the values on all input pairs. -/
theorem equivariantFundamentalSolutionCoefficient_exists_of_expansion
    {J : Type} [LinearOrder J] (degree : J → ℕ)
    (bulk : J → (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
    (d : effectiveNumericalCurveClasses Y.structureMap) (m : J →₀ ℕ) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    (∃ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
        (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
          Module.Dual (Polynomial ℂ) H),
        GeometricBorelFundamentalSolutionInputs Y B cor) →
    (∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
        (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
          Module.Dual (Polynomial ℂ) H),
        GeometricBorelFundamentalSolutionInputs Y B cor →
        ∀ (a : H) (n : ℕ), (∀ q ≠ n, a q = 0) →
          ∃ v : LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ,
            BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ v
              (fun i : ℤ => if i ≤ 0 then
                genusZeroFundamentalSolution B bulk
                  (fun j => decide (degree j % 2 = 1)) cor a (decide (n % 2 = 1)) d m (-i).toNat
                else 0)) →
    ∃ K : (LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ) →ₗ[HomogeneousParameterLocalization ℂ]
        (LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ),
      EquivariantFundamentalSolutionCoefficientSpec Y degree bulk d m K := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro hinputs hexp
  classical
  let R := MvPolynomial Bool ℂ
  let A := HomogeneousParameterLocalization ℂ
  let P := BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ
  let L := LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ
  let D := effectiveNumericalCurveClasses Y.structureMap
  let odd : J → Bool := fun j => decide (degree j % 2 = 1)
  let beta : ℕ → Type := fun k =>
    (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) k : Type)
  let ofHom : (n : ℕ) → beta n → H := fun n x => DirectSum.of beta n x

  have hinputs_exists : ∃ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y B cor := hinputs
  obtain ⟨B0, cor0, hB0⟩ := hinputs

  -- Injectivity of evaluation at the equivariant parameter of a point.
  have haeval_inj : Function.Injective
      (Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ)) := by
    intro p q hpq
    by_contra hne
    have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
    have hcoeff : ∃ r, (p - q).coeff r ≠ 0 := by
      by_contra h
      push_neg at h
      exact hsub (Polynomial.ext h)
    obtain ⟨r, hr⟩ := hcoeff
    have hcomp := aeval_borelLambda_punit_component_ne_zero (p - q) r hr
    rw [map_sub, hpq, sub_self] at hcomp
    exact hcomp (by simp)

  -- A polynomial with a geometric descendant value is determined by that value.
  have value_unique : ∀ {n : ℕ} {d' : D} {v : Fin n → H} {a : Fin n → ℕ}
      {p q : Polynomial ℂ},
      IsGeometricBorelDescendantValue Y n d' v a p →
      IsGeometricBorelDescendantValue Y n d' v a q → p = q := by
    intro n d' v a p q hp hq
    obtain ⟨⟨stages, mark, compat, hval⟩, _⟩ := hp
    exact haeval_inj (hval.trans (hq.2 stages mark compat).symm)

  -- Geometric Borel inputs are determined by their geometric values.
  have hinputs_unique : ∀ (B B' : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor cor' : D → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y B cor →
      GeometricBorelFundamentalSolutionInputs Y B' cor' → B = B' ∧ cor = cor' := by
    intro B B' cor cor' hB hB'
    constructor
    · apply LinearEquiv.ext
      intro x
      apply LinearMap.ext
      intro y
      exact value_unique (hB.1 x y) (hB'.1 x y)
    · funext d' k xs
      apply LinearMap.ext
      intro b
      exact value_unique (hB.2 d' k xs b) (hB'.2 d' k xs b)

  -- Additivity and polynomial homogeneity of the geometric correlator.
  have hlin := geometricBorelCorrelator_slot_linear Y
  obtain ⟨hAdd, hSmul⟩ := hlin B0 cor0 hB0
  have hAdd' : ∀ (d' : D) (k : ℕ) (x y : H) (xs : List H),
      cor0 d' k ((x + y) :: xs) = cor0 d' k (x :: xs) + cor0 d' k (y :: xs) := by
    intro d' k x y xs
    simpa using hAdd d' k [] x y xs
  have hSmul' : ∀ (d' : D) (k : ℕ) (p : Polynomial ℂ) (x : H) (xs : List H),
      cor0 d' k ((p • x) :: xs) = p • cor0 d' k (x :: xs) := by
    intro d' k p x xs
    simpa using hSmul d' k [] p x xs

  -- The genus-zero descendant sequence as a function of the loop exponent.
  let ser : H → Bool → ℤ → H := fun a aOdd i =>
    if i ≤ 0 then
      genusZeroFundamentalSolution B0 bulk odd cor0 a aOdd d m (-i).toNat
    else 0

  have hCsmul : ∀ (c : ℂ) (x : H), (Polynomial.C c) • x = c • x := by
    intro c x
    change (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ) (Polynomial.C c)) * x =
      c • x
    rw [Polynomial.aeval_C]
    exact (Algebra.smul_def c x).symm

  have hXsmul : ∀ x : H, (Polynomial.X : Polynomial ℂ) • x =
      borelLambda (ComplexPoint Y.over) ℂ * x := by
    intro x
    change (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ) Polynomial.X) * x =
      borelLambda (ComplexPoint Y.over) ℂ * x
    rw [Polynomial.aeval_X]

  have ser_zero : ∀ (aOdd : Bool) (i : ℤ), ser 0 aOdd i = 0 := by
    intro aOdd i
    dsimp only [ser]
    split_ifs with hi
    · have h := genusZeroFundamentalSolution_smul B0 bulk odd cor0 hSmul'
        (0 : Polynomial ℂ) (0 : H) aOdd d m (-i).toNat
      simpa using h
    · rfl

  have ser_add : ∀ (a b : H) (aOdd : Bool) (i : ℤ),
      ser (a + b) aOdd i = ser a aOdd i + ser b aOdd i := by
    intro a b aOdd i
    dsimp only [ser]
    split_ifs with hi
    · rw [genusZeroFundamentalSolution_add B0 bulk odd cor0 hAdd']
    · simp

  have ser_smul_C : ∀ (c : ℂ) (a : H) (aOdd : Bool) (i : ℤ),
      ser (c • a) aOdd i = c • ser a aOdd i := by
    intro c a aOdd i
    dsimp only [ser]
    split_ifs with hi
    · have h := genusZeroFundamentalSolution_smul B0 bulk odd cor0 hSmul'
        (Polynomial.C c) a aOdd d m (-i).toNat
      have hL : (Polynomial.C c) • a = c • a := hCsmul c a
      have hR : (Polynomial.C c) •
          genusZeroFundamentalSolution B0 bulk odd cor0 a aOdd d m (-i).toNat =
          c • genusZeroFundamentalSolution B0 bulk odd cor0 a aOdd d m (-i).toNat :=
        hCsmul c _
      rw [hL, hR] at h
      exact h
    · rw [smul_zero]

  have ser_lambda : ∀ (a : H) (aOdd : Bool) (i : ℤ),
      ser ((Polynomial.X : Polynomial ℂ) • a) aOdd i =
        borelLambda (ComplexPoint Y.over) ℂ * ser a aOdd i := by
    intro a aOdd i
    dsimp only [ser]
    split_ifs with hi
    · have h := genusZeroFundamentalSolution_smul B0 bulk odd cor0 hSmul'
        (Polynomial.X) a aOdd d m (-i).toNat
      have hL : (Polynomial.X : Polynomial ℂ) • a =
          borelLambda (ComplexPoint Y.over) ℂ * a := hXsmul a
      have hR : (Polynomial.X : Polynomial ℂ) •
          genusZeroFundamentalSolution B0 bulk odd cor0 a aOdd d m (-i).toNat =
          borelLambda (ComplexPoint Y.over) ℂ *
            genusZeroFundamentalSolution B0 bulk odd cor0 a aOdd d m (-i).toNat :=
        hXsmul _
      rw [hL, hR] at h
      rw [hL]
      exact h
    · rw [mul_zero]

  -- Choose the localized loop with the required expansion for each homogeneous class.
  let vOf : (a : H) → (n : ℕ) → (∀ q ≠ n, a q = 0) → L := fun a n ha =>
    Classical.choose (hexp B0 cor0 hB0 a n ha)
  have vOf_spec : ∀ (a : H) (n : ℕ) (ha : ∀ q ≠ n, a q = 0),
      BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ (vOf a n ha)
        (ser a (decide (n % 2 = 1))) := by
    intro a n ha
    exact Classical.choose_spec (hexp B0 cor0 hB0 a n ha)

  have hpure : ∀ (n : ℕ) (x : beta n) (q : ℕ), q ≠ n → ofHom n x q = 0 := by
    intro n x q hq
    exact DirectSum.of_eq_of_ne n q x hq

  -- Degreewise linear maps on the homogeneous Borel pieces.
  have G_add : ∀ (n : ℕ) (x y : beta n),
      vOf (ofHom n (x + y)) n (hpure n (x + y)) =
        vOf (ofHom n x) n (hpure n x) + vOf (ofHom n y) n (hpure n y) := by
    intro n x y
    have h1 : ofHom n (x + y) = ofHom n x + ofHom n y := by
      change (DirectSum.lof ℂ ℕ beta n) (x + y) =
        (DirectSum.lof ℂ ℕ beta n) x + (DirectSum.lof ℂ ℕ beta n) y
      exact map_add (DirectSum.lof ℂ ℕ beta n) x y
    have hsum : BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ
        (vOf (ofHom n x) n (hpure n x) + vOf (ofHom n y) n (hpure n y))
        (ser (ofHom n x) (decide (n % 2 = 1)) + ser (ofHom n y) (decide (n % 2 = 1))) := by
      -- function addition pointwise
      have hx := vOf_spec (ofHom n x) n (hpure n x)
      have hy := vOf_spec (ofHom n y) n (hpure n y)
      exact borelLoopExpansionAtInfinity_add (ComplexPoint Y.over) ℂ hx hy
    have hseq : ser (ofHom n (x + y)) (decide (n % 2 = 1)) =
        ser (ofHom n x) (decide (n % 2 = 1)) + ser (ofHom n y) (decide (n % 2 = 1)) := by
      funext i
      rw [h1]
      exact ser_add (ofHom n x) (ofHom n y) (decide (n % 2 = 1)) i
    apply borelLoopExpansionAtInfinity_eq_of_same (ComplexPoint Y.over) ℂ
    · exact vOf_spec (ofHom n (x + y)) n (hpure n (x + y))
    · rw [hseq]
      exact hsum

  have G_smul : ∀ (n : ℕ) (c : ℂ) (x : beta n),
      vOf (ofHom n (c • x)) n (hpure n (c • x)) =
        c • vOf (ofHom n x) n (hpure n x) := by
    intro n c x
    have h1 : ofHom n (c • x) = c • ofHom n x := by
      change (DirectSum.lof ℂ ℕ beta n) (c • x) =
        c • (DirectSum.lof ℂ ℕ beta n) x
      exact map_smul (DirectSum.lof ℂ ℕ beta n) c x
    have hsmul : BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ
        (c • vOf (ofHom n x) n (hpure n x))
        (fun i => c • ser (ofHom n x) (decide (n % 2 = 1)) i) := by
      exact borelLoopExpansionAtInfinity_smul (ComplexPoint Y.over) ℂ c
        (vOf_spec (ofHom n x) n (hpure n x))
    have hseq : ser (ofHom n (c • x)) (decide (n % 2 = 1)) =
        fun i => c • ser (ofHom n x) (decide (n % 2 = 1)) i := by
      funext i
      rw [h1]
      exact ser_smul_C c (ofHom n x) (decide (n % 2 = 1)) i
    apply borelLoopExpansionAtInfinity_eq_of_same (ComplexPoint Y.over) ℂ
    · exact vOf_spec (ofHom n (c • x)) n (hpure n (c • x))
    · rw [hseq]
      exact hsmul

  let G : (n : ℕ) → beta n →ₗ[ℂ] L := fun n =>
    { toFun := fun x => vOf (ofHom n x) n (hpure n x)
      map_add' := fun x y => G_add n x y
      map_smul' := fun c x => G_smul n c x }

  let φ : H →ₗ[ℂ] L := DirectSum.toModule ℂ ℕ L G

  have φ_of : ∀ (n : ℕ) (x : beta n),
      φ (ofHom n x) = vOf (ofHom n x) n (hpure n x) := by
    intro n x
    change DirectSum.toModule ℂ ℕ L G (ofHom n x) = G n x
    conv_lhs => rw [show ofHom n x = DirectSum.lof ℂ ℕ beta n x from
      DirectSum.lof_eq_of ℂ ℕ beta n x]
    exact DirectSum.toModule_lof ℂ n x

  have hom_eq_of : ∀ {a : H} {n : ℕ}, (∀ q ≠ n, a q = 0) → a = ofHom n (a n) := by
    intro a n ha
    ext q
    by_cases hq : q = n
    · rw [hq]
      change a n = (DirectSum.of beta n) (a n) n
      exact (DirectSum.of_eq_same (β := beta) n (a n)).symm
    · rw [ha q hq]
      exact (hpure n (a n) q hq).symm

  -- Multiplication by the loop parameter and by the equivariant parameter on polynomial loops.
  have hlambda_smul : ∀ v : L,
      (algebraMap R A (MvPolynomial.X true)) • v =
        (algebraMap R L (MvPolynomial.X true)) * v := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => rw [smul_zero, mul_zero]
    | add x y hx hy => rw [smul_add, mul_add, hx, hy]
    | tmul x y =>
        have hA : algebraMap R L (MvPolynomial.X true) =
            algebraMap R A (MvPolynomial.X true) ⊗ₜ[R] (1 : P) := rfl
        rw [hA, Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul',
          smul_eq_mul]

  have hXtrueP : algebraMap R P (MvPolynomial.X true) =
      Polynomial.C (borelLambda (ComplexPoint Y.over) ℂ) := by
    change (borelLoopParamCenterHom (ComplexPoint Y.over) _ (MvPolynomial.X true)).1 =
      Polynomial.C (borelLambda (ComplexPoint Y.over) ℂ)
    rw [borelLoopParamCenterHom_X_true]

  have hlambda_exp : ∀ {v : L} {a : ℤ → H},
      BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ v a →
      BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ
        ((algebraMap R L (MvPolynomial.X true)) * v)
        (fun i => borelLambda (ComplexPoint Y.over) ℂ * a i) := by
    intro v a hv
    obtain ⟨⟨N, hN⟩, s, p, hinj, hv_eq, hconv⟩ :=
      (borelLoopExpansionAtInfinity_iff (ComplexPoint Y.over) ℂ v a).mp hv
    refine (borelLoopExpansionAtInfinity_iff (ComplexPoint Y.over) ℂ _ _).mpr
      ⟨⟨N, fun i hi => by rw [hN i hi, mul_zero]⟩, s,
        Polynomial.C (borelLambda (ComplexPoint Y.over) ℂ) * p, hinj, ?_, ?_⟩
    · rw [hv_eq, ← Algebra.smul_def, TensorProduct.smul_tmul', TensorProduct.smul_tmul,
        Algebra.smul_def, hXtrueP]
    · intro i
      have hsum : ((algebraMap R P) s.val).sum
            (fun j c => c * (borelLambda (ComplexPoint Y.over) ℂ * a (i - (j : ℤ)))) =
          borelLambda (ComplexPoint Y.over) ℂ * ((algebraMap R P) s.val).sum
            (fun j c => c * a (i - (j : ℤ))) := by
        unfold Polynomial.sum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only
        exact (mul_assoc _ _ _).symm.trans
          ((congrArg (· * a (i - (j : ℤ)))
            (borelLambda_comm (ComplexPoint Y.over) ℂ _).symm).trans (mul_assoc _ _ _))
      rw [hsum, hconv i]
      by_cases hi : 0 ≤ i <;> simp [hi]

  have hφ_lambda : ∀ a : H,
      φ ((Polynomial.X : Polynomial ℂ) • a) =
        (algebraMap R A (MvPolynomial.X true)) • φ a := by
    intro a
    induction a using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy =>
        rw [smul_add, map_add, map_add, hx, hy, smul_add]
    | of n x =>
        have hsmul0 := hXsmul (ofHom n x)
        obtain ⟨c2, hc2⟩ := borelLambda_degree_two (ComplexPoint Y.over) ℂ
        have hhom : ∀ q ≠ n + 2,
            (borelLambda (ComplexPoint Y.over) ℂ * ofHom n x) q = 0 := by
          intro q hq
          rw [hc2]
          exact borelCohomologyRing_homogeneous_mul (F := ComplexPoint Y.over)
            (DirectSum.of beta 2 c2) (ofHom n x)
            (fun j hj => DirectSum.of_eq_of_ne (β := beta) 2 j c2 hj)
            (fun j hj => hpure n x j hj) q (by omega)
        let y : beta (n + 2) := (borelLambda (ComplexPoint Y.over) ℂ * ofHom n x) (n + 2)
        have hprod_eq : borelLambda (ComplexPoint Y.over) ℂ * ofHom n x = ofHom (n + 2) y := by
          ext q
          by_cases hq : q = n + 2
          · rw [hq]
            exact (DirectSum.of_eq_same (n + 2) y).symm
          · rw [hhom q hq]
            exact (hpure (n + 2) y q hq).symm
        rw [hsmul0, hprod_eq, φ_of (n + 2) y, φ_of n x]
        apply borelLoopExpansionAtInfinity_eq_of_same (ComplexPoint Y.over) ℂ
        · exact vOf_spec (ofHom (n + 2) y) (n + 2) (hpure (n + 2) y)
        · have hpar : decide ((n + 2) % 2 = 1) = decide (n % 2 = 1) := by
            rw [Nat.add_mod_right]
          have h0 : BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ
              ((algebraMap R A (MvPolynomial.X true)) • vOf (ofHom n x) n (hpure n x))
              (fun i => borelLambda (ComplexPoint Y.over) ℂ *
                ser (ofHom n x) (decide (n % 2 = 1)) i) := by
            rw [hlambda_smul]
            exact hlambda_exp (vOf_spec (ofHom n x) n (hpure n x))
          have hseq : (fun i => borelLambda (ComplexPoint Y.over) ℂ *
                ser (ofHom n x) (decide (n % 2 = 1)) i) =
              ser (ofHom (n + 2) y) (decide ((n + 2) % 2 = 1)) := by
            funext i
            rw [hpar, ← hprod_eq, ← hXsmul (ofHom n x), ← ser_lambda]
          exact hseq ▸ h0

  -- Assemble a localized linear map by polynomial coefficients.
  let zA : A := algebraMap R A (MvPolynomial.X false)
  let fC : P →ₗ[ℂ] L :=
    Polynomial.lsum (R := ℂ) (A := H) (M := L) (fun i : ℕ => (zA ^ i) • φ)

  have fC_C_mul_X_pow : ∀ (a : H) (i : ℕ),
      fC (Polynomial.C a * Polynomial.X ^ i) = (zA ^ i) • φ a := by
    intro a i
    rw [show fC (Polynomial.C a * Polynomial.X ^ i) =
        Polynomial.lsum (R := ℂ) (A := H) (M := L) (fun i : ℕ => (zA ^ i) • φ)
          (Polynomial.C a * Polynomial.X ^ i) from rfl,
      Polynomial.lsum_apply, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.sum_monomial_index _ _ (by simp)]
    rfl

  have fC_eq_sum : ∀ p : P,
      fC p = ∑ i ∈ p.support, (zA ^ i) • φ (p.coeff i) := by
    intro p
    rw [show fC p = Polynomial.lsum (R := ℂ) (A := H) (M := L)
        (fun i : ℕ => (zA ^ i) • φ) p from rfl, Polynomial.lsum_apply,
      Polynomial.sum_def]
    rfl

  have fC_C : ∀ a : H, fC (Polynomial.C a) = φ a := by
    intro a
    have h := fC_C_mul_X_pow a 0
    simpa using h

  have fC_mul_X : ∀ p : P, fC (Polynomial.X * p) = zA • fC p := by
    intro p
    have hrew : (Polynomial.X : P) * p =
        ∑ i ∈ p.support, Polynomial.C (p.coeff i) * Polynomial.X ^ (i + 1) := by
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, Polynomial.X_mul_C, mul_assoc, ← pow_succ']
    rw [hrew, map_sum, fC_eq_sum p, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fC_C_mul_X_pow, pow_succ', smul_smul]

  have fC_mul_lambda : ∀ p : P,
      fC (Polynomial.C (borelLambda (ComplexPoint Y.over) ℂ) * p) =
        (algebraMap R A (MvPolynomial.X true)) • fC p := by
    intro p
    have hrew : Polynomial.C (borelLambda (ComplexPoint Y.over) ℂ) * p =
        ∑ i ∈ p.support,
          Polynomial.C (borelLambda (ComplexPoint Y.over) ℂ * p.coeff i) * Polynomial.X ^ i := by
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← Polynomial.C_mul]
    rw [hrew, map_sum, fC_eq_sum p, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fC_C_mul_X_pow]
    have hφlam : φ (borelLambda (ComplexPoint Y.over) ℂ * p.coeff i) =
        (algebraMap R A (MvPolynomial.X true)) • φ (p.coeff i) := by
      rw [← hXsmul (p.coeff i)]
      exact hφ_lambda (p.coeff i)
    rw [hφlam, smul_smul, smul_smul, mul_comm]

  have fC_Rlinear : ∀ (r : R) (p : P),
      fC (algebraMap R P r * p) = (algebraMap R A r) • fC p := by
    intro r
    refine MvPolynomial.induction_on (motive := fun r => ∀ (p : P),
      fC (algebraMap R P r * p) = (algebraMap R A r) • fC p) r ?_ ?_ ?_
    · intro c p
      have hCP : algebraMap R P (MvPolynomial.C c) = Polynomial.C (algebraMap ℂ H c) :=
        borelLoopAlgebra_algebraMap_C (ComplexPoint Y.over) c
      have hCA : algebraMap R A (MvPolynomial.C c) = algebraMap ℂ A c := by
        rw [← MvPolynomial.algebraMap_eq]
        rfl
      rw [hCP, hCA, ← Polynomial.algebraMap_apply (R := ℂ) (A := H) c]
      rw [← Algebra.smul_def, map_smul, IsScalarTower.algebraMap_smul]
    · intro s t hs ht p
      rw [map_add, map_add, add_mul, map_add, hs p, ht p, add_smul]
    · intro s b hs p
      cases b with
      | false =>
          rw [map_mul (algebraMap R P) s (MvPolynomial.X false),
            map_mul (algebraMap R A) s (MvPolynomial.X false),
            borelLoopAlgebra_algebraMap_X_false]
          change fC (algebraMap R P s * Polynomial.X * p) =
            (algebraMap R A s * zA) • fC p
          rw [mul_assoc, hs (Polynomial.X * p), fC_mul_X, smul_smul]
      | true =>
          rw [map_mul (algebraMap R P) s (MvPolynomial.X true),
            map_mul (algebraMap R A) s (MvPolynomial.X true), hXtrueP]
          change fC (algebraMap R P s * Polynomial.C (borelLambda (ComplexPoint Y.over) ℂ) * p) =
            (algebraMap R A s * algebraMap R A (MvPolynomial.X true)) • fC p
          rw [mul_assoc, hs (Polynomial.C (borelLambda (ComplexPoint Y.over) ℂ) * p),
            fC_mul_lambda, smul_smul]

  let fP : P →ₗ[R] L :=
    { toFun := fC
      map_add' := fC.map_add
      map_smul' := fun r p => by
        rw [Algebra.smul_def, fC_Rlinear r p]
        exact IsScalarTower.algebraMap_smul A r (fC p) }

  let bil : A →ₗ[A] P →ₗ[R] L :=
    { toFun := fun a => a • fP
      map_add' := fun a b => by
        ext p
        change (a + b) • fP p = a • fP p + b • fP p
        rw [add_smul]
      map_smul' := fun c a => by
        ext p
        change (c * a) • fP p = c • (a • fP p)
        rw [smul_smul] }

  let K : L →ₗ[A] L := TensorProduct.AlgebraTensorModule.lift bil

  have K_tmul : ∀ (a : A) (p : P), K (a ⊗ₜ[R] p) = a • fP p := by
    intro a p
    exact TensorProduct.AlgebraTensorModule.lift_tmul bil a p

  have K_const : ∀ a : H, K ((1 : A) ⊗ₜ[R] (Polynomial.C a)) = φ a := by
    intro a
    rw [K_tmul, one_smul]
    change fC (Polynomial.C a) = φ a
    exact fC_C a

  refine ⟨K, ?_⟩
  refine (equivariantFundamentalSolutionCoefficientSpec_def Y degree bulk d m K).mpr ?_
  refine ⟨hinputs_exists, ?_⟩
  intro B cor hB a n ha
  obtain ⟨rfl, rfl⟩ := hinputs_unique B B0 cor cor0 hB hB0
  rw [hom_eq_of ha, K_const (ofHom n (a n)), φ_of n (a n)]
  simpa only [ser] using vOf_spec (ofHom n (a n)) n (hpure n (a n))

end HodgeAtoms
