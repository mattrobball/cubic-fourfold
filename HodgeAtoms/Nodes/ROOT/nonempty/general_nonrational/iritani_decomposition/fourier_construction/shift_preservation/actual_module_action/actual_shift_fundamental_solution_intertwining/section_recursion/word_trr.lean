module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.«def».iritani.borel_algebraic_basis
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.repr_degree
import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Data.Finset.Sort
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_trr_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_trr_linear
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.convolution
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (W : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]

/-- Topological recursion for equivariant genus-zero correlators with a word of homogeneous
insertions: a cotangent power at the last marking is lowered by splitting off the first two. -/
@[blueprint "HodgeAtoms.geometricBorel_word_trr"]
theorem geometricBorel_word_trr (action : IsRankOneTorusAction W)
    [Finset.HasAntidiagonal (effectiveNumericalCurveClasses W.structureMap)] :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ {J : Type} [LinearOrder J] (cls : J → H) (deg : J → ℕ),
      (∀ j q, q ≠ deg j → cls j q = 0) →
      ∀ (b c a : H) (nb nc : ℕ), (∀ q, q ≠ nb → b q = 0) → (∀ q, q ≠ nc → c q = 0) →
      ∀ (d : effectiveNumericalCurveClasses W.structureMap) (k : ℕ) (w : List J),
      cor d (k + 1) (b :: c :: w.map cls) a =
        ∑ p ∈ Finset.antidiagonal d, ∑ U : Finset (Fin w.length),
          let l := U.sort (· ≤ ·)
          let r := Uᶜ.sort (· ≤ ·)
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ)) (l ++ r).get : Polynomial ℂ) *
            cor p.2 k (B.symm (cor p.1 0 (b :: c :: (l.map w.get).map cls)) ::
              (r.map w.get).map cls) a := by
  intro H B cor hIn J _ cls deg hcls b c a nb nc hb hc d k w
  letI : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  classical
  -- Finite homogeneous Borel basis.
  obtain ⟨N0, bW0, degreeW0, hunit, hdegW0⟩ :=
    borelHomogeneousBasis_of_algebraic_action W action
  obtain ⟨L, bW, degreeW, hdegW⟩ :
      ∃ L : ℕ, ∃ bW : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H,
        ∃ degreeW : Fin (L + 1) → ℕ, ∀ j q, q ≠ degreeW j → (bW j) q = 0 := by
    obtain ⟨j0, -⟩ := hunit
    cases N0 with
    | zero => exact absurd j0.isLt (by simp)
    | succ L => exact ⟨L, bW0, degreeW0, hdegW0⟩
  have hsmul : ∀ (p : Polynomial ℂ) (y : H),
      p • y = Polynomial.aeval (borelLambda (ComplexPoint W.over) ℂ) p * y :=
    fun p y => rfl
  obtain ⟨hadd, hsmul2⟩ := geometricBorelCorrelator_slot_linear W B cor hIn
  let C := fun p j l => B.symm (cor p j l)
  have hC : ∀ p j (l r : List H), IsLinearMap (Polynomial ℂ) fun z => C p j (l ++ z :: r) := by
    intro p j l r
    constructor
    · intro u v
      simp only [C, hadd, map_add]
    · intro t u
      simp only [C, hsmul2, map_smul]
  let sg := fun U : Finset (Fin w.length) =>
    (bulkKoszulSign (fun j => (deg (w.get j) : ℤ))
      (U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get : Polynomial ℂ)
  let F := fun y : Option (Option (Fin w.length)) → H =>
    C d (k+1) (y none :: y (some none) :: (List.finRange w.length).map (fun j => y (some (some j)))) -
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, ∑ U : Finset (Fin w.length), sg U •
        C p.2 k (C p.1 0 (y none :: y (some none) ::
          (U.sort (· ≤ ·)).map (fun j => y (some (some j)))) ::
          (Uᶜ.sort (· ≤ ·)).map (fun j => y (some (some j))))
  let x : Option (Option (Fin w.length)) → H
    | none => b
    | some none => c
    | some (some j) => cls (w.get j)
  let ok : Option (Option (Fin w.length)) → Fin (L+1) → Prop
    | none, _ => True
    | some none, _ => True
    | some (some j), t => Odd (degreeW t) ↔ Odd (deg (w.get j))
  have hx : ∀ i t, bW.repr (x i) t ≠ 0 → ok i t := by
    rintro (_ | (_ | i)) t ht
    · trivial
    · trivial
    obtain ⟨r, hr⟩ : ∃ r, (bW.repr (cls (w.get i)) t).coeff r ≠ 0 := by
      by_contra! h
      exact ht (Polynomial.ext fun j => by rw [Polynomial.coeff_zero]; exact h j)
    have h := borelBasis_repr_degree hsmul bW degreeW hdegW _ _ (hcls (w.get i)) t r hr
    change Odd (degreeW t) ↔ Odd (deg (w.get i))
    rw [Nat.odd_iff, Nat.odd_iff]
    omega
  have hf : F x = 0 := by
    refine wordTRRExtend bW ok F (wordTRRLinear C hC d k _ sg) ?_ x hx
    intro v hv
    have hsg (U : Finset (Fin w.length)) : sg U =
        (bulkKoszulSign (fun j => (degreeW (v (some (some j))) : ℤ))
          (U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get : Polynomial ℂ) := by
      unfold sg
      congr 1
      apply bulkKoszulSign_congr_odd
      intro j
      rw [Int.odd_natCast, Int.odd_natCast]
      exact (show Odd (degreeW (v (some (some j)))) ↔ Odd (deg (w.get j))
        from hv (some (some j))).symm
    simp only [F, hsg, C]
    exact sub_eq_zero.mpr (wordTRRBasis W B cor hIn L bW degreeW hdegW d k
      (v none) (v (some none)) w.length (fun j => v (some (some j))))
  have hh := congrArg (fun y => B y a) (sub_eq_zero.mp hf)
  have hword : (List.finRange w.length).map (fun j => cls (w.get j)) = w.map cls := by
    rw [← Function.comp_def, ← List.map_map, ← List.ofFn_eq_map, List.ofFn_get]
  simpa only [x, C, sg, hword, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, B.apply_symm_apply, List.map_map, Function.comp_def] using hh

end HodgeAtoms
