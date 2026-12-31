module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.change.geometric_borel_zero_last
import HodgeAtoms.Nodes.change.geometric_borel_cor_zero_unit_pairing
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
import HodgeAtoms.Nodes.change.geometricBorelDualPurity
import HodgeAtoms.Nodes.def.iritani.equivariant_fundamental_solution_coefficient.integral_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series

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

/-- The class dual to a primary correlator with homogeneous insertions is homogeneous, of the parity
of the sum of the degrees; in class zero with two insertions it is their product. -/
@[blueprint "HodgeAtoms.geometricBorel_word_dual_class"]
theorem geometricBorel_word_dual_class (action : IsRankOneTorusAction W) :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W B cor →
      (∀ a b : H, B.symm (cor 0 0 [a, b]) = a * b) ∧
      ∀ {J : Type} (cls : J → H) (deg : J → ℕ), (∀ j q, q ≠ deg j → cls j q = 0) →
      ∀ (d : effectiveNumericalCurveClasses W.structureMap) (w : List J), 2 ≤ w.length →
        ∃ n : ℕ, n % 2 = (w.map deg).sum % 2 ∧
          ∀ q, q ≠ n → B.symm (cor d 0 (w.map cls)) q = 0 := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  intro B cor hin
  obtain ⟨N, bbasis, -, ⟨j0, hj0⟩, -⟩ :=
    (geometricBorelFundamentalSolutionRealization W action).1
  have inj := lambdaInjective (ComplexPoint W.over) ⟨N, bbasis, j0, hj0⟩
  have hcup : ∀ a b : H, B (a * b) = cor 0 0 [a, b] := by
    intro a b
    apply LinearMap.ext
    intro y
    have hunit := geometricBorel_cor_zero_unit_pairing W inj B cor hin (a * b)
    have h1 : IsGeometricBorelDescendantValue W 3 0
        (fun i => if i.val = 2 then (a * b) * y else 1)
        (fun i => if i.val = 2 then 0 else 0) (cor 0 0 [a, b] y) := by
      have h := geometricBorel_zero_last W B cor hin 0 2 [a, b] rfl y
      simpa using h
    have h2 : IsGeometricBorelDescendantValue W 3 0
        (fun i => if i.val = 2 then (a * b) * y else 1)
        (fun i => if i.val = 2 then 0 else 0) (cor 0 0 [1, a * b] y) := by
      have h := geometricBorel_zero_last W B cor hin 0 2 [1, a * b] rfl y
      simpa using h
    have hEq := geometricBorelDescendantValue_unique W inj 3 0 _ _ _ _ h1 h2
    have h3 : cor 0 0 [1, a * b] y = B (a * b) y := DFunLike.congr_fun hunit y
    exact (hEq.trans h3).symm
  constructor
  · intro a b
    rw [← hcup a b]
    exact LinearEquiv.symm_apply_apply B _
  · intro J cls deg hcls d w _hwlen
    set Sdeg := (w.map deg).sum with hSdef
    set Ls := w.map cls with hLsdef
    set Ds := w.map deg with hDsdef
    set nov := novikovCurveDegree W d with hnovdef
    set t₀ : ℤ := (Sdeg : ℤ) - 2 * (TopologicalSpace.dim W.over.left : ℤ) - nov
      - 2 * ((w.length + 1 : ℕ) : ℤ) + 6 with ht0def
    have hδ : ∀ (j' : ℕ) (b : H),
        (∀ k : ℕ, (k : ℤ) ≠ (j' : ℤ) → b k = 0) →
        ∀ r : ℕ, ((cor d 0 Ls) b).coeff r ≠ 0 → 2 * (r : ℤ) = (j' : ℤ) + t₀ := by
      intro j' b hb r hr
      have hb' : ∀ k, b k ≠ 0 → k = j' := by
        intro k hk
        by_contra hkj
        exact hk (hb k (by exact_mod_cast hkj))
      set insL := Ls ++ [b] with hinsLdef
      set degL := Ds ++ [j'] with hdegLdef
      have hlen : degL.length = insL.length := by
        simp [hdegLdef, hinsLdef, hLsdef, hDsdef]
      let e : Fin insL.length → ℕ := fun i => degL.get (finCongr hlen.symm i)
      have hval0 := hin.2 d 0 Ls b
      have hins : ∀ i k, (insL.get i) k ≠ 0 → k = e i := by
        intro i k hk
        have hi_cases : i.val < Ls.length ∨ i.val = Ls.length := by
          have hlt := i.isLt
          simp [hinsLdef] at hlt
          omega
        have hDslen : Ds.length = Ls.length := by simp [hDsdef, hLsdef]
        rcases hi_cases with hlt | heq
        · have hwi : i.val < w.length := by
            have : Ls.length = w.length := by simp [hLsdef]
            omega
          have hins_eq : insL.get i = cls (w.get ⟨i.val, hwi⟩) := by
            simp [hinsLdef, hLsdef, List.get_eq_getElem, List.getElem_append_left, hwi]
          have he_eq : e i = deg (w.get ⟨i.val, hwi⟩) := by
            show degL.get (finCongr hlen.symm i) = deg (w.get ⟨i.val, hwi⟩)
            simp [hdegLdef, hDsdef, List.get_eq_getElem, List.getElem_append_left, hwi]
          rw [hins_eq] at hk
          rw [he_eq]
          by_contra hne
          exact hk (hcls _ _ hne)
        · have hins_eq : insL.get i = b := by
            simp [hinsLdef, List.get_eq_getElem, heq]
          have he_eq : e i = j' := by
            show degL.get (finCongr hlen.symm i) = j'
            have hiDs : i.val = Ds.length := heq.trans hDslen.symm
            show (Ds ++ [j']).get (finCongr hlen.symm i) = j'
            simp [List.get_eq_getElem, hiDs]
          rw [hins_eq] at hk
          rw [he_eq]
          exact hb' k hk
      have hcoeff := integral_coeff_eq W insL.length d insL.get e
        (fun i => if i.val = Ls.length then 0 else 0) (cor d 0 Ls b) hval0 hins r hr
      have hsum : (∑ i, ((e i : ℤ) +
          2 * (((fun i => if i.val = Ls.length then (0 : ℕ) else 0) i : ℤ))))
          = (Sdeg : ℤ) + (j' : ℤ) := by
        have hψ0 : ∀ i : Fin insL.length,
            ((fun i => if i.val = Ls.length then (0 : ℕ) else 0) i) = 0 := by
          intro i
          by_cases hi : i.val = Ls.length <;> simp [hi]
        simp_rw [hψ0]
        simp only [Nat.cast_zero, mul_zero, add_zero]
        rw [← Nat.cast_sum]
        have hsumℕ : (∑ i, e i) = Sdeg + j' := by
          have h1 : (∑ i, e i) = ∑ j, degL.get j := by
            show (∑ i, degL.get (finCongr hlen.symm i)) = ∑ j, degL.get j
            exact Equiv.sum_comp (finCongr hlen.symm) degL.get
          rw [h1]
          have h2 : (∑ j, degL.get j) = degL.sum := by
            rw [← List.sum_ofFn, List.ofFn_get]
          rw [h2]
          simp [hdegLdef, hDsdef, hSdef]
        rw [hsumℕ]
        simp only [Nat.cast_add]
      rw [hsum] at hcoeff
      have hlen2 : insL.length = w.length + 1 := by simp [hinsLdef, hLsdef]
      rw [hlen2] at hcoeff
      rw [ht0def]
      omega
    have hmem := pairingSymmDual_mem_borelIntegerDegree W B hin.1 (cor d 0 Ls) t₀ hδ
    rw [mem_borelIntegerDegree_iff] at hmem
    set Ndeg : ℤ := 2 * (TopologicalSpace.dim W.over.left : ℤ) + t₀ with hNdegdef
    have hNdeg_eq : Ndeg = (Sdeg : ℤ) - nov - 2 * ((w.length : ℤ) + 1) + 6 := by
      rw [hNdegdef, ht0def]
      push_cast
      ring
    have hnov_even : Even nov :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.actualNovikovGrading_even
        W.over (TopologicalSpace.dim W.over.left) d
    by_cases hNneg : Ndeg < 0
    · refine ⟨Sdeg, rfl, fun q _ => hmem q (by omega)⟩
    · have hNnonneg : 0 ≤ Ndeg := by omega
      have hcast : ((Ndeg.toNat : ℕ) : ℤ) = Ndeg := Int.toNat_of_nonneg hNnonneg
      obtain ⟨m, hm⟩ := hnov_even
      refine ⟨Ndeg.toNat, by omega, fun q hq => hmem q ?_⟩
      intro hqz
      apply hq
      have : ((q : ℕ) : ℤ) = ((Ndeg.toNat : ℕ) : ℤ) := hqz.trans hcast.symm
      exact_mod_cast this

end HodgeAtoms
