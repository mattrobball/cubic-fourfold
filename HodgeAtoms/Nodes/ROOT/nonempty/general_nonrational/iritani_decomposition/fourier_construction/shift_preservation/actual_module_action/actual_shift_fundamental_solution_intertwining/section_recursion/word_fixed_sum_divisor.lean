module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_fixed_sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_fixed_sum.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_degree_two
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_semilinear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.parameter_units
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.finite_support

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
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

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


/-- The divisor equation for the fixed-component side with one letter of degree two. -/
@[blueprint "HodgeAtoms.seidelWordFixedSum_divisor"]
theorem seidelWordFixedSum_divisor (k : ℤ) (hk : k = -1 ∨ k = 1) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D[X, I] → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W[X, I] B cor →
      ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] 2) (a b : H)
        (d : MasterCurveCoordinate N₁[X.over]) (nb : ℕ),
      let h : H := DirectSum.of (fun i : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ
      let R := seidelWordFixedSum X I r hr hcodim g k B cor (fun _ : Fin 1 => h) (fun _ => 2)
      R d a [0] b nb = algebraMap P A (MvPolynomial.C
        (masterCurveDegreeTwoCharacter X I r hr hcodim g ξ d)) * R d a [] b nb := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F[X, I] ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  intro H B cor hin ξ a b d nb
  dsimp only
  have action : IsRankOneTorusAction W[X, I] := masterTarget_action_coordinates g
  have hz : IsUnit (algebraMap P A (MvPolynomial.X false)) := by
    have hunit := homogeneousParameter_linear_isUnit 1 0 (Or.inl one_ne_zero)
    rwa [MvPolynomial.C_0, zero_mul, add_zero, MvPolynomial.C_1, one_mul] at hunit
  have hsmul : ∀ (p : P) (z : L[X, I]),
      algebraMap P L[X, I] p * z = (algebraMap P A p) • z := by
    intro p z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have hmap : algebraMap P L[X, I] p =
          (algebraMap P A p) ⊗ₜ[P] (1 : BorelLoopCohomologyRing F[X, I] ℂ) := rfl
      simp only [hmap, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
    | add x y hx hy => rw [mul_add, smul_add, hx, hy]
  have hτneg_c : homogeneousParameterTranslationAlgEquiv ℂ k
        (homogeneousParameterNegateZ ℂ (algebraMap P A (MvPolynomial.X false))) =
      -algebraMap P A (MvPolynomial.X false) := by
    have haeval : MvPolynomial.aeval
        ((fun i : Bool => if i then (MvPolynomial.X i : P) else -(MvPolynomial.X i : P)) : Bool → P)
        (MvPolynomial.X false : P) = -MvPolynomial.X false := by simp
    rw [homogeneousParameterNegateZ_algebraMap, haeval, map_neg, map_neg,
      (homogeneousParameterTranslationAlgEquiv_apply ℂ k).2.2.1]
  have hτneg : ∀ χ : ℂ, homogeneousParameterTranslationAlgEquiv ℂ k
        (homogeneousParameterNegateZ ℂ
          (algebraMap P A (MvPolynomial.C χ * MvPolynomial.X false))) =
      -algebraMap P A (MvPolynomial.C χ * MvPolynomial.X false) := by
    intro χ
    have hC : algebraMap P A (MvPolynomial.C χ) = algebraMap ℂ A χ :=
      (IsScalarTower.algebraMap_apply ℂ P A χ).symm
    have hα : homogeneousParameterTranslationAlgEquiv ℂ k
          (algebraMap P A (MvPolynomial.C χ * MvPolynomial.X false)) =
        algebraMap P A (MvPolynomial.C χ * MvPolynomial.X false) := by
      calc homogeneousParameterTranslationAlgEquiv ℂ k
            (algebraMap P A (MvPolynomial.C χ * MvPolynomial.X false))
          = homogeneousParameterTranslationAlgEquiv ℂ k (algebraMap P A (MvPolynomial.C χ)) *
            homogeneousParameterTranslationAlgEquiv ℂ k
              (algebraMap P A (MvPolynomial.X false)) := by rw [map_mul, map_mul]
        _ = algebraMap P A (MvPolynomial.C χ) * algebraMap P A (MvPolynomial.X false) := by
            rw [hC, AlgEquiv.commutes, ← hC,
              (homogeneousParameterTranslationAlgEquiv_apply ℂ k).2.2.1]
        _ = algebraMap P A (MvPolynomial.C χ * MvPolynomial.X false) := by rw [map_mul]
    have haeval : MvPolynomial.aeval
        ((fun i : Bool => if i then (MvPolynomial.X i : P) else -(MvPolynomial.X i : P)) : Bool → P)
        (MvPolynomial.C χ * MvPolynomial.X false : P) =
        -(MvPolynomial.C χ * MvPolynomial.X false) := by simp [map_mul]
    rw [homogeneousParameterNegateZ_algebraMap, haeval, map_neg, map_neg, hα]
  have hbs : ∀ w0 : Fin 1 → ℤ, bulkKoszulSign w0 ([0] : List (Fin 1)).get = 1 := by
    intro w0
    rw [bulkKoszulSign_pow_eq]
    simp
  have hsignpow : (-1 : ℤ) ^ (nb * 2) = 1 := by
    rw [pow_mul']
    simp
  have hsort0 : ∀ U : Finset (Fin 0), U.sort (· ≤ ·) = [] := by
    intro U
    have hU : U = ∅ := Subsingleton.elim _ _
    rw [hU, Finset.sort_empty]
  have hcompl0 : ((∅ : Finset (Fin 1))ᶜ) = Finset.univ := by decide
  have hcompl1 : ((Finset.univ : Finset (Fin 1))ᶜ) = ∅ := by decide
  have hsortuniv : (Finset.univ : Finset (Fin 1)).sort (· ≤ ·) = [0] := by
    have h1 : (Finset.univ : Finset (Fin 1)) = {0} := by
      ext i
      simp [Fin.eq_zero i]
    rw [h1]
    exact Finset.sort_singleton _ _
  have huniv1 : (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} := by decide
  rw [seidelWordFixedSum_eq, seidelWordFixedSum_eq]
  dsimp only
  simp only [List.length_singleton, List.length_nil]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finsum_eq_sum_of_support_subset
    (s := (seidelEffectiveCurveSplit_finite X I r hr hcodim g
      (d - masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)).toFinset),
    finsum_eq_sum_of_support_subset
    (s := (seidelEffectiveCurveSplit_finite X I r hr hcodim g
      (d - masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)).toFinset)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Set.Finite.mem_toFinset] at hp
    have hp' : κ[p.1] + κ[p.2] =
        d - masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k := hp
    rw [if_pos hp', if_pos hp']
    rw [Fintype.sum_eq_single (∅ : Finset (Fin 0))
      (fun U hU => (hU (Subsingleton.elim _ _)).elim)]
    rw [huniv1, Finset.sum_pair (show ((∅ : Finset (Fin 1)) ≠ Finset.univ) from by decide)]
    simp only [hsort0, hcompl0, hcompl1, hsortuniv, Finset.sort_empty, List.map_nil,
      List.map_cons, List.sum_cons, List.sum_nil, List.nil_append, List.append_nil, add_zero,
      mul_zero, pow_zero]
    have hlist0 : ((∅ : Finset (Fin 1)).sort (· ≤ ·) ++
        ((∅ : Finset (Fin 1))ᶜ).sort (· ≤ ·)) = [0] := by
      rw [Finset.sort_empty, hcompl0, hsortuniv, List.nil_append]
    have hlist1 : ((Finset.univ : Finset (Fin 1)).sort (· ≤ ·) ++
        ((Finset.univ : Finset (Fin 1))ᶜ).sort (· ≤ ·)) = [0] := by
      rw [hsortuniv, hcompl1, Finset.sort_empty, List.append_nil]
    have hlistR : ((∅ : Finset (Fin 0)).sort (· ≤ ·) ++
        ((∅ : Finset (Fin 0))ᶜ).sort (· ≤ ·)) = [] := by
      rw [hsort0 ∅, hsort0 ((∅ : Finset (Fin 0))ᶜ), List.nil_append]
    rw [hlist0, hlist1, hlistR, hbs, bulkKoszulSign_empty, hsignpow]
    simp only [Int.cast_one, mul_one, one_mul]
    set x := borelWordSolution W[X, I] B cor p.1 [] a with hxdef
    set y := borelWordSolution W[X, I] B cor p.2 [] b with hydef
    set xh := borelWordSolution W[X, I] B cor p.1
      [DirectSum.of (fun i : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ]
      a with hxhdef
    set yh := borelWordSolution W[X, I] B cor p.2
      [DirectSum.of (fun i : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ]
      b with hyhdef
    have div1 : algebraMap P L[X, I] (MvPolynomial.X false) * xh =
        (algebraMap P L[X, I] (MvPolynomial.C
            (equivariantDegreeTwoCharacter W[X, I] ξ p.1) * MvPolynomial.X false) +
          (1 : A) ⊗ₜ[P] (Polynomial.C
            (DirectSum.of (fun i : ℕ =>
              (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ) :
            BorelLoopCohomologyRing F[X, I] ℂ)) * x :=
      borelWordSolution_divisor W[X, I] action B cor hin ξ p.1 a
    have div2 : algebraMap P L[X, I] (MvPolynomial.X false) * yh =
        (algebraMap P L[X, I] (MvPolynomial.C
            (equivariantDegreeTwoCharacter W[X, I] ξ p.2) * MvPolynomial.X false) +
          (1 : A) ⊗ₜ[P] (Polynomial.C
            (DirectSum.of (fun i : ℕ =>
              (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ) :
            BorelLoopCohomologyRing F[X, I] ℂ)) * y :=
      borelWordSolution_divisor W[X, I] action B cor hin ξ p.2 b
    have exc : seidelComponentForm X I r hr hcodim g k
          (((1 : A) ⊗ₜ[P] (Polynomial.C
            (DirectSum.of (fun i : ℕ =>
              (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ) :
            BorelLoopCohomologyRing F[X, I] ℂ)) * x) y j -
        seidelComponentForm X I r hr hcodim g k x
          (((1 : A) ⊗ₜ[P] (Polynomial.C
            (DirectSum.of (fun i : ℕ =>
              (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ) :
            BorelLoopCohomologyRing F[X, I] ℂ)) * y) j =
        algebraMap P A (MvPolynomial.C (masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
            (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)) *
          MvPolynomial.X false) *
          seidelComponentForm X I r hr hcodim g k x y j :=
      seidelComponentForm_degree_two X I r hr hcodim g k j ξ x y
    have lin := seidelComponentForm_semilinear X I r hr hcodim g k j
    have e1 : algebraMap P A (MvPolynomial.X false) *
          seidelComponentForm X I r hr hcodim g k xh y j =
        algebraMap P A (MvPolynomial.C (equivariantDegreeTwoCharacter W[X, I] ξ p.1) *
            MvPolynomial.X false) * seidelComponentForm X I r hr hcodim g k x y j +
          seidelComponentForm X I r hr hcodim g k
            (((1 : A) ⊗ₜ[P] (Polynomial.C
              (DirectSum.of (fun i : ℕ =>
                (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ) :
              BorelLoopCohomologyRing F[X, I] ℂ)) * x) y j := by
      have h : seidelComponentForm X I r hr hcodim g k
            (algebraMap P L[X, I] (MvPolynomial.X false) * xh) y j =
          seidelComponentForm X I r hr hcodim g k
            ((algebraMap P L[X, I] (MvPolynomial.C
                (equivariantDegreeTwoCharacter W[X, I] ξ p.1) * MvPolynomial.X false) +
              (1 : A) ⊗ₜ[P] (Polynomial.C
                (DirectSum.of (fun i : ℕ =>
                  (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ) :
                BorelLoopCohomologyRing F[X, I] ℂ)) * x) y j :=
        congrArg (fun z => seidelComponentForm X I r hr hcodim g k z y j) div1
      rw [hsmul, add_mul, hsmul, (lin _ _ _ 0 0).1, (lin _ 0 _ 0 _).2.2.1,
        (lin _ 0 _ 0 _).2.2.1] at h
      exact h
    have e2 : algebraMap P A (MvPolynomial.X false) *
          seidelComponentForm X I r hr hcodim g k x yh j =
        algebraMap P A (MvPolynomial.C (equivariantDegreeTwoCharacter W[X, I] ξ p.2) *
            MvPolynomial.X false) * seidelComponentForm X I r hr hcodim g k x y j -
          seidelComponentForm X I r hr hcodim g k x
            (((1 : A) ⊗ₜ[P] (Polynomial.C
              (DirectSum.of (fun i : ℕ =>
                (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ) :
              BorelLoopCohomologyRing F[X, I] ℂ)) * y) j := by
      have h : seidelComponentForm X I r hr hcodim g k x
            (algebraMap P L[X, I] (MvPolynomial.X false) * yh) j =
          seidelComponentForm X I r hr hcodim g k x
            ((algebraMap P L[X, I] (MvPolynomial.C
                (equivariantDegreeTwoCharacter W[X, I] ξ p.2) * MvPolynomial.X false) +
              (1 : A) ⊗ₜ[P] (Polynomial.C
                (DirectSum.of (fun i : ℕ =>
                  (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ) :
                BorelLoopCohomologyRing F[X, I] ℂ)) * y) j :=
        congrArg (fun z => seidelComponentForm X I r hr hcodim g k x z j) div2
      rw [hsmul, add_mul, hsmul, (lin _ 0 _ _ 0).2.1, (lin _ 0 _ 0 _).2.2.2,
        (lin _ 0 _ 0 _).2.2.2, hτneg_c, hτneg] at h
      linear_combination -h
    have heff1 : masterCurveDegreeTwoCharacter X I r hr hcodim g ξ κ[p.1] =
        equivariantDegreeTwoCharacter W[X, I] ξ p.1 :=
      masterCurveDegreeTwoCharacter_effective X I r hr hcodim g ξ p.1
    have heff2 : masterCurveDegreeTwoCharacter X I r hr hcodim g ξ κ[p.2] =
        equivariantDegreeTwoCharacter W[X, I] ξ p.2 :=
      masterCurveDegreeTwoCharacter_effective X I r hr hcodim g ξ p.2
    have hchi : masterCurveDegreeTwoCharacter X I r hr hcodim g ξ d =
        masterCurveDegreeTwoCharacter X I r hr hcodim g ξ κ[p.1] +
        masterCurveDegreeTwoCharacter X I r hr hcodim g ξ κ[p.2] +
        masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
          (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k) := by
      have hd : d = κ[p.1] + κ[p.2] +
          masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k := by
        rw [hp']
        exact (sub_add_cancel d _).symm
      rw [hd, map_add, map_add]
    have hα : algebraMap P A (MvPolynomial.C
          (equivariantDegreeTwoCharacter W[X, I] ξ p.1) * MvPolynomial.X false) +
        algebraMap P A (MvPolynomial.C
          (equivariantDegreeTwoCharacter W[X, I] ξ p.2) * MvPolynomial.X false) +
        algebraMap P A (MvPolynomial.C (masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
            (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)) *
          MvPolynomial.X false) =
        algebraMap P A (MvPolynomial.C (masterCurveDegreeTwoCharacter X I r hr hcodim g ξ d)) *
          algebraMap P A (MvPolynomial.X false) := by
      rw [← heff1, ← heff2, hchi, ← map_mul, ← map_add, ← map_add]
      congr 1
      rw [map_add, map_add]
      ring
    have hαF : (algebraMap P A (MvPolynomial.C
            (equivariantDegreeTwoCharacter W[X, I] ξ p.1) * MvPolynomial.X false) +
          algebraMap P A (MvPolynomial.C
            (equivariantDegreeTwoCharacter W[X, I] ξ p.2) * MvPolynomial.X false) +
          algebraMap P A (MvPolynomial.C (masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
              (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)) *
            MvPolynomial.X false)) *
          seidelComponentForm X I r hr hcodim g k x y j =
        (algebraMap P A (MvPolynomial.C (masterCurveDegreeTwoCharacter X I r hr hcodim g ξ d)) *
          algebraMap P A (MvPolynomial.X false)) *
          seidelComponentForm X I r hr hcodim g k x y j :=
      congrArg (fun t => t * seidelComponentForm X I r hr hcodim g k x y j) hα
    refine hz.mul_left_cancel ?_
    rw [mul_add, e2, e1]
    linear_combination exc + hαF
  · intro p hp
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra h
    exact hp (if_neg h)
  · intro p hp
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra h
    exact hp (if_neg h)

end HodgeAtoms
