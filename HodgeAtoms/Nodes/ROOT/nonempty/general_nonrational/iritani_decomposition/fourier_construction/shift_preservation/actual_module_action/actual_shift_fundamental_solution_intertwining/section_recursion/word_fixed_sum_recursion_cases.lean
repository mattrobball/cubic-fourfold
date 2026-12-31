module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_fixed_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_three_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_recursion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_semilinear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_fixed_sum.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.finite_support
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv.api
import Mathlib.Data.Finset.Sort

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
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


/-- The fixed-component form vanishes when the second class is zero. -/
theorem seidelComponentForm_zero_right (k : ℤ) (j : Fin 3) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (x : L[X, I]), seidelComponentForm X I r hr hcodim g k x 0 j = 0 := by
  intro x
  have h := (seidelComponentForm_semilinear X I r hr hcodim g k j x 0 0 0 (0 : A)).2.1
  simp only [add_zero] at h
  exact add_eq_left.mp h.symm

/-- The fixed-component form is additive over a finite sum in the second class, over curve
splits. -/
theorem seidelComponentForm_sum_right_D (k : ℤ) (j : Fin 3) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (t : Finset (D[X, I] × D[X, I])) (f : (D[X, I] × D[X, I]) → L[X, I]) (x : L[X, I]),
    seidelComponentForm X I r hr hcodim g k x (∑ i ∈ t, f i) j =
      ∑ i ∈ t, seidelComponentForm X I r hr hcodim g k x (f i) j := by
  intro t f x
  have form := seidelComponentForm_semilinear X I r hr hcodim g k j
  induction t using Finset.induction with
  | empty => simp [seidelComponentForm_zero_right X I r hr hcodim g k j x]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (form x 0 (f a) (∑ i ∈ t, f i) (0 : A)).2.1, ih]

/-- The fixed-component form is additive over a finite sum in the second class, over finsets
of positions. -/
theorem seidelComponentForm_sum_right_F (k : ℤ) (j : Fin 3) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (m : ℕ) (t : Finset (Finset (Fin m))) (f : Finset (Fin m) → L[X, I]) (x : L[X, I]),
    seidelComponentForm X I r hr hcodim g k x (∑ i ∈ t, f i) j =
      ∑ i ∈ t, seidelComponentForm X I r hr hcodim g k x (f i) j := by
  intro m t f x
  have form := seidelComponentForm_semilinear X I r hr hcodim g k j
  induction t using Finset.induction with
  | empty => simp [seidelComponentForm_zero_right X I r hr hcodim g k j x]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (form x 0 (f a) (∑ i ∈ t, f i) (0 : A)).2.1, ih]

/-- Integer multiples in the second class come out of the fixed-component form as scalars. -/
theorem seidelComponentForm_intCast_right (k : ℤ) (j : Fin 3) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (n : ℤ) (x y : L[X, I]), seidelComponentForm X I r hr hcodim g k x (n • y) j =
      ((n : A)) * seidelComponentForm X I r hr hcodim g k x y j := by
  intro n x y
  have form := seidelComponentForm_semilinear X I r hr hcodim g k j
  rw [← Int.cast_smul_eq_zsmul A n y, (form x 0 y 0 _).2.2.2]
  simp only [map_intCast]

/-- The parameter `z` acting on a localized class is multiplication by its image. -/
theorem homogeneousParameter_z_smul :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (x : L[X, I]), (algebraMap P A (MvPolynomial.X false)) • x =
      algebraMap P L[X, I] (MvPolynomial.X false) * x := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    show ((algebraMap P A (MvPolynomial.X false)) * a) ⊗ₜ[P] b =
      algebraMap P L[X, I] (MvPolynomial.X false) * (a ⊗ₜ[P] b)
    rw [Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      ← Algebra.smul_def (MvPolynomial.X false) a, ← Algebra.smul_def (MvPolynomial.X false) b]
    exact TensorProduct.smul_tmul (MvPolynomial.X false) a b
  | add x y hx hy => rw [smul_add, mul_add, hx, hy]

/-- Expansion of the product of a fixed-component form with the `z`-multiple of a word
solution in the second class, by the recursion of the solution. -/
theorem seidelComponentForm_z_smul_expand_right (k : ℤ) [Finset.HasAntidiagonal D[X, I]] :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D[X, I] → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W[X, I] B cor →
      ∀ {J : Type} [LinearOrder J] (cls : J → H) (deg : J → ℕ),
      (∀ j q, q ≠ deg j → cls j q = 0) →
      ∀ (b : H) (nb : ℕ) (hb : ∀ q, q ≠ nb → b q = 0) (α : J) (v : List J)
        (j : Fin 3) (lhs : L[X, I]) (q : D[X, I]) (c : A),
      -(c * seidelComponentForm X I r hr hcodim g k lhs
          ((algebraMap P A (MvPolynomial.X false)) •
            borelWordSolution W[X, I] B cor q (cls α :: v.map cls) b) j) =
        ∑ pp ∈ Finset.antidiagonal q, ∑ V2 : Finset (Fin v.length),
          -(c * (((bulkKoszulSign (fun i => (deg (v.get i) : ℤ))
              ((V2.sort (· ≤ ·) ++ V2ᶜ.sort (· ≤ ·)).get) : ℤ) : A) *
            seidelComponentForm X I r hr hcodim g k lhs
              (borelWordSolution W[X, I] B cor pp.2
                (((V2ᶜ.sort (· ≤ ·)).map v.get).map cls)
                (B.symm (cor pp.1 0 (b :: cls α ::
                  (((V2.sort (· ≤ ·)).map v.get).map cls))))) j)) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F[X, I] ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  intro H B cor hin J _ cls deg hcls b nb hb α v j lhs q c
  have action : IsRankOneTorusAction W[X, I] := masterTarget_action_coordinates g
  rw [homogeneousParameter_z_smul,
    borelWordSolution_recursion W[X, I] action B cor hin cls deg hcls b nb hb q α v,
    seidelComponentForm_sum_right_D X I r hr hcodim g k j, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun pp _ => ?_
  rw [seidelComponentForm_sum_right_F X I r hr hcodim g k j, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun V2 _ => ?_
  rw [seidelComponentForm_intCast_right X I r hr hcodim g k j]

/-- The fixed-component form vanishes when the first class is zero. -/
theorem seidelComponentForm_zero_left (k : ℤ) (j : Fin 3) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (y : L[X, I]), seidelComponentForm X I r hr hcodim g k 0 y j = 0 := by
  intro y
  have h := (seidelComponentForm_semilinear X I r hr hcodim g k j 0 0 y 0 (0 : A)).1
  simp only [add_zero] at h
  exact add_eq_left.mp h.symm

/-- The fixed-component form is additive over a finite sum in the first class, over curve
splits. -/
theorem seidelComponentForm_sum_left_D (k : ℤ) (j : Fin 3) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (t : Finset (D[X, I] × D[X, I])) (f : (D[X, I] × D[X, I]) → L[X, I]) (y : L[X, I]),
    seidelComponentForm X I r hr hcodim g k (∑ i ∈ t, f i) y j =
      ∑ i ∈ t, seidelComponentForm X I r hr hcodim g k (f i) y j := by
  intro t f y
  have form := seidelComponentForm_semilinear X I r hr hcodim g k j
  induction t using Finset.induction with
  | empty => simp [seidelComponentForm_zero_left X I r hr hcodim g k j y]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (form (f a) (∑ i ∈ t, f i) y 0 (0 : A)).1, ih]

/-- The fixed-component form is additive over a finite sum in the first class, over finsets
of positions. -/
theorem seidelComponentForm_sum_left_F (k : ℤ) (j : Fin 3) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (m : ℕ) (t : Finset (Finset (Fin m))) (f : Finset (Fin m) → L[X, I]) (y : L[X, I]),
    seidelComponentForm X I r hr hcodim g k (∑ i ∈ t, f i) y j =
      ∑ i ∈ t, seidelComponentForm X I r hr hcodim g k (f i) y j := by
  intro m t f y
  have form := seidelComponentForm_semilinear X I r hr hcodim g k j
  induction t using Finset.induction with
  | empty => simp [seidelComponentForm_zero_left X I r hr hcodim g k j y]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (form (f a) (∑ i ∈ t, f i) y 0 (0 : A)).1, ih]

/-- Integer multiples in the first class come out of the fixed-component form as scalars. -/
theorem seidelComponentForm_intCast_left (k : ℤ) (j : Fin 3) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (n : ℤ) (x y : L[X, I]), seidelComponentForm X I r hr hcodim g k (n • x) y j =
      ((n : A)) * seidelComponentForm X I r hr hcodim g k x y j := by
  intro n x y
  have form := seidelComponentForm_semilinear X I r hr hcodim g k j
  rw [← Int.cast_smul_eq_zsmul A n x]
  exact (form x 0 y 0 _).2.2.1

/-- Expansion of the product of a fixed-component form with the `z`-multiple of a word
solution in the first class, by the recursion of the solution. -/
theorem seidelComponentForm_z_smul_expand_left (k : ℤ) [Finset.HasAntidiagonal D[X, I]] :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D[X, I] → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W[X, I] B cor →
      ∀ {J : Type} [LinearOrder J] (cls : J → H) (deg : J → ℕ),
      (∀ j q, q ≠ deg j → cls j q = 0) →
      ∀ (a : H) (na : ℕ) (ha : ∀ q, q ≠ na → a q = 0) (α : J) (v : List J)
        (j : Fin 3) (rhs : L[X, I]) (q : D[X, I]) (c : A),
      c * seidelComponentForm X I r hr hcodim g k
          ((algebraMap P A (MvPolynomial.X false)) •
            borelWordSolution W[X, I] B cor q (cls α :: v.map cls) a) rhs j =
        ∑ pp ∈ Finset.antidiagonal q, ∑ U2 : Finset (Fin v.length),
          c * (((bulkKoszulSign (fun i => (deg (v.get i) : ℤ))
              ((U2.sort (· ≤ ·) ++ U2ᶜ.sort (· ≤ ·)).get) : ℤ) : A) *
            seidelComponentForm X I r hr hcodim g k
              (borelWordSolution W[X, I] B cor pp.2
                (((U2ᶜ.sort (· ≤ ·)).map v.get).map cls)
                (B.symm (cor pp.1 0 (a :: cls α ::
                  (((U2.sort (· ≤ ·)).map v.get).map cls))))) rhs j) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F[X, I] ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  intro H B cor hin J _ cls deg hcls a na ha α v j rhs q c
  have action : IsRankOneTorusAction W[X, I] := masterTarget_action_coordinates g
  rw [homogeneousParameter_z_smul,
    borelWordSolution_recursion W[X, I] action B cor hin cls deg hcls a na ha q α v,
    seidelComponentForm_sum_left_D X I r hr hcodim g k j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pp _ => ?_
  rw [seidelComponentForm_sum_left_F X I r hr hcodim g k j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U2 _ => ?_
  rw [seidelComponentForm_intCast_left X I r hr hcodim g k j]


/-- Case A term computation for the fixed-component recursion: the prepended letter on
the first side. -/
@[blueprint "HodgeAtoms.seidelWordFixedSum_caseA_term"]
theorem seidelWordFixedSum_caseA_term (k : ℤ) [Finset.HasAntidiagonal D[X, I]] :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D[X, I] → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W[X, I] B cor →
      ∀ {J : Type} [LinearOrder J] (cls : J → H) (deg : J → ℕ),
      (∀ j q, q ≠ deg j → cls j q = 0) →
      ∀ (a b : H) (na : ℕ) (ha : ∀ q, q ≠ na → a q = 0) (α : J) (w : List J) (nb : ℕ)
        (j : Fin 3) (pq : D[X, I] × D[X, I]) (U : Finset (Fin w.length))
        (U' : Finset (Fin (α :: w).length)), U' = insert 0 (U.image Fin.succ) →
      algebraMap P A (MvPolynomial.X false) *
          ((((-1 : ℤ) ^ (nb * (((U'ᶜ.sort (· ≤ ·)).map (α :: w).get).map deg).sum) *
            bulkKoszulSign (fun i => (deg ((α :: w).get i) : ℤ))
              ((U'.sort (· ≤ ·) ++ U'ᶜ.sort (· ≤ ·)).get) : ℤ) : A) *
          seidelComponentForm X I r hr hcodim g k
            (borelWordSolution W[X, I] B cor pq.1 (((U'.sort (· ≤ ·)).map (α :: w).get).map cls) a)
            (borelWordSolution W[X, I] B cor pq.2 (((U'ᶜ.sort (· ≤ ·)).map (α :: w).get).map cls) b) j) =
        ∑ pp ∈ Finset.antidiagonal pq.1,
          ∑ U2 : Finset (Fin (((U.sort (· ≤ ·)).map w.get).length)),
          (((((-1 : ℤ) ^ (nb * (((Uᶜ.sort (· ≤ ·)).map w.get).map deg).sum) *
            bulkKoszulSign (fun i => (deg (w.get i) : ℤ)) ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) *
            bulkKoszulSign (fun i => (deg (((U.sort (· ≤ ·)).map w.get).get i) : ℤ))
              ((U2.sort (· ≤ ·) ++ U2ᶜ.sort (· ≤ ·)).get) : ℤ) : A) *
            seidelComponentForm X I r hr hcodim g k
              (borelWordSolution W[X, I] B cor pp.2
                (((U2ᶜ.sort (· ≤ ·)).map ((U.sort (· ≤ ·)).map w.get).get).map cls)
                (B.symm (cor pp.1 0 (a :: cls α ::
                  (((U2.sort (· ≤ ·)).map ((U.sort (· ≤ ·)).map w.get).get).map cls)))))
              (borelWordSolution W[X, I] B cor pq.2 (((Uᶜ.sort (· ≤ ·)).map w.get).map cls) b) j)) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F[X, I] ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  intro H B cor hin J _ cls deg hcls a b na ha α w nb j pq U U' hU'eq
  have form := fun j => seidelComponentForm_semilinear X I r hr hcodim g k j
  have hζ : homogeneousParameterTranslationAlgEquiv ℂ k
        (homogeneousParameterNegateZ ℂ (algebraMap P A (MvPolynomial.X false))) =
      -algebraMap P A (MvPolynomial.X false) := by
    rw [homogeneousParameterNegateZ_algebraMap]
    simp only [MvPolynomial.aeval_X, Bool.false_eq_true, ite_false, map_neg]
    rw [(homogeneousParameterTranslationAlgEquiv_apply ℂ k).2.2.1]
  have hFoSmul1 : ∀ (j : Fin 3) (c : A) (x y : L[X, I]),
      seidelComponentForm X I r hr hcodim g k (c • x) y j =
        c * seidelComponentForm X I r hr hcodim g k x y j :=
    fun j c x y => (form j x 0 y 0 c).2.2.1
  have hεw : ∀ U : Finset (Fin w.length),
      bulkKoszulSign (fun i => (deg (w.get i) : ℤ)) ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) =
        (-1 : ℤ) ^ (∑ x ∈ U, ∑ y ∈ Uᶜ,
          if Odd (deg (w.get x)) ∧ Odd (deg (w.get y)) ∧ y < x then 1 else 0) := by
    intro U
    rw [word_bulkKoszulSign_pair _ (Finset.pairwise_sort U (· ≤ ·))
      (Finset.pairwise_sort Uᶜ (· ≤ ·)), word_monomialCrossCount_sort]
    simp only [Int.odd_natCast]
  have hsucc : StrictMono (Fin.succ : Fin w.length → Fin (w.length + 1)) :=
    fun {a b} hab => Fin.succ_lt_succ_iff.mpr hab
  have hsort1 : (insert 0 (U.image Fin.succ)).sort (· ≤ ·) =
      0 :: (U.sort (· ≤ ·)).map Fin.succ := by
    rw [Finset.sort_insert (· ≤ ·) (fun b _ => Fin.zero_le b) (by simp [Fin.succ_ne_zero]), word_sort_image hsucc]
  have hsort2 : ((insert 0 (U.image Fin.succ))ᶜ).sort (· ≤ ·) =
      (Uᶜ.sort (· ≤ ·)).map Fin.succ := by
    rw [word_compl_insert_zero_succ_image, word_sort_image hsucc]
  have hmap1 : ∀ V : Finset (Fin w.length),
      ((V.sort (· ≤ ·)).map Fin.succ).map (α :: w).get = (V.sort (· ≤ ·)).map w.get := by
    intro V
    simp only [List.map_map, Function.comp_apply]
    try congr 1
    try funext i
    try simp
  have hl' : (((insert 0 (U.image Fin.succ) : Finset (Fin (α :: w).length)).sort
        (· ≤ ·))).map (α :: w).get =
      α :: (U.sort (· ≤ ·)).map w.get := by
    have h1 : ((insert 0 (U.image Fin.succ) : Finset (Fin (α :: w).length)).sort
        (· ≤ ·)) = 0 :: (U.sort (· ≤ ·)).map Fin.succ :=
      (Finset.sort_insert (· ≤ ·) (fun b _ => Fin.zero_le b)
        (by simp [Fin.succ_ne_zero])).trans (congrArg (0 :: ·) (word_sort_image hsucc U))
    rw [h1, List.map_cons, hmap1]
    simp
  have hr' : (((insert 0 (U.image Fin.succ) : Finset (Fin (α :: w).length))ᶜ).sort
        (· ≤ ·)).map (α :: w).get =
      (Uᶜ.sort (· ≤ ·)).map w.get := by
    have h2 : (((insert 0 (U.image Fin.succ) : Finset (Fin (α :: w).length))ᶜ).sort
        (· ≤ ·)) = (Uᶜ.sort (· ≤ ·)).map Fin.succ :=
      (congrArg (fun t => t.sort (· ≤ ·)) (word_compl_insert_zero_succ_image U)).trans
        (word_sort_image hsucc Uᶜ)
    rw [h2, hmap1]
  have hεαw : bulkKoszulSign (fun i => (deg ((α :: w).get i) : ℤ))
      (((insert 0 (U.image Fin.succ) : Finset (Fin (α :: w).length)).sort (· ≤ ·) ++
        (((insert 0 (U.image Fin.succ) : Finset (Fin (α :: w).length))ᶜ).sort
          (· ≤ ·))).get) =
      bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
        ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) :=
    (word_bulkKoszulSign_succ_insert α w deg U).trans (hεw U).symm
  rw [hU'eq, hl', hr', hεαw, List.map_cons]
  have step : algebraMap P A (MvPolynomial.X false) *
        ((((-1 : ℤ) ^ (nb * (((Uᶜ.sort (· ≤ ·)).map w.get).map deg).sum) *
          bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : ℤ) : A) *
        seidelComponentForm X I r hr hcodim g k
          (borelWordSolution W[X, I] B cor pq.1
            (cls α :: (((U.sort (· ≤ ·)).map w.get).map cls)) a)
          (borelWordSolution W[X, I] B cor pq.2 (((Uᶜ.sort (· ≤ ·)).map w.get).map cls) b) j)
      = ((((-1 : ℤ) ^ (nb * (((Uᶜ.sort (· ≤ ·)).map w.get).map deg).sum) *
          bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : ℤ) : A) *
        seidelComponentForm X I r hr hcodim g k
          ((algebraMap P A (MvPolynomial.X false)) •
            borelWordSolution W[X, I] B cor pq.1
              (cls α :: (((U.sort (· ≤ ·)).map w.get).map cls)) a)
          (borelWordSolution W[X, I] B cor pq.2 (((Uᶜ.sort (· ≤ ·)).map w.get).map cls) b) j) := by
    rw [hFoSmul1]; ring
  rw [step, seidelComponentForm_z_smul_expand_left X I r hr hcodim g k B cor hin cls deg hcls a na ha]
  refine Finset.sum_congr rfl fun pp _ => Finset.sum_congr rfl fun U2 _ => ?_
  push_cast
  ring

/-- Case B term computation for the fixed-component recursion: the prepended letter on
the second side. -/
@[blueprint "HodgeAtoms.seidelWordFixedSum_caseB_term"]
theorem seidelWordFixedSum_caseB_term (k : ℤ) [Finset.HasAntidiagonal D[X, I]] :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D[X, I] → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W[X, I] B cor →
      ∀ {J : Type} [LinearOrder J] (cls : J → H) (deg : J → ℕ),
      (∀ j q, q ≠ deg j → cls j q = 0) →
      ∀ (a b : H) (nb : ℕ) (hb : ∀ q, q ≠ nb → b q = 0) (α : J) (w : List J)
        (j : Fin 3) (pq : D[X, I] × D[X, I]) (U : Finset (Fin w.length))
        (U' : Finset (Fin (α :: w).length)), U' = U.image Fin.succ →
      ¬ (0 : Fin (α :: w).length) ∈ U' →
      algebraMap P A (MvPolynomial.X false) *
          ((((-1 : ℤ) ^ (nb * (((U'ᶜ.sort (· ≤ ·)).map (α :: w).get).map deg).sum) *
            bulkKoszulSign (fun i => (deg ((α :: w).get i) : ℤ))
              ((U'.sort (· ≤ ·) ++ U'ᶜ.sort (· ≤ ·)).get) : ℤ) : A) *
          seidelComponentForm X I r hr hcodim g k
            (borelWordSolution W[X, I] B cor pq.1 (((U'.sort (· ≤ ·)).map (α :: w).get).map cls) a)
            (borelWordSolution W[X, I] B cor pq.2 (((U'ᶜ.sort (· ≤ ·)).map (α :: w).get).map cls) b) j) =
        ∑ pp ∈ Finset.antidiagonal pq.2,
          ∑ V2 : Finset (Fin (((Uᶜ.sort (· ≤ ·)).map w.get).length)),
          -((((( -1 : ℤ) ^ (nb * (deg α + (((Uᶜ.sort (· ≤ ·)).map w.get).map deg).sum)) *
            bulkKoszulSign (fun i => (deg ((α :: w).get i) : ℤ))
              (((U.image Fin.succ : Finset (Fin (α :: w).length)).sort (· ≤ ·) ++
                (((U.image Fin.succ : Finset (Fin (α :: w).length))ᶜ).sort (· ≤ ·))).get) *
            bulkKoszulSign (fun i => (deg (((Uᶜ.sort (· ≤ ·)).map w.get).get i) : ℤ))
              ((V2.sort (· ≤ ·) ++ V2ᶜ.sort (· ≤ ·)).get) : ℤ) : A) *
            seidelComponentForm X I r hr hcodim g k
              (borelWordSolution W[X, I] B cor pq.1 (((U.sort (· ≤ ·)).map w.get).map cls) a)
              (borelWordSolution W[X, I] B cor pp.2
                (((V2ᶜ.sort (· ≤ ·)).map ((Uᶜ.sort (· ≤ ·)).map w.get).get).map cls)
                (B.symm (cor pp.1 0 (b :: cls α ::
                  (((V2.sort (· ≤ ·)).map ((Uᶜ.sort (· ≤ ·)).map w.get).get).map cls))))) j)) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F[X, I] ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  intro H B cor hin J _ cls deg hcls a b nb hb α w j pq U U' hU'eq h0
  have form := fun j => seidelComponentForm_semilinear X I r hr hcodim g k j
  have hζ : homogeneousParameterTranslationAlgEquiv ℂ k
        (homogeneousParameterNegateZ ℂ (algebraMap P A (MvPolynomial.X false))) =
      -algebraMap P A (MvPolynomial.X false) := by
    rw [homogeneousParameterNegateZ_algebraMap]
    simp only [MvPolynomial.aeval_X, Bool.false_eq_true, ite_false, map_neg]
    rw [(homogeneousParameterTranslationAlgEquiv_apply ℂ k).2.2.1]
  have hFoSmul2 : ∀ (j : Fin 3) (c : A) (x y : L[X, I]),
      seidelComponentForm X I r hr hcodim g k x (c • y) j =
        homogeneousParameterTranslationAlgEquiv ℂ k (homogeneousParameterNegateZ ℂ c) *
          seidelComponentForm X I r hr hcodim g k x y j :=
    fun j c x y => (form j x 0 y 0 c).2.2.2
  have hsucc : StrictMono (Fin.succ : Fin w.length → Fin (w.length + 1)) :=
    fun {a b} hab => Fin.succ_lt_succ_iff.mpr hab
  have hmap1 : ∀ V : Finset (Fin w.length),
      ((V.sort (· ≤ ·)).map Fin.succ).map (α :: w).get = (V.sort (· ≤ ·)).map w.get := by
    intro V
    simp only [List.map_map, Function.comp_apply]
    try congr 1
    try funext i
    try simp
  have hl' : (((U.image Fin.succ : Finset (Fin (α :: w).length)).sort (· ≤ ·))).map
        (α :: w).get =
      (U.sort (· ≤ ·)).map w.get := by
    have h1 : ((U.image Fin.succ : Finset (Fin (α :: w).length)).sort (· ≤ ·)) =
        (U.sort (· ≤ ·)).map Fin.succ := word_sort_image hsucc U
    rw [h1, hmap1]
  have hr' : ((((U.image Fin.succ : Finset (Fin (α :: w).length))ᶜ).sort (· ≤ ·))).map
        (α :: w).get =
      α :: (Uᶜ.sort (· ≤ ·)).map w.get := by
    have h2 : (((U.image Fin.succ : Finset (Fin (α :: w).length))ᶜ).sort (· ≤ ·)) =
        0 :: (Uᶜ.sort (· ≤ ·)).map Fin.succ :=
      (congrArg (fun t => t.sort (· ≤ ·)) (word_compl_succ_image U)).trans
        ((Finset.sort_insert (· ≤ ·) (fun b _ => Fin.zero_le b)
          (by simp [Fin.succ_ne_zero])).trans (congrArg (0 :: ·) (word_sort_image hsucc Uᶜ)))
    rw [h2, List.map_cons, hmap1]
    simp
  have hεαw : bulkKoszulSign (fun i => (deg ((α :: w).get i) : ℤ))
      (((U.image Fin.succ : Finset (Fin (α :: w).length)).sort (· ≤ ·) ++
        (((U.image Fin.succ : Finset (Fin (α :: w).length))ᶜ).sort (· ≤ ·))).get) =
      (-1 : ℤ) ^ ((∑ x ∈ U, ∑ y ∈ Uᶜ,
          if Odd (deg (w.get x)) ∧ Odd (deg (w.get y)) ∧ y < x then 1 else 0) +
        (if Odd (deg α) then ∑ i ∈ U, if Odd (deg (w.get i)) then 1 else 0 else 0)) :=
    word_bulkKoszulSign_succ_image α w deg U
  rw [hU'eq, hl', hr', hεαw, List.map_cons, List.map_cons, List.sum_cons]
  have step : algebraMap P A (MvPolynomial.X false) *
        ((((-1 : ℤ) ^ (nb * (deg α + (((Uᶜ.sort (· ≤ ·)).map w.get).map deg).sum)) *
          (-1 : ℤ) ^ ((∑ x ∈ U, ∑ y ∈ Uᶜ,
              if Odd (deg (w.get x)) ∧ Odd (deg (w.get y)) ∧ y < x then 1 else 0) +
            (if Odd (deg α) then ∑ i ∈ U, if Odd (deg (w.get i)) then 1 else 0 else 0)) : ℤ) : A) *
        seidelComponentForm X I r hr hcodim g k
          (borelWordSolution W[X, I] B cor pq.1 (((U.sort (· ≤ ·)).map w.get).map cls) a)
          (borelWordSolution W[X, I] B cor pq.2
            (cls α :: (((Uᶜ.sort (· ≤ ·)).map w.get).map cls)) b) j)
      = -(((((-1 : ℤ) ^ (nb * (deg α + (((Uᶜ.sort (· ≤ ·)).map w.get).map deg).sum)) *
          (-1 : ℤ) ^ ((∑ x ∈ U, ∑ y ∈ Uᶜ,
              if Odd (deg (w.get x)) ∧ Odd (deg (w.get y)) ∧ y < x then 1 else 0) +
            (if Odd (deg α) then ∑ i ∈ U, if Odd (deg (w.get i)) then 1 else 0 else 0)) : ℤ) : A) *
        seidelComponentForm X I r hr hcodim g k
          (borelWordSolution W[X, I] B cor pq.1 (((U.sort (· ≤ ·)).map w.get).map cls) a)
          ((algebraMap P A (MvPolynomial.X false)) •
            borelWordSolution W[X, I] B cor pq.2
              (cls α :: (((Uᶜ.sort (· ≤ ·)).map w.get).map cls)) b) j)) := by
    rw [hFoSmul2, hζ]; ring
  rw [step, seidelComponentForm_z_smul_expand_right X I r hr hcodim g k B cor hin cls deg hcls b nb hb]
  refine Finset.sum_congr rfl fun pp _ => Finset.sum_congr rfl fun V2 _ => ?_
  rw [← hεαw]
  push_cast
  ring


end HodgeAtoms
