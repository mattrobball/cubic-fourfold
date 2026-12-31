module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«a1ac94ba142539b683c38138».connection_coefficients
public import HodgeAtoms.Nodes.change.«a1ac94ba142539b683c38138».equivariant_tangent_chern_class
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantDegreeTwoCharacter
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.«def».iritani.equivariant_quantum_cohomology_public.ampleNovikovEnergy
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Data.Sigma.Interval
public import Mathlib.FieldTheory.IsRealClosed.Real
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkDegree
public import HodgeAtoms.Nodes.«def».iritani.equivariant_quantum_cohomology_public.equivariantTargetPoincarePairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.nablaZ.api
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.recognition
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.shift_extension
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.homogeneous_family
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.nablaFamily
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.nablaTheta.api
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.nablaQ.api
import HodgeAtoms.Nodes.«def».iritani.effective_curve_energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open scoped MonObj

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Idx" => {a : ℕ // 0 < a}





/-- The carrier `H_T^*(Y)[z][[Q, θ]]` of the equivariant quantum D-module of `Y`: the graded
completion, in each total degree, in the Novikov variables (with the energy of the ample class `ω`)
and in abstract formal bulk generators labelled by the given degree numbers. No homogeneous basis
of `H_T^*(Y)` is supplied here; identifying these generators with coordinates dual to such a basis
is deferred to the specialisation supplying the basis. Coefficients are `ℂ`, as in Iritani,
Section 2.4, for a complex variety with Borel cohomology over `ℂ`. -/
@[blueprint "equivariant_quantum_d_module_carrier"]
def equivariantQuantumDModuleCarrier (Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ} (degree : Fin (L + 1) → ℕ) : ModuleCat ℂ :=
  gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ)
    (borelLoopIntegerGrading (ComplexPoint Y.over))
    ↥(effectiveNumericalCurveClasses Y.structureMap) (novikovCurveDegree Y)
    (ampleNovikovEnergy Y ω)
    (equivariantBulkDegree degree)

open scoped Classical in
/-- The coefficient family of an element of the equivariant quantum D-module: the coefficient in
`H_T^*(Y)[z]` of each Novikov and bulk monomial, zero at monomials with a repeated odd
coordinate. -/
def equivariantQuantumDModuleCoeff (Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ} (degree : Fin (L + 1) → ℕ)
    (x : equivariantQuantumDModuleCarrier Y ω degree) :
    EquivariantConnection.Family (ComplexPoint Y.over)
      ↥(effectiveNumericalCurveClasses Y.structureMap) Idx := fun d m =>
  if TauCeti.OddSquarefree (EquivariantConnection.parity (equivariantBulkOdd degree)) m then
    gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ)
      (borelLoopIntegerGrading (ComplexPoint Y.over))
      ↥(effectiveNumericalCurveClasses Y.structureMap) (novikovCurveDegree Y)
      (ampleNovikovEnergy Y ω)
      (equivariantBulkDegree degree) d
      (m.comapDomain Subtype.val Subtype.val_injective.injOn,
        m.support.subtype fun a => Odd (equivariantBulkDegree degree a)) x
  else 0

open scoped Classical in
/-- The coefficient family map of the equivariant quantum D-module is injective: an element is
determined by its coefficients at all Novikov degrees and bulk monomials. -/
@[blueprint "equivariant_quantum_d_module_coeff_injective"]
theorem equivariantQuantumDModuleCoeff_injective (Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ} (degree : Fin (L + 1) → ℕ) :
    Function.Injective (equivariantQuantumDModuleCoeff Y ω degree) := by
  classical
  intro x y hxy
  refine gradedNovikovBulkCoeff_ext ℂ (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ)
    (borelLoopIntegerGrading (ComplexPoint Y.over))
    ↥(effectiveNumericalCurveClasses Y.structureMap) (novikovCurveDegree Y)
    (ampleNovikovEnergy Y ω) (equivariantBulkDegree degree) ?_
  intro q mb
  obtain ⟨e, s⟩ := mb
  let m : Idx →₀ ℕ :=
    (∑ b ∈ e.support, Finsupp.single (b : Idx) (e b)) +
      ∑ b ∈ s, Finsupp.single (b : Idx) 1
  have h1 : ∀ a : Idx, (∑ b ∈ e.support, Finsupp.single (b : Idx) (e b)) a =
      (if h : Even (equivariantBulkDegree degree a) then e ⟨a, h⟩ else 0) := by
    intro a
    rw [Finsupp.finsetSum_apply]
    by_cases ha : Even (equivariantBulkDegree degree a)
    · rw [dif_pos ha]
      have hne : ∀ b ∈ e.support,
          b ≠ (⟨a, ha⟩ : {a : Idx // Even (equivariantBulkDegree degree a)}) →
          (Finsupp.single (b : Idx) (e b)) a = 0 := by
        intro b _ hbne
        by_cases hba : (b : Idx) = a
        · exact absurd (Subtype.ext hba) hbne
        · have hna : a ≠ (b : Idx) := fun h => hba h.symm
          simp [Finsupp.single_apply, hna]
      by_cases hb : (⟨a, ha⟩ : {a : Idx // Even (equivariantBulkDegree degree a)}) ∈
          e.support
      · rw [Finset.sum_eq_single_of_mem _ hb hne]
        simp
      · rw [Finsupp.notMem_support_iff.mp hb]
        apply Finset.sum_eq_zero
        intro b hbmem
        by_cases hba : (b : Idx) = a
        · have : b = (⟨a, ha⟩ : {a : Idx // Even (equivariantBulkDegree degree a)}) :=
            Subtype.ext hba
          exact absurd (this ▸ hbmem) hb
        · have hna : a ≠ (b : Idx) := fun h => hba h.symm
          simp [Finsupp.single_apply, hna]
    · rw [dif_neg ha]
      apply Finset.sum_eq_zero
      intro b _
      by_cases hba : (b : Idx) = a
      · exfalso
        apply ha
        rw [← hba]
        exact b.2
      · have hna : a ≠ (b : Idx) := fun h => hba h.symm
        simp [Finsupp.single_apply, hna]
  have h2 : ∀ a : Idx, (∑ b ∈ s, Finsupp.single (b : Idx) 1) a =
      (if h : Odd (equivariantBulkDegree degree a) then
        (if ⟨a, h⟩ ∈ s then 1 else 0) else 0) := by
    intro a
    rw [Finsupp.finsetSum_apply]
    by_cases ha : Odd (equivariantBulkDegree degree a)
    · rw [dif_pos ha]
      have hne : ∀ b ∈ s,
          b ≠ (⟨a, ha⟩ : {a : Idx // Odd (equivariantBulkDegree degree a)}) →
          (Finsupp.single (b : Idx) 1) a = 0 := by
        intro b _ hbne
        by_cases hba : (b : Idx) = a
        · exact absurd (Subtype.ext hba) hbne
        · have hna : a ≠ (b : Idx) := fun h => hba h.symm
          simp [Finsupp.single_apply, hna]
      by_cases hb : (⟨a, ha⟩ : {a : Idx // Odd (equivariantBulkDegree degree a)}) ∈ s
      · rw [if_pos hb, Finset.sum_eq_single_of_mem _ hb hne]
        simp
      · rw [if_neg hb]
        apply Finset.sum_eq_zero
        intro b hbmem
        by_cases hba : (b : Idx) = a
        · have : b = (⟨a, ha⟩ : {a : Idx // Odd (equivariantBulkDegree degree a)}) :=
            Subtype.ext hba
          exact absurd (this ▸ hbmem) hb
        · have hna : a ≠ (b : Idx) := fun h => hba h.symm
          simp [Finsupp.single_apply, hna]
    · rw [dif_neg ha]
      apply Finset.sum_eq_zero
      intro b _
      by_cases hba : (b : Idx) = a
      · exfalso
        apply ha
        rw [← hba]
        exact b.2
      · have hna : a ≠ (b : Idx) := fun h => hba h.symm
        simp [Finsupp.single_apply, hna]
  have hm_apply : ∀ a : Idx, m a =
      (if h : Even (equivariantBulkDegree degree a) then e ⟨a, h⟩ else 0) +
        (if h : Odd (equivariantBulkDegree degree a) then
          (if ⟨a, h⟩ ∈ s then 1 else 0) else 0) := by
    intro a
    rw [Finsupp.add_apply, h1 a, h2 a]
  have hm_even : m.comapDomain Subtype.val Subtype.val_injective.injOn = e := by
    ext b
    rw [Finsupp.comapDomain_apply, hm_apply, dif_pos b.2,
      dif_neg (Nat.not_odd_iff_even.mpr b.2), add_zero]
  have hm_odd : m.support.subtype (fun a => Odd (equivariantBulkDegree degree a)) = s := by
    ext ⟨a, ha⟩
    rw [Finset.mem_subtype, Finsupp.mem_support_iff, hm_apply,
      dif_neg (Nat.not_even_iff_odd.mpr ha), dif_pos ha]
    split_ifs with hs
    · simp [hs, ha]
    · simp [hs]
  have hm_sq : TauCeti.OddSquarefree
      (EquivariantConnection.parity (equivariantBulkOdd degree)) m := by
    rw [TauCeti.oddSquarefree_iff]
    intro a ha
    have hodd : Odd (equivariantBulkDegree degree a) := by
      by_contra hno
      have hbo : equivariantBulkOdd degree a = false := by
        simp [equivariantBulkOdd_apply, hno]
      rw [EquivariantConnection.parity_apply, hbo] at ha
      simp at ha
    rw [hm_apply, dif_neg (Nat.not_even_iff_odd.mpr hodd), dif_pos hodd]
    split_ifs <;> norm_num
  have h3 := congrFun (congrFun hxy q) m
  simp only [equivariantQuantumDModuleCoeff] at h3
  rw [if_pos hm_sq, if_pos hm_sq, hm_even, hm_odd] at h3
  exact h3


/-- Decoding the ordered pair of even exponents and odd support attached to an odd-squarefree
monomial recovers the monomial. -/
theorem equivariantBulkDecode_oddSquarefree {L : ℕ} (degree : Fin (L + 1) → ℕ)
    (m : Idx →₀ ℕ)
    (hm : TauCeti.OddSquarefree
      (EquivariantConnection.parity (equivariantBulkOdd degree)) m) :
    equivariantBulkDecode degree
      (m.comapDomain Subtype.val Subtype.val_injective.injOn,
        m.support.subtype fun a => Odd (equivariantBulkDegree degree a)) = m := by
  classical
  ext a
  rw [equivariantBulkDecode_apply]
  rw [TauCeti.oddSquarefree_iff] at hm
  by_cases ha : Even (equivariantBulkDegree degree a)
  · rw [dif_pos ha, dif_neg (Nat.not_odd_iff_even.mpr ha), add_zero]
    simp [Finsupp.comapDomain_apply]
  · have haodd : Odd (equivariantBulkDegree degree a) := Nat.not_even_iff_odd.mp ha
    rw [dif_neg ha, dif_pos haodd, zero_add]
    have hm1 : m a ≤ 1 := hm a (by
      rw [EquivariantConnection.parity_apply]
      simp [equivariantBulkOdd_apply, haodd])
    have hmem : (⟨a, haodd⟩ : {a : Idx // Odd (equivariantBulkDegree degree a)}) ∈
        (m.support.subtype fun a => Odd (equivariantBulkDegree degree a)) ↔ m a ≠ 0 := by
      simp [Finsupp.mem_support_iff]
    by_cases hmem2 : (⟨a, haodd⟩ :
        {a : Idx // Odd (equivariantBulkDegree degree a)}) ∈
        (m.support.subtype fun a => Odd (equivariantBulkDegree degree a))
    · have hm1' : m a = 1 := by
        have hne : m a ≠ 0 := hmem.mp hmem2
        omega
      rw [hm1', if_pos hmem2]
    · have hz : m a = 0 := by
        by_contra hne
        exact hmem2 (hmem.mpr hne)
      rw [hz, if_neg hmem2]

/-- The coefficient at `Q^d θ^m` of an element in the degree-`w` piece of the equivariant
quantum D-module completion is homogeneous of total degree
`w - novikovCurveDegree(d) - bulkWeight(m)`. -/
theorem equivariantQuantumDModuleCoeff_mem_piece
    (Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ} (degree : Fin (L + 1) → ℕ)
    (w : ℤ) {x : equivariantQuantumDModuleCarrier Y ω degree}
    (hx : x ∈ gradedNovikovBulkPiece ℂ (borelLoopIntegerGrading (ComplexPoint Y.over))
      (novikovCurveDegree Y) (ampleNovikovEnergy Y ω) (equivariantBulkDegree degree) w)
    (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ) :
    equivariantQuantumDModuleCoeff Y ω degree x d m ∈
      borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
        (w - novikovCurveDegree Y d - equivariantBulkMonomialWeight degree m) := by
  classical
  rw [equivariantQuantumDModuleCoeff]
  by_cases hm : TauCeti.OddSquarefree
      (EquivariantConnection.parity (equivariantBulkOdd degree)) m
  · rw [if_pos hm]
    let mb : ({a : Idx // Even (equivariantBulkDegree degree a)} →₀ ℕ) ×
        Finset {a : Idx // Odd (equivariantBulkDegree degree a)} :=
      (m.comapDomain Subtype.val Subtype.val_injective.injOn,
        m.support.subtype fun a => Odd (equivariantBulkDegree degree a))
    have hcoeff := gradedNovikovBulkCoeff_mem_piece
      (R := ℂ) (GH := borelLoopIntegerGrading (ComplexPoint Y.over))
      (degM := novikovCurveDegree Y) (wt := ampleNovikovEnergy Y ω)
      (d := equivariantBulkDegree degree) (w := w) (x := x) hx d mb
    have hbideg : (CountableSuperPolynomialAlgebra.monomialBidegree
        (equivariantBulkDegree degree) mb).1 =
        equivariantBulkMonomialWeight degree m := by
      rw [monomialBidegree_fst_decode degree mb,
        equivariantBulkDecode_oddSquarefree degree m hm]
    simpa [borelLoopIntegerGrading, hbideg] using hcoeff
  · rw [if_neg hm]
    exact (borelLoopIntegerDegree _ _).zero_mem



/-- If an additive operation `op` on coefficient families shifts total degree by `shift` and
vanishes at bulk monomials with a repeated odd coordinate when the input coefficient there is
zero, then it is induced by an element of the equivariant quantum D-module completion. -/
theorem equivariantQuantumDModuleCoeff_exists_of_additive_homogeneous
    (Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ} (degree : Fin (L + 1) → ℕ) (shift : ℤ)
    (op : EquivariantConnection.Family (ComplexPoint Y.over)
        ↥(effectiveNumericalCurveClasses Y.structureMap) Idx →
      EquivariantConnection.Family (ComplexPoint Y.over)
        ↥(effectiveNumericalCurveClasses Y.structureMap) Idx)
    (hadd : ∀ f g, op (f + g) = op f + op g)
    (hdeg : ∀ (w : ℤ) (f), (∀ d m, f d m ∈ borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
        (w - novikovCurveDegree Y d - equivariantBulkMonomialWeight degree m)) →
      ∀ d m, op f d m ∈ borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
        (w + shift - novikovCurveDegree Y d - equivariantBulkMonomialWeight degree m))
    (hvan : ∀ f d m, f d m = 0 → ¬ TauCeti.OddSquarefree
      (EquivariantConnection.parity (equivariantBulkOdd degree)) m → op f d m = 0)
    (x : equivariantQuantumDModuleCarrier Y ω degree) :
    ∃ y : equivariantQuantumDModuleCarrier Y ω degree,
      equivariantQuantumDModuleCoeff Y ω degree y =
        op (equivariantQuantumDModuleCoeff Y ω degree x) := by
  classical
  have hcoeff_add : ∀ a b : equivariantQuantumDModuleCarrier Y ω degree,
      equivariantQuantumDModuleCoeff Y ω degree (a + b) =
        equivariantQuantumDModuleCoeff Y ω degree a +
          equivariantQuantumDModuleCoeff Y ω degree b := by
    intro a b
    funext d m
    by_cases hm : TauCeti.OddSquarefree
        (EquivariantConnection.parity (equivariantBulkOdd degree)) m
    · simp only [equivariantQuantumDModuleCoeff, Pi.add_apply, hm, ↓reduceIte]
      exact map_add _ _ _
    · simp [hm, equivariantQuantumDModuleCoeff]
  have hop_sum : ∀ (U : Finset ℤ)
      (g : ℤ → EquivariantConnection.Family (ComplexPoint Y.over)
        ↥(effectiveNumericalCurveClasses Y.structureMap) Idx),
      op (∑ w ∈ U, g w) = ∑ w ∈ U, op (g w) :=
    fun U g => map_sum (AddMonoidHom.mk' op hadd) g U
  have hcoeff_sum : ∀ (U : Finset ℤ) (g : ℤ → equivariantQuantumDModuleCarrier Y ω degree),
      equivariantQuantumDModuleCoeff Y ω degree (∑ w ∈ U, g w) =
        ∑ w ∈ U, equivariantQuantumDModuleCoeff Y ω degree (g w) :=
    fun U g => map_sum (AddMonoidHom.mk' (equivariantQuantumDModuleCoeff Y ω degree)
      hcoeff_add) g U
  obtain ⟨U, xw, hxsum, hxpiece, -⟩ :=
    gradedNovikovBulkCompletion_decomp_piece (R := ℂ)
      (GH := borelLoopIntegerGrading (ComplexPoint Y.over))
      (degM := novikovCurveDegree Y) (wt := ampleNovikovEnergy Y ω)
      (d := equivariantBulkDegree degree) x
  have hwt : ∀ B : ℝ,
      {q : ↥(effectiveNumericalCurveClasses Y.structureMap) |
        ampleNovikovEnergy Y ω q < B}.Finite := by
    intro B
    simpa [ampleNovikovEnergy] using effectiveCurveEnergy_finite Y ω B
  have hex : ∀ w : ℤ, ∃ y : equivariantQuantumDModuleCarrier Y ω degree,
      equivariantQuantumDModuleCoeff Y ω degree y =
        op (equivariantQuantumDModuleCoeff Y ω degree (xw w)) := by
    intro w
    obtain ⟨y, hy⟩ := gradedNovikovBulkCompletion_exists_of_homogeneous
      (R := ℂ) (GH := borelLoopIntegerGrading (ComplexPoint Y.over))
      (degM := novikovCurveDegree Y) (wt := ampleNovikovEnergy Y ω)
      (d := equivariantBulkDegree degree) hwt (w + shift)
      (fun d mb => op (equivariantQuantumDModuleCoeff Y ω degree (xw w)) d
        (equivariantBulkDecode degree mb))
      (fun d mb => by
        have hmem := hdeg w (equivariantQuantumDModuleCoeff Y ω degree (xw w))
          (fun d0 m0 => equivariantQuantumDModuleCoeff_mem_piece Y ω degree w
            (hxpiece w) d0 m0) d (equivariantBulkDecode degree mb)
        rw [← monomialBidegree_fst_decode degree mb] at hmem
        exact hmem)
    refine ⟨y, ?_⟩
    funext d m
    by_cases hm : TauCeti.OddSquarefree
        (EquivariantConnection.parity (equivariantBulkOdd degree)) m
    · have hy' := hy d (m.comapDomain Subtype.val Subtype.val_injective.injOn,
        m.support.subtype fun a => Odd (equivariantBulkDegree degree a))
      rw [equivariantBulkDecode_oddSquarefree degree m hm] at hy'
      simp only [equivariantQuantumDModuleCoeff]
      rw [if_pos hm]
      exact hy'
    · have h0 : ∀ z : equivariantQuantumDModuleCarrier Y ω degree,
          equivariantQuantumDModuleCoeff Y ω degree z d m = 0 := by
        intro z
        simp [equivariantQuantumDModuleCoeff, hm]
      rw [h0 y, hvan _ d m (h0 (xw w)) hm]
  choose yw hyw using hex
  have hcx := (congrArg (equivariantQuantumDModuleCoeff Y ω degree) hxsum).trans
    (hcoeff_sum U xw)
  exact ⟨∑ w ∈ U, yw w, (hcoeff_sum U yw).trans
    ((Finset.sum_congr rfl fun w _ => hyw w).trans
      ((hop_sum U _).symm.trans (congrArg op hcx.symm)))⟩



section

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ} (degree : Fin (L + 1) → ℕ)
    (φ : Fin (L + 1) → BorelCohomologyRing (ComplexPoint Y.over) ℂ)

/-- The formulas of the equivariant quantum connection on coefficient families, multiplied by `z`,
for classes `φ j` homogeneous of degree `degree j` (`φ j k = 0` for `k ≠ degree j`):
`z∇_{θ^{i,k}}`, `z∇_{z∂_z}` and `z∇_{ξQ∂_Q}`, with the equivariant quantum product given by the
equivariant Poincaré pairing and the genus-zero equivariant Gromov–Witten invariants of `Y`. The
pairing and the correlators are the only ones with these values, by
`geometricBorelFundamentalSolutionInputs_unique`. -/
def equivariantQuantumConnectionFormulas
    (_homogeneous : ∀ j k, k ≠ degree j → φ j k = 0) :
    let Fam := EquivariantConnection.Family (ComplexPoint Y.over)
      ↥(effectiveNumericalCurveClasses Y.structureMap) Idx
    (Idx → Fam → Fam) × (Fam → Fam) ×
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2 → Fam → Fam) :=
  let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  letI := effectiveCurveAntidiagonal Y.structureMap ω
  let realization := (geometricBorelFundamentalSolutionRealization Y action).2
  let pairing := realization.choose
  let correlator := realization.choose_spec.choose
  let bulkDeg := equivariantBulkDegree degree
  let bulk := fun a => equivariantBulkClass Y φ a (bulkDeg a)
  (fun a => EquivariantConnection.nablaTheta pairing bulkDeg bulk correlator a,
    EquivariantConnection.nablaZ pairing bulkDeg bulk correlator
      (TopologicalSpace.dim Y.over.left) 2 (equivariantTangentChernClass Y.over action),
    fun ξ => EquivariantConnection.nablaQ pairing bulkDeg bulk correlator ξ
      (equivariantDegreeTwoCharacter Y ξ))

/-- The output of `z∇_{θ^{i,k}}` on a coefficient family of the completion is again a coefficient
family of the completion. -/
@[blueprint "equivariant_quantum_nabla_theta_family_exists"]
theorem equivariantQuantumNablaThetaFamily_exists
    (homogeneous : ∀ j k, k ≠ degree j → φ j k = 0) (a : Idx)
    (x : equivariantQuantumDModuleCarrier Y ω degree) :
    ∃ y : equivariantQuantumDModuleCarrier Y ω degree,
      equivariantQuantumDModuleCoeff Y ω degree y =
        (equivariantQuantumConnectionFormulas Y action ω degree φ homogeneous).1 a
          (equivariantQuantumDModuleCoeff Y ω degree x) := by
  classical
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  let realization := (geometricBorelFundamentalSolutionRealization Y action).2
  let pairing := realization.choose
  let correlator := realization.choose_spec.choose
  have hinputs : GeometricBorelFundamentalSolutionInputs Y pairing correlator :=
    realization.choose_spec.choose_spec
  let bulkDeg : Idx → ℕ := equivariantBulkDegree degree
  let bulkRaw : ∀ j : Idx, (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) (bulkDeg j) : Type) :=
    fun j => equivariantBulkClass Y φ j (bulkDeg j)
  change ∃ y : equivariantQuantumDModuleCarrier Y ω degree,
    equivariantQuantumDModuleCoeff Y ω degree y =
      EquivariantConnection.nablaTheta pairing bulkDeg bulkRaw correlator a
        (equivariantQuantumDModuleCoeff Y ω degree x)
  have hlin := geometricBorelCorrelator_slot_linear Y pairing correlator hinputs
  have hcorrTheta : ∀ (d0 : ↥(effectiveNumericalCurveClasses Y.structureMap)) (n : ℕ)
      (x y : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      (rest : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ)),
      correlator d0 n ((DirectSum.of (fun t : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
          (bulkDeg a) (bulkRaw a)) :: (x + y) :: rest) =
        correlator d0 n ((DirectSum.of (fun t : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
            (bulkDeg a) (bulkRaw a)) :: x :: rest) +
          correlator d0 n ((DirectSum.of (fun t : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
            (bulkDeg a) (bulkRaw a)) :: y :: rest) := by
    intro d0 n x y rest
    simpa using hlin.1 d0 n
      [DirectSum.of (fun t : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
        (bulkDeg a) (bulkRaw a)] x y rest
  have hadd_nabla : ∀ f g : EquivariantConnection.Family (ComplexPoint Y.over)
      ↥(effectiveNumericalCurveClasses Y.structureMap) Idx,
      EquivariantConnection.nablaTheta pairing bulkDeg bulkRaw correlator a (f + g) =
        EquivariantConnection.nablaTheta pairing bulkDeg bulkRaw correlator a f +
          EquivariantConnection.nablaTheta pairing bulkDeg bulkRaw correlator a g := by
    intro f g
    exact EquivariantConnection.nablaTheta_add pairing _ _ correlator a hcorrTheta f g
  have hnabla_sum : ∀ (U : Finset ℤ)
      (g : ℤ → EquivariantConnection.Family (ComplexPoint Y.over)
        ↥(effectiveNumericalCurveClasses Y.structureMap) Idx),
      EquivariantConnection.nablaTheta pairing bulkDeg bulkRaw correlator a
          (∑ w ∈ U, g w) =
        ∑ w ∈ U, EquivariantConnection.nablaTheta pairing bulkDeg bulkRaw correlator a
          (g w) := by
    intro U g
    induction U using Finset.induction with
    | empty =>
      have hh : EquivariantConnection.nablaTheta pairing bulkDeg bulkRaw correlator a
            (0 : EquivariantConnection.Family (ComplexPoint Y.over)
              ↥(effectiveNumericalCurveClasses Y.structureMap) Idx) =
          EquivariantConnection.nablaTheta pairing bulkDeg bulkRaw correlator a 0 +
            EquivariantConnection.nablaTheta pairing bulkDeg bulkRaw correlator a 0 := by
        simpa using hadd_nabla 0 0
      have hc : EquivariantConnection.nablaTheta pairing bulkDeg bulkRaw correlator a
            0 + EquivariantConnection.nablaTheta pairing bulkDeg bulkRaw correlator a 0 =
          EquivariantConnection.nablaTheta pairing bulkDeg bulkRaw correlator a 0 + 0 := by
        rw [← hh, add_zero]
      exact add_left_cancel hc
    | insert w U hw ih =>
      rw [Finset.sum_insert hw, Finset.sum_insert hw, hadd_nabla, ih]
  obtain ⟨U, xw, hxsum, hxpiece, hxzero⟩ :=
    gradedNovikovBulkCompletion_decomp_piece (R := ℂ)
      (GH := borelLoopIntegerGrading (ComplexPoint Y.over))
      (degM := novikovCurveDegree Y) (wt := ampleNovikovEnergy Y ω)
      (d := equivariantBulkDegree degree) x
  have hwt : ∀ B : ℝ,
      {q : ↥(effectiveNumericalCurveClasses Y.structureMap) |
        ampleNovikovEnergy Y ω q < B}.Finite := by
    intro B
    simpa [ampleNovikovEnergy] using effectiveCurveEnergy_finite Y ω B
  have hex : ∀ w : ℤ,
      ∃ y : equivariantQuantumDModuleCarrier Y ω degree,
        equivariantQuantumDModuleCoeff Y ω degree y =
          EquivariantConnection.nablaTheta pairing bulkDeg bulkRaw correlator a
            (equivariantQuantumDModuleCoeff Y ω degree (xw w)) := by
    intro w
    let c : ↥(effectiveNumericalCurveClasses Y.structureMap) →
        (({a : Idx // Even (equivariantBulkDegree degree a)} →₀ ℕ) ×
          Finset {a : Idx // Odd (equivariantBulkDegree degree a)}) →
        BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ :=
      fun d mb => EquivariantConnection.nablaTheta pairing bulkDeg bulkRaw correlator a
        (equivariantQuantumDModuleCoeff Y ω degree (xw w)) d
        (equivariantBulkDecode degree mb)
    have hhom : ∀ (d : ↥(effectiveNumericalCurveClasses Y.structureMap))
        (mb : ({a : Idx // Even (equivariantBulkDegree degree a)} →₀ ℕ) ×
          Finset {a : Idx // Odd (equivariantBulkDegree degree a)}),
        c d mb ∈ borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
          ((w + (bulkDeg a : ℤ)) - novikovCurveDegree Y d -
            (CountableSuperPolynomialAlgebra.monomialBidegree
              (equivariantBulkDegree degree) mb).1) := by
      intro d mb
      have hmem := EquivariantConnection.nablaTheta_mem_borelLoopIntegerDegree (Y := Y) (ω := ω)
        (degree := degree) (φ := φ) (w := w)
        (f := equivariantQuantumDModuleCoeff Y ω degree (xw w))
        (fun d0 m0 => equivariantQuantumDModuleCoeff_mem_piece Y ω degree w
          (hxpiece w) d0 m0)
        pairing correlator hinputs a d (equivariantBulkDecode degree mb)
      have hbideg := monomialBidegree_fst_decode degree mb
      simpa [c, bulkDeg, bulkRaw, hbideg] using hmem
    obtain ⟨y, hy⟩ := gradedNovikovBulkCompletion_exists_of_homogeneous
      (R := ℂ) (GH := borelLoopIntegerGrading (ComplexPoint Y.over))
      (degM := novikovCurveDegree Y) (wt := ampleNovikovEnergy Y ω)
      (d := equivariantBulkDegree degree) hwt (w + (bulkDeg a : ℤ)) c hhom
    refine ⟨y, ?_⟩
    funext d m
    simp only [equivariantQuantumDModuleCoeff]
    by_cases hm : TauCeti.OddSquarefree
        (EquivariantConnection.parity (equivariantBulkOdd degree)) m
    · rw [if_pos hm]
      have hy' := hy d
        (m.comapDomain Subtype.val Subtype.val_injective.injOn,
          m.support.subtype fun a => Odd (equivariantBulkDegree degree a))
      have hc : c d (m.comapDomain Subtype.val Subtype.val_injective.injOn,
          m.support.subtype fun a => Odd (equivariantBulkDegree degree a)) =
          EquivariantConnection.nablaTheta pairing bulkDeg bulkRaw correlator a
            (equivariantQuantumDModuleCoeff Y ω degree (xw w)) d m := by
        simp only [c]
        rw [equivariantBulkDecode_oddSquarefree degree m hm]
      exact hy'.trans hc
    · rw [if_neg hm]
      symm
      exact (EquivariantConnection.nablaTheta_apply_eq_zero_of_not_oddSquarefree
        (Y := Y) (ω := ω) (degree := degree) (φ := φ)
        (f := equivariantQuantumDModuleCoeff Y ω degree (xw w)) (d := d) (m := m)
        (a := a) (hm := hm)) pairing correlator
  choose yw hyw using hex
  have hcoeff_add : ∀ a b : equivariantQuantumDModuleCarrier Y ω degree,
      equivariantQuantumDModuleCoeff Y ω degree (a + b) =
        equivariantQuantumDModuleCoeff Y ω degree a +
          equivariantQuantumDModuleCoeff Y ω degree b := by
    intro a b
    funext d m
    by_cases hm : TauCeti.OddSquarefree
        (EquivariantConnection.parity (equivariantBulkOdd degree)) m
    · simp only [equivariantQuantumDModuleCoeff, Pi.add_apply, hm, ↓reduceIte]
      exact map_add _ _ _
    · simp [hm, equivariantQuantumDModuleCoeff]
  have hcoeff_zero : equivariantQuantumDModuleCoeff Y ω degree 0 = 0 := by
    have h := hcoeff_add 0 0
    simp only [zero_add] at h
    have h2 : equivariantQuantumDModuleCoeff Y ω degree 0 +
        equivariantQuantumDModuleCoeff Y ω degree 0 =
        equivariantQuantumDModuleCoeff Y ω degree 0 + 0 := by
      rw [← h, add_zero]
    exact add_left_cancel h2
  have hcoeff_sum : ∀ (V : Finset ℤ)
      (g : ℤ → equivariantQuantumDModuleCarrier Y ω degree),
      equivariantQuantumDModuleCoeff Y ω degree (∑ w ∈ V, g w) =
        ∑ w ∈ V, equivariantQuantumDModuleCoeff Y ω degree (g w) := by
    intro V g
    induction V using Finset.induction with
    | empty => simpa using hcoeff_zero
    | insert w V hw ih =>
      rw [Finset.sum_insert hw, Finset.sum_insert hw, hcoeff_add, ih]
  refine ⟨∑ w ∈ U, yw w, ?_⟩
  calc
    equivariantQuantumDModuleCoeff Y ω degree (∑ w ∈ U, yw w)
        = ∑ w ∈ U, equivariantQuantumDModuleCoeff Y ω degree (yw w) := hcoeff_sum U yw
    _ = ∑ w ∈ U, EquivariantConnection.nablaTheta pairing bulkDeg bulkRaw correlator a
          (equivariantQuantumDModuleCoeff Y ω degree (xw w)) := by
        apply Finset.sum_congr rfl
        intro w hw
        exact hyw w
    _ = EquivariantConnection.nablaTheta pairing bulkDeg bulkRaw correlator a
          (∑ w ∈ U, equivariantQuantumDModuleCoeff Y ω degree (xw w)) := by
        rw [hnabla_sum U (fun w => equivariantQuantumDModuleCoeff Y ω degree (xw w))]
    _ = EquivariantConnection.nablaTheta pairing bulkDeg bulkRaw correlator a
          (equivariantQuantumDModuleCoeff Y ω degree x) := by
        have hcx : equivariantQuantumDModuleCoeff Y ω degree x =
            ∑ w ∈ U, equivariantQuantumDModuleCoeff Y ω degree (xw w) := by
          rw [hxsum]
          exact hcoeff_sum U xw
        rw [hcx]

/-- The output of `z∇_{z∂_z}` on a coefficient family of the completion is again a coefficient
family of the completion. -/
@[blueprint "equivariant_quantum_nabla_z_family_exists"]
theorem equivariantQuantumNablaZFamily_exists
    (homogeneous : ∀ j k, k ≠ degree j → φ j k = 0)
    (x : equivariantQuantumDModuleCarrier Y ω degree) :
    ∃ y : equivariantQuantumDModuleCarrier Y ω degree,
      equivariantQuantumDModuleCoeff Y ω degree y =
        (equivariantQuantumConnectionFormulas Y action ω degree φ homogeneous).2.1
          (equivariantQuantumDModuleCoeff Y ω degree x) := by
  classical
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  let realization := (geometricBorelFundamentalSolutionRealization Y action).2
  let pairing := realization.choose
  let correlator := realization.choose_spec.choose
  have hinputs : GeometricBorelFundamentalSolutionInputs Y pairing correlator :=
    realization.choose_spec.choose_spec
  let c1 : (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2 : Type) :=
    equivariantTangentChernClass Y.over action
  let dimZ : ℕ := TopologicalSpace.dim Y.over.left
  let bulkDeg : Idx → ℕ := equivariantBulkDegree degree
  let bulkRaw : ∀ j : Idx, (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) (bulkDeg j) : Type) :=
    fun j => equivariantBulkClass Y φ j (bulkDeg j)
  change ∃ y : equivariantQuantumDModuleCarrier Y ω degree,
    equivariantQuantumDModuleCoeff Y ω degree y =
      EquivariantConnection.nablaZ pairing bulkDeg bulkRaw correlator dimZ 2 c1
        (equivariantQuantumDModuleCoeff Y ω degree x)
  have hlin := geometricBorelCorrelator_slot_linear Y pairing correlator hinputs
  have hcorrZ : ∀ (d0 : ↥(effectiveNumericalCurveClasses Y.structureMap)) (n : ℕ)
      (a b : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      (rest : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ)),
      correlator d0 n (DirectSum.of (fun t : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type)) 2 c1 ::
          (a + b) :: rest) =
        correlator d0 n ((DirectSum.of (fun t : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type)) 2 c1) ::
            a :: rest) +
          correlator d0 n ((DirectSum.of (fun t : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type)) 2 c1) ::
            b :: rest) := by
    intro d0 n a b rest
    simpa using hlin.1 d0 n
      [DirectSum.of (fun t : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type)) 2 c1]
      a b rest
  have hcorrBulk : ∀ (j : Idx)
      (d0 : ↥(effectiveNumericalCurveClasses Y.structureMap)) (n : ℕ)
      (a b : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      (rest : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ)),
      correlator d0 n ((DirectSum.of (fun t : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
            (bulkDeg j) (bulkRaw j)) :: (a + b) :: rest) =
        correlator d0 n ((DirectSum.of (fun t : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
            (bulkDeg j) (bulkRaw j)) :: a :: rest) +
          correlator d0 n ((DirectSum.of (fun t : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
            (bulkDeg j) (bulkRaw j)) :: b :: rest) := by
    intro j d0 n a b rest
    simpa using hlin.1 d0 n
      [DirectSum.of (fun t : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
        (bulkDeg j) (bulkRaw j)] a b rest
  have hadd_nabla : ∀ f g : EquivariantConnection.Family (ComplexPoint Y.over)
      ↥(effectiveNumericalCurveClasses Y.structureMap) Idx,
      EquivariantConnection.nablaZ pairing bulkDeg bulkRaw correlator dimZ 2 c1 (f + g) =
        EquivariantConnection.nablaZ pairing bulkDeg bulkRaw correlator dimZ 2 c1 f +
          EquivariantConnection.nablaZ pairing bulkDeg bulkRaw correlator dimZ 2 c1 g := by
    intro f g
    exact EquivariantConnection.nablaZ_add pairing bulkDeg bulkRaw correlator
      dimZ 2 c1 hcorrZ hcorrBulk f g
  have hnabla_sum : ∀ (U : Finset ℤ)
      (g : ℤ → EquivariantConnection.Family (ComplexPoint Y.over)
        ↥(effectiveNumericalCurveClasses Y.structureMap) Idx),
      EquivariantConnection.nablaZ pairing bulkDeg bulkRaw correlator dimZ 2 c1
          (∑ w ∈ U, g w) =
        ∑ w ∈ U, EquivariantConnection.nablaZ pairing bulkDeg bulkRaw correlator dimZ 2 c1
          (g w) := by
    intro U g
    induction U using Finset.induction with
    | empty =>
      have hh : EquivariantConnection.nablaZ pairing bulkDeg bulkRaw correlator dimZ 2 c1
            (0 : EquivariantConnection.Family (ComplexPoint Y.over)
              ↥(effectiveNumericalCurveClasses Y.structureMap) Idx) =
          EquivariantConnection.nablaZ pairing bulkDeg bulkRaw correlator dimZ 2 c1 0 +
            EquivariantConnection.nablaZ pairing bulkDeg bulkRaw correlator dimZ 2 c1 0 := by
        simpa using hadd_nabla 0 0
      have hc : EquivariantConnection.nablaZ pairing bulkDeg bulkRaw correlator dimZ 2 c1
            0 + EquivariantConnection.nablaZ pairing bulkDeg bulkRaw correlator dimZ 2 c1 0 =
          EquivariantConnection.nablaZ pairing bulkDeg bulkRaw correlator dimZ 2 c1 0 + 0 := by
        rw [← hh, add_zero]
      exact add_left_cancel hc
    | insert w U hw ih =>
      rw [Finset.sum_insert hw, Finset.sum_insert hw, hadd_nabla, ih]
  obtain ⟨U, xw, hxsum, hxpiece, hxzero⟩ :=
    gradedNovikovBulkCompletion_decomp_piece (R := ℂ)
      (GH := borelLoopIntegerGrading (ComplexPoint Y.over))
      (degM := novikovCurveDegree Y) (wt := ampleNovikovEnergy Y ω)
      (d := equivariantBulkDegree degree) x
  have hwt : ∀ B : ℝ,
      {q : ↥(effectiveNumericalCurveClasses Y.structureMap) |
        ampleNovikovEnergy Y ω q < B}.Finite := by
    intro B
    have h := (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite
      Y.structureMap ω).2 B
    simpa [ampleNovikovEnergy] using h
  have hex : ∀ w : ℤ,
      ∃ y : equivariantQuantumDModuleCarrier Y ω degree,
        equivariantQuantumDModuleCoeff Y ω degree y =
          EquivariantConnection.nablaZ pairing bulkDeg bulkRaw correlator dimZ 2 c1
            (equivariantQuantumDModuleCoeff Y ω degree (xw w)) := by
    intro w
    let c : ↥(effectiveNumericalCurveClasses Y.structureMap) →
        (({a : Idx // Even (equivariantBulkDegree degree a)} →₀ ℕ) ×
          Finset {a : Idx // Odd (equivariantBulkDegree degree a)}) →
        BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ :=
      fun d mb => EquivariantConnection.nablaZ pairing bulkDeg bulkRaw correlator dimZ 2 c1
        (equivariantQuantumDModuleCoeff Y ω degree (xw w)) d
        (equivariantBulkDecode degree mb)
    have hhom : ∀ (d : ↥(effectiveNumericalCurveClasses Y.structureMap))
        (mb : ({a : Idx // Even (equivariantBulkDegree degree a)} →₀ ℕ) ×
          Finset {a : Idx // Odd (equivariantBulkDegree degree a)}),
        c d mb ∈ borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
          ((w + 2) - novikovCurveDegree Y d -
            (CountableSuperPolynomialAlgebra.monomialBidegree
              (equivariantBulkDegree degree) mb).1) := by
      intro d mb
      have hmem := EquivariantConnection.nablaZ_mem_borelLoopIntegerDegree (Y := Y) (ω := ω)
        (degree := degree) (φ := φ) (w := w)
        (f := equivariantQuantumDModuleCoeff Y ω degree (xw w))
        (fun d0 m0 => equivariantQuantumDModuleCoeff_mem_piece Y ω degree w
          (hxpiece w) d0 m0)
        pairing correlator hinputs dimZ c1 d (equivariantBulkDecode degree mb)
      have hbideg := monomialBidegree_fst_decode degree mb
      simpa [c, bulkDeg, bulkRaw, c1, dimZ, hbideg] using hmem
    obtain ⟨y, hy⟩ := gradedNovikovBulkCompletion_exists_of_homogeneous
      (R := ℂ) (GH := borelLoopIntegerGrading (ComplexPoint Y.over))
      (degM := novikovCurveDegree Y) (wt := ampleNovikovEnergy Y ω)
      (d := equivariantBulkDegree degree) hwt (w + 2) c hhom
    refine ⟨y, ?_⟩
    funext d m
    simp only [equivariantQuantumDModuleCoeff]
    by_cases hm : TauCeti.OddSquarefree
        (EquivariantConnection.parity (equivariantBulkOdd degree)) m
    · rw [if_pos hm]
      have hy' := hy d
        (m.comapDomain Subtype.val Subtype.val_injective.injOn,
          m.support.subtype fun a => Odd (equivariantBulkDegree degree a))
      have hc : c d (m.comapDomain Subtype.val Subtype.val_injective.injOn,
          m.support.subtype fun a => Odd (equivariantBulkDegree degree a)) =
          EquivariantConnection.nablaZ pairing bulkDeg bulkRaw correlator dimZ 2 c1
            (equivariantQuantumDModuleCoeff Y ω degree (xw w)) d m := by
        simp only [c]
        rw [equivariantBulkDecode_oddSquarefree degree m hm]
      exact hy'.trans hc
    · rw [if_neg hm]
      have hf0 : equivariantQuantumDModuleCoeff Y ω degree (xw w) d m = 0 := by
        simp [equivariantQuantumDModuleCoeff, hm]
      symm
      exact (EquivariantConnection.nablaZ_apply_eq_zero_of_not_oddSquarefree (Y := Y) (ω := ω)
        (degree := degree) (φ := φ)
        (f := equivariantQuantumDModuleCoeff Y ω degree (xw w)) (d := d) (m := m)
        hf0 hm) pairing correlator dimZ c1
  choose yw hyw using hex
  have hcoeff_add : ∀ a b : equivariantQuantumDModuleCarrier Y ω degree,
      equivariantQuantumDModuleCoeff Y ω degree (a + b) =
        equivariantQuantumDModuleCoeff Y ω degree a +
          equivariantQuantumDModuleCoeff Y ω degree b := by
    intro a b
    funext d m
    by_cases hm : TauCeti.OddSquarefree
        (EquivariantConnection.parity (equivariantBulkOdd degree)) m
    · simp only [equivariantQuantumDModuleCoeff, Pi.add_apply, hm, ↓reduceIte]
      exact map_add _ _ _
    · simp [hm, equivariantQuantumDModuleCoeff]
  have hcoeff_zero : equivariantQuantumDModuleCoeff Y ω degree 0 = 0 := by
    have h := hcoeff_add 0 0
    simp only [zero_add] at h
    have h2 : equivariantQuantumDModuleCoeff Y ω degree 0 +
        equivariantQuantumDModuleCoeff Y ω degree 0 =
        equivariantQuantumDModuleCoeff Y ω degree 0 + 0 := by
      rw [← h, add_zero]
    exact add_left_cancel h2
  have hcoeff_sum : ∀ (V : Finset ℤ)
      (g : ℤ → equivariantQuantumDModuleCarrier Y ω degree),
      equivariantQuantumDModuleCoeff Y ω degree (∑ w ∈ V, g w) =
        ∑ w ∈ V, equivariantQuantumDModuleCoeff Y ω degree (g w) := by
    intro V g
    induction V using Finset.induction with
    | empty => simpa using hcoeff_zero
    | insert w V hw ih =>
      rw [Finset.sum_insert hw, Finset.sum_insert hw, hcoeff_add, ih]
  refine ⟨∑ w ∈ U, yw w, ?_⟩
  calc
    equivariantQuantumDModuleCoeff Y ω degree (∑ w ∈ U, yw w)
        = ∑ w ∈ U, equivariantQuantumDModuleCoeff Y ω degree (yw w) := hcoeff_sum U yw
    _ = ∑ w ∈ U, EquivariantConnection.nablaZ pairing bulkDeg bulkRaw correlator dimZ 2 c1
          (equivariantQuantumDModuleCoeff Y ω degree (xw w)) := by
        apply Finset.sum_congr rfl
        intro w hw
        exact hyw w
    _ = EquivariantConnection.nablaZ pairing bulkDeg bulkRaw correlator dimZ 2 c1
          (∑ w ∈ U, equivariantQuantumDModuleCoeff Y ω degree (xw w)) := by
        rw [hnabla_sum U (fun w => equivariantQuantumDModuleCoeff Y ω degree (xw w))]
    _ = EquivariantConnection.nablaZ pairing bulkDeg bulkRaw correlator dimZ 2 c1
          (equivariantQuantumDModuleCoeff Y ω degree x) := by
        have hcx : equivariantQuantumDModuleCoeff Y ω degree x =
            ∑ w ∈ U, equivariantQuantumDModuleCoeff Y ω degree (xw w) := by
          rw [hxsum]
          exact hcoeff_sum U xw
        rw [hcx]

/-- The output of `z∇_{ξQ∂_Q}` on a coefficient family of the completion is again a coefficient
family of the completion. -/
@[blueprint "equivariant_quantum_nabla_q_family_exists"]
theorem equivariantQuantumNablaQFamily_exists
    (homogeneous : ∀ j k, k ≠ degree j → φ j k = 0)
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2)
    (x : equivariantQuantumDModuleCarrier Y ω degree) :
    ∃ y : equivariantQuantumDModuleCarrier Y ω degree,
      equivariantQuantumDModuleCoeff Y ω degree y =
        (equivariantQuantumConnectionFormulas Y action ω degree φ homogeneous).2.2 ξ
          (equivariantQuantumDModuleCoeff Y ω degree x) := by
  classical
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  let realization := (geometricBorelFundamentalSolutionRealization Y action).2
  let pairing := realization.choose
  let correlator := realization.choose_spec.choose
  have hinputs : GeometricBorelFundamentalSolutionInputs Y pairing correlator :=
    realization.choose_spec.choose_spec
  have hlin := geometricBorelCorrelator_slot_linear Y pairing correlator hinputs
  change ∃ y : equivariantQuantumDModuleCarrier Y ω degree,
    equivariantQuantumDModuleCoeff Y ω degree y =
      EquivariantConnection.nablaQ pairing (equivariantBulkDegree degree)
        (fun j => equivariantBulkClass Y φ j (equivariantBulkDegree degree j)) correlator ξ
        (equivariantDegreeTwoCharacter Y ξ) (equivariantQuantumDModuleCoeff Y ω degree x)
  refine equivariantQuantumDModuleCoeff_exists_of_additive_homogeneous Y ω degree 2
    (EquivariantConnection.nablaQ pairing (equivariantBulkDegree degree)
      (fun j => equivariantBulkClass Y φ j (equivariantBulkDegree degree j)) correlator ξ
      (equivariantDegreeTwoCharacter Y ξ)) ?_ ?_ ?_ x
  · intro f g
    exact EquivariantConnection.nablaQ_add pairing _ _ correlator ξ _
      (fun d n a b rest => hlin.1 d n [_] a b rest) f g
  · intro w f hf d m
    exact EquivariantConnection.nablaQ_mem_borelLoopIntegerDegree Y ω degree φ w f hf
      pairing correlator hinputs ξ (equivariantDegreeTwoCharacter Y ξ) d m
  · intro f d m hf hm
    exact EquivariantConnection.nablaQ_apply_eq_zero_of_not_oddSquarefree Y ω degree φ f d m
      hf hm pairing correlator ξ (equivariantDegreeTwoCharacter Y ξ)

/-- Each of the three connection formulas on coefficient families preserves addition and
`ℂ`-scalar multiplication. -/
@[blueprint "equivariant_quantum_formulas_linear"]
theorem equivariantQuantumFormulas_linear
    (homogeneous : ∀ j k, k ≠ degree j → φ j k = 0) :
    let formulas := equivariantQuantumConnectionFormulas Y action ω degree φ homogeneous
    (∀ a f g, formulas.1 a (f + g) = formulas.1 a f + formulas.1 a g) ∧
    (∀ a (c : ℂ) f, formulas.1 a (c • f) = c • formulas.1 a f) ∧
    (∀ f g, formulas.2.1 (f + g) = formulas.2.1 f + formulas.2.1 g) ∧
    (∀ (c : ℂ) f, formulas.2.1 (c • f) = c • formulas.2.1 f) ∧
    (∀ ξ f g, formulas.2.2 ξ (f + g) = formulas.2.2 ξ f + formulas.2.2 ξ g) ∧
    ∀ ξ (c : ℂ) f, formulas.2.2 ξ (c • f) = c • formulas.2.2 ξ f := by
  classical
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  letI := effectiveCurveAntidiagonal Y.structureMap ω
  set realization := (geometricBorelFundamentalSolutionRealization Y action).2 with hreal
  set pairing := realization.choose with hpair
  set correlator := realization.choose_spec.choose with hcorrdef
  have hinputs : GeometricBorelFundamentalSolutionInputs Y pairing correlator :=
    realization.choose_spec.choose_spec
  obtain ⟨hadd_corr, hsmul_corr⟩ :=
    geometricBorelCorrelator_slot_linear Y pairing correlator hinputs
  have hC : ∀ (lam : ℂ) (x : BorelCohomologyRing (ComplexPoint Y.over) ℂ),
      (Polynomial.C lam) • x = lam • x := by
    intro lam x
    show (Polynomial.aeval (borelLambda (ComplexPoint Y.over) ℂ) (Polynomial.C lam)) • x = lam • x
    rw [Polynomial.aeval_C, smul_eq_mul, Algebra.smul_def]
  have haddI : ∀ (β : ↥(effectiveNumericalCurveClasses Y.structureMap)) (n : ℕ)
      (pre : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
      (x y : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      (rest : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ)),
      correlator β n (pre ++ (x + y) :: rest) =
        correlator β n (pre ++ x :: rest) + correlator β n (pre ++ y :: rest) :=
    fun β n pre x y rest => hadd_corr β n pre x y rest
  have hsmulI : ∀ (β : ↥(effectiveNumericalCurveClasses Y.structureMap)) (n : ℕ)
      (pre : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ)) (q : Polynomial ℂ)
      (x : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      (rest : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ)),
      correlator β n (pre ++ (q • x) :: rest) =
        q • correlator β n (pre ++ x :: rest) :=
    fun β n pre q x rest => hsmul_corr β n pre q x rest
  have hzeroI : ∀ (β : ↥(effectiveNumericalCurveClasses Y.structureMap)) (n : ℕ)
      (pre : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
      (rest : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ)),
      correlator β n (pre ++ (0 : BorelCohomologyRing (ComplexPoint Y.over) ℂ) ::
        rest) = 0 := by
    intro β n pre rest
    have h := haddI β n pre 0 0 rest
    simp only [add_zero] at h
    exact add_eq_left.mp h.symm
  have hCpoly : ∀ (lam : ℂ) (P : Polynomial (BorelCohomologyRing (ComplexPoint Y.over) ℂ)),
      (Polynomial.C lam) • P = lam • P := by
    intro lam P
    apply Polynomial.ext
    intro n
    simp only [Polynomial.coeff_smul]
    exact hC lam _
  have hCfam : ∀ (lam : ℂ) (f : EquivariantConnection.Family (ComplexPoint Y.over)
      ↥(effectiveNumericalCurveClasses Y.structureMap) Idx), lam • f = (Polynomial.C lam) • f := by
    intro lam f
    funext d m
    simp only [Pi.smul_apply]
    apply Polynomial.ext
    intro n
    simp only [Polynomial.coeff_smul]
    exact (hC lam _).symm
  have hparC : ∀ (lam : ℂ) (k : ℕ)
      (x : (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) k : Type)) (j : ℕ),
      ((Polynomial.C lam) • DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
        k x) j ≠ 0 → (Odd j ↔ Odd k) := by
    intro lam k x j hj
    have hof : (Polynomial.C lam) • DirectSum.of
          (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
          k x =
        DirectSum.of
          (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
          k (lam • x) := by
      rw [hC]
      ext i
      rw [DFinsupp.smul_apply]
      by_cases hi : i = k
      · subst hi
        simp
      · rw [DirectSum.of_eq_of_ne k i _ hi, DirectSum.of_eq_of_ne k i _ hi, smul_zero]
    rw [hof] at hj
    by_cases hjk : j = k
    · subst hjk
      exact Iff.rfl
    · exfalso
      exact hj (DirectSum.of_eq_of_ne k j _ hjk)
  have hgradC : ∀ (lam : ℂ) (x : BorelCohomologyRing (ComplexPoint Y.over) ℂ),
      EquivariantConnection.gradedDegreeOperator (TopologicalSpace.dim Y.over.left)
          ((Polynomial.C lam) • x) =
        (Polynomial.C lam) • EquivariantConnection.gradedDegreeOperator
          (TopologicalSpace.dim Y.over.left) x := by
    intro lam x
    rw [hC, hC, map_smul]
  have hderivC : ∀ (lam : ℂ) (P : Polynomial (BorelCohomologyRing (ComplexPoint Y.over) ℂ)),
      Polynomial.derivative ((Polynomial.C lam) • P) =
        (Polynomial.C lam) • Polynomial.derivative P := by
    intro lam P
    rw [hCpoly, hCpoly]
    exact Polynomial.derivative_smul lam P
  have hcommCC : ∀ (lam c : ℂ) (x : BorelCohomologyRing (ComplexPoint Y.over) ℂ),
      c • ((Polynomial.C lam) • x) = (Polynomial.C lam) • (c • x) := by
    intro lam c x
    rw [hC, hC, ← mul_smul, ← mul_smul, mul_comm c lam]
  refine ⟨fun a f g => ?_, fun a c f => ?_, fun f g => ?_, fun c f => ?_,
    fun ξ f g => ?_, fun ξ c f => ?_⟩
  · show EquivariantConnection.nablaTheta pairing (equivariantBulkDegree degree)
        (fun a => equivariantBulkClass Y φ a (equivariantBulkDegree degree a)) correlator a
        (f + g) =
      EquivariantConnection.nablaTheta pairing (equivariantBulkDegree degree)
          (fun a => equivariantBulkClass Y φ a (equivariantBulkDegree degree a)) correlator a f +
        EquivariantConnection.nablaTheta pairing (equivariantBulkDegree degree)
          (fun a => equivariantBulkClass Y φ a (equivariantBulkDegree degree a)) correlator a g
    exact EquivariantConnection.nablaTheta_add pairing _ _ correlator a
      (fun d n x y rest => haddI d n [_] x y rest) f g
  · show EquivariantConnection.nablaTheta pairing (equivariantBulkDegree degree)
        (fun a => equivariantBulkClass Y φ a (equivariantBulkDegree degree a)) correlator a
        (c • f) =
      c • EquivariantConnection.nablaTheta pairing (equivariantBulkDegree degree)
        (fun a => equivariantBulkClass Y φ a (equivariantBulkDegree degree a)) correlator a f
    simp only [hCfam]
    exact EquivariantConnection.nablaTheta_smul pairing _ _ correlator a (Polynomial.C c)
      (fun d n x y rest => haddI d n [_] x y rest)
      (fun d n x rest => hsmulI d n [_] (Polynomial.C c) x rest)
      (fun d n rest => hzeroI d n [_] rest) (hparC c) f
  · show EquivariantConnection.nablaZ pairing (equivariantBulkDegree degree)
        (fun a => equivariantBulkClass Y φ a (equivariantBulkDegree degree a)) correlator
        (TopologicalSpace.dim Y.over.left) 2 (equivariantTangentChernClass Y.over action)
        (f + g) =
      EquivariantConnection.nablaZ pairing (equivariantBulkDegree degree)
          (fun a => equivariantBulkClass Y φ a (equivariantBulkDegree degree a)) correlator
          (TopologicalSpace.dim Y.over.left) 2 (equivariantTangentChernClass Y.over action) f +
        EquivariantConnection.nablaZ pairing (equivariantBulkDegree degree)
          (fun a => equivariantBulkClass Y φ a (equivariantBulkDegree degree a)) correlator
          (TopologicalSpace.dim Y.over.left) 2 (equivariantTangentChernClass Y.over action) g
    exact EquivariantConnection.nablaZ_add pairing _ _ correlator _ 2 _
      (fun d n x y rest => haddI d n [_] x y rest)
      (fun j d n x y rest => haddI d n [_] x y rest) f g
  · show EquivariantConnection.nablaZ pairing (equivariantBulkDegree degree)
        (fun a => equivariantBulkClass Y φ a (equivariantBulkDegree degree a)) correlator
        (TopologicalSpace.dim Y.over.left) 2 (equivariantTangentChernClass Y.over action)
        (c • f) =
      c • EquivariantConnection.nablaZ pairing (equivariantBulkDegree degree)
        (fun a => equivariantBulkClass Y φ a (equivariantBulkDegree degree a)) correlator
        (TopologicalSpace.dim Y.over.left) 2 (equivariantTangentChernClass Y.over action) f
    simp only [hCfam]
    exact EquivariantConnection.nablaZ_smul pairing _ _ correlator _ 2 _
      (Polynomial.C c)
      (fun d n x y rest => haddI d n [_] x y rest)
      (fun d n x rest => hsmulI d n [_] (Polynomial.C c) x rest)
      (fun d n rest => hzeroI d n [_] rest) (hparC c)
      (fun j d n x y rest => haddI d n [_] x y rest)
      (fun j d n x rest => hsmulI d n [_] (Polynomial.C c) x rest)
      (fun j d n rest => hzeroI d n [_] rest) (fun _ => hparC c)
      (hcommCC c) (hgradC c) (hderivC c) f
  · show EquivariantConnection.nablaQ pairing (equivariantBulkDegree degree)
        (fun a => equivariantBulkClass Y φ a (equivariantBulkDegree degree a)) correlator ξ
        (equivariantDegreeTwoCharacter Y ξ) (f + g) =
      EquivariantConnection.nablaQ pairing (equivariantBulkDegree degree)
          (fun a => equivariantBulkClass Y φ a (equivariantBulkDegree degree a)) correlator ξ
          (equivariantDegreeTwoCharacter Y ξ) f +
        EquivariantConnection.nablaQ pairing (equivariantBulkDegree degree)
          (fun a => equivariantBulkClass Y φ a (equivariantBulkDegree degree a)) correlator ξ
          (equivariantDegreeTwoCharacter Y ξ) g
    exact EquivariantConnection.nablaQ_add pairing _ _ correlator ξ _
      (fun d n x y rest => haddI d n [_] x y rest) f g
  · show EquivariantConnection.nablaQ pairing (equivariantBulkDegree degree)
        (fun a => equivariantBulkClass Y φ a (equivariantBulkDegree degree a)) correlator ξ
        (equivariantDegreeTwoCharacter Y ξ) (c • f) =
      c • EquivariantConnection.nablaQ pairing (equivariantBulkDegree degree)
        (fun a => equivariantBulkClass Y φ a (equivariantBulkDegree degree a)) correlator ξ
        (equivariantDegreeTwoCharacter Y ξ) f
    simp only [hCfam]
    exact EquivariantConnection.nablaQ_smul pairing _ _ correlator ξ _
      (Polynomial.C c)
      (fun d n x y rest => haddI d n [_] x y rest)
      (fun d n x rest => hsmulI d n [_] (Polynomial.C c) x rest)
      (fun d n rest => hzeroI d n [_] rest) (hparC c) (hcommCC c) f

/-- For a homogeneous basis of `H_T^*(Y)` over `H_T^*(pt)`, each connection operator multiplied by
`z` is a unique endomorphism of `H_T^*(Y)[z][[Q, θ]]`. -/
@[blueprint "equivariant_quantum_connection_exists_unique"]
theorem equivariantQuantumConnection_existsUnique
    (_basis : letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      ∃ b : Module.Basis (Fin (L + 1)) (Polynomial ℂ)
        (BorelCohomologyRing (ComplexPoint Y.over) ℂ), ⇑b = φ)
    (_homogeneous : ∀ j k, k ≠ degree j → φ j k = 0) :
    let M₀ := equivariantQuantumDModuleCarrier Y ω degree
    let coeff := equivariantQuantumDModuleCoeff Y ω degree
    let formulas := equivariantQuantumConnectionFormulas Y action ω degree φ _homogeneous
    (∀ a, ∃! op : M₀ →ₗ[ℂ] M₀, ∀ x, coeff (op x) = formulas.1 a (coeff x)) ∧
    (∃! op : M₀ →ₗ[ℂ] M₀, ∀ x, coeff (op x) = formulas.2.1 (coeff x)) ∧
    ∀ ξ, ∃! op : M₀ →ₗ[ℂ] M₀, ∀ x, coeff (op x) = formulas.2.2 ξ (coeff x) := by
  classical
  have hinj := equivariantQuantumDModuleCoeff_injective Y ω degree
  have hadd : ∀ x y : equivariantQuantumDModuleCarrier Y ω degree,
      equivariantQuantumDModuleCoeff Y ω degree (x + y) =
        equivariantQuantumDModuleCoeff Y ω degree x +
          equivariantQuantumDModuleCoeff Y ω degree y := by
    intro x y
    funext d m
    by_cases hm : TauCeti.OddSquarefree
        (EquivariantConnection.parity (equivariantBulkOdd degree)) m
    · simp only [equivariantQuantumDModuleCoeff, Pi.add_apply, hm, ↓reduceIte]
      exact map_add _ _ _
    · simp [hm, equivariantQuantumDModuleCoeff]
  have hsmul : ∀ (c : ℂ) (x : equivariantQuantumDModuleCarrier Y ω degree),
      equivariantQuantumDModuleCoeff Y ω degree (c • x) =
        c • equivariantQuantumDModuleCoeff Y ω degree x := by
    intro c x
    funext d m
    by_cases hm : TauCeti.OddSquarefree
        (EquivariantConnection.parity (equivariantBulkOdd degree)) m
    · simp only [equivariantQuantumDModuleCoeff, Pi.smul_apply, hm, ↓reduceIte]
      exact map_smul _ _ _
    · simp [hm, equivariantQuantumDModuleCoeff]
  have key : ∀ F : EquivariantConnection.Family (ComplexPoint Y.over)
        ↥(effectiveNumericalCurveClasses Y.structureMap) Idx →
        EquivariantConnection.Family (ComplexPoint Y.over)
          ↥(effectiveNumericalCurveClasses Y.structureMap) Idx,
      (∀ x, ∃ y, equivariantQuantumDModuleCoeff Y ω degree y =
        F (equivariantQuantumDModuleCoeff Y ω degree x)) →
      (∀ f g, F (f + g) = F f + F g) → (∀ (c : ℂ) f, F (c • f) = c • F f) →
      ∃! op : equivariantQuantumDModuleCarrier Y ω degree →ₗ[ℂ]
          equivariantQuantumDModuleCarrier Y ω degree,
        ∀ x, equivariantQuantumDModuleCoeff Y ω degree (op x) =
          F (equivariantQuantumDModuleCoeff Y ω degree x) := by
    intro F hex hFadd hFsmul
    choose f hf using hex
    refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, hf, ?_⟩
    · intro x y
      apply hinj
      rw [hf, hadd, hFadd, ← hf, ← hf, ← hadd]
    · intro c x
      apply hinj
      rw [hf, hsmul, hFsmul, ← hf, ← hsmul]
      simp
    · intro op' hop'
      ext x
      apply hinj
      show equivariantQuantumDModuleCoeff Y ω degree (op' x) =
        equivariantQuantumDModuleCoeff Y ω degree (f x)
      rw [hop', hf]
  obtain ⟨hadd1, hsmul1, hadd2, hsmul2, haddQ, hsmulQ⟩ :=
    equivariantQuantumFormulas_linear Y action ω degree φ _homogeneous
  refine ⟨fun a => key _
      (fun x => equivariantQuantumNablaThetaFamily_exists Y action ω degree φ
        _homogeneous a x)
      (fun f g => hadd1 a f g) (fun c f => hsmul1 a c f),
    key _ (fun x => equivariantQuantumNablaZFamily_exists Y action ω degree φ
        _homogeneous x)
      hadd2 hsmul2,
    fun ξ => key _
      (fun x => equivariantQuantumNablaQFamily_exists Y action ω degree φ
        _homogeneous ξ x)
      (fun f g => haddQ ξ f g) (fun c f => hsmulQ ξ c f)⟩

open scoped Classical in
/-- The pairing `P_Y(f, g) = (f(-z), g(z))_Y^T` of the equivariant quantum D-module, as a
coefficient family valued in `H_T^*(pt)[z][[Q, θ]]`: the coefficient at `Q^d θ^m` is the sum over
the decompositions `d = e₁ + e₂` and `m = p₁ + p₂` of the sign of sorting `θ^{p₁} θ^{p₂}`, times
on each homogeneous component `a` of the first coefficient the Koszul sign `(-1)^(|a| |p₂|)` for
moving `θ^{p₂}` left past `a` (bulk monomials are written on the left of coefficients, and odd
bulk coordinates anticommute with odd cohomology classes), times the equivariant Poincaré pairing
of the `z`-negated first coefficient with the second. Here `|a|` is the parity of the
cohomological degree of `a` and `|p₂|` is the parity of the second bulk monomial. The sign
of `z` is in the first input only, so for `Y = pt` with `φ₀ = 1` one has `P_Y(z, 1) = -z` at the
constant Novikov and bulk monomial. It is zero at bulk monomials with a repeated odd coordinate. -/
@[no_expose]
def equivariantQuantumPairing (x y : equivariantQuantumDModuleCarrier Y ω degree) :
    ↥(effectiveNumericalCurveClasses Y.structureMap) → (Idx →₀ ℕ) →
      BorelLoopCohomologyRing PUnit.{1} ℂ :=
  letI := effectiveCurveAntidiagonal Y.structureMap ω
  let target := equivariantTargetPoincarePairing Y action
  let loopPair : ℕ → BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ →
      BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ →
      BorelLoopCohomologyRing PUnit.{1} ℂ := fun t f g =>
    f.sum fun i a => g.sum fun j b =>
      Polynomial.monomial (i + j) (((-1 : ℂ) ^ i) • ∑ k ∈ a.support,
        ((-1 : ℂ) ^ (if Odd k ∧ Odd t then 1 else 0)) •
          target (DirectSum.of _ k (a k)) b)
  let coeff := equivariantQuantumDModuleCoeff Y ω degree
  fun d m =>
    if TauCeti.OddSquarefree (EquivariantConnection.parity (equivariantBulkOdd degree)) m then
      ∑ e ∈ Finset.antidiagonal d, ∑ p ∈ Finset.antidiagonal m,
        EquivariantConnection.mergeSign (equivariantBulkOdd degree) p.1 p.2 •
          loopPair
            (TauCeti.oddDegree (EquivariantConnection.parity (equivariantBulkOdd degree)) p.2)
            (coeff x e.1 p.1) (coeff y e.2 p.2)
    else 0

/-- The genus-zero `T`-equivariant quantum D-module `QDM_T(Y) = H_T^*(Y)[z][[Q, θ]]` of a smooth
projective variety with an algebraic torus action: its carrier, the operators
`z∇_{θ^{i,k}}`, `z∇_{z∂_z}` and `z∇_{ξQ∂_Q}`, and the pairing `P_Y`. An operator of the quantum
connection has values in `z⁻¹ QDM_T(Y)`; it is recorded after multiplication by `z`. Coefficients
are `ℂ`, as in Iritani, Section 2.4, for a complex variety with Borel cohomology over `ℂ`; no
other coefficient ring is claimed. -/
@[blueprint "equivariant_quantum_d_module"]
def equivariantQuantumDModule
    (basis : letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      ∃ b : Module.Basis (Fin (L + 1)) (Polynomial ℂ)
        (BorelCohomologyRing (ComplexPoint Y.over) ℂ), ⇑b = φ)
    (homogeneous : ∀ j k, k ≠ degree j → φ j k = 0) :
    Σ M₀ : ModuleCat ℂ, ({a : ℕ // 0 < a} → M₀ →ₗ[ℂ] M₀) × (M₀ →ₗ[ℂ] M₀) ×
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2 → M₀ →ₗ[ℂ] M₀) ×
      (M₀ → M₀ → ↥(effectiveNumericalCurveClasses Y.structureMap) → (Idx →₀ ℕ) →
        BorelLoopCohomologyRing PUnit.{1} ℂ) :=
  let h := equivariantQuantumConnection_existsUnique Y action ω degree φ basis homogeneous
  ⟨equivariantQuantumDModuleCarrier Y ω degree, fun a => (h.1 a).choose, h.2.1.choose,
    fun ξ => (h.2.2 ξ).choose,
    fun x y => equivariantQuantumPairing Y action ω degree x y⟩

end

end HodgeAtoms

