module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients.api
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkDegree
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelLoopCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.integral_degree
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.homogeneity_apply
import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.RingTheory.MvPolynomial

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open scoped MonObj TensorProduct

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Idx" => {a : ℕ // 0 < a}

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
      ∀ (g : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    {L : ℕ} (degree : Fin (L + 1) → ℕ)
    (φ : Fin (L + 1) → BorelCohomologyRing (ComplexPoint Y.over) ℂ)

/-- The total bulk weight of a monomial: `Σ_j m_j * (2 - deg φ_j)`, the first
coordinate of the bidegree of the monomial in the super polynomial bulk algebra. -/
def equivariantBulkMonomialWeight {L : ℕ} (degree : Fin (L + 1) → ℕ) (m : Idx →₀ ℕ) : ℤ :=
  m.sum fun j n => (n : ℤ) * (2 - (equivariantBulkDegree degree j : ℤ))

/-- The weight of the zero monomial is zero. -/
theorem equivariantBulkMonomialWeight_zero {L : ℕ} (degree : Fin (L + 1) → ℕ) :
    equivariantBulkMonomialWeight degree (0 : Idx →₀ ℕ) = 0 := by
  simp [equivariantBulkMonomialWeight]

/-- The weight is additive in the exponent vector. -/
theorem equivariantBulkMonomialWeight_add {L : ℕ} (degree : Fin (L + 1) → ℕ)
    (m n : Idx →₀ ℕ) :
    equivariantBulkMonomialWeight degree (m + n) =
      equivariantBulkMonomialWeight degree m + equivariantBulkMonomialWeight degree n := by
  classical
  unfold equivariantBulkMonomialWeight
  rw [Finsupp.sum_add_index']
  · intro j
    simp
  · intro j b₁ b₂
    push_cast
    ring

/-- The weight of a single bulk coordinate with exponent `v` is `v * (2 - deg φ_j)`. -/
theorem equivariantBulkMonomialWeight_single {L : ℕ} (degree : Fin (L + 1) → ℕ) (j : Idx)
    (v : ℕ) :
    equivariantBulkMonomialWeight degree (Finsupp.single j v) =
      (v : ℤ) * (2 - (equivariantBulkDegree degree j : ℤ)) := by
  classical
  unfold equivariantBulkMonomialWeight
  rw [Finsupp.sum_single_index]
  · simp

/-- Splitting off a single bulk coordinate lowers the weight by `2 - deg φ_j`. -/
theorem equivariantBulkMonomialWeight_sub_single {L : ℕ} (degree : Fin (L + 1) → ℕ)
    (m : Idx →₀ ℕ) (j : Idx) (hm : m j ≠ 0) :
    equivariantBulkMonomialWeight degree (m - Finsupp.single j 1) =
      equivariantBulkMonomialWeight degree m - (2 - (equivariantBulkDegree degree j : ℤ)) := by
  have h := equivariantBulkMonomialWeight_add degree (m - Finsupp.single j 1)
    (Finsupp.single j 1)
  rw [Finsupp.sub_add_single_one_cancel hm, equivariantBulkMonomialWeight_single degree j 1] at h
  omega

/-- The total weight of a finite sum of single bulk coordinates. -/
theorem equivariantBulkMonomialWeight_sum_single_subtype {L : ℕ} (degree : Fin (L + 1) → ℕ)
    {S : Type} (toIdx : S → Idx) {s : Finset S} {g : S → ℕ} :
    equivariantBulkMonomialWeight degree (∑ b ∈ s, Finsupp.single (toIdx b) (g b)) =
      ∑ b ∈ s, (g b : ℤ) * (2 - (equivariantBulkDegree degree (toIdx b) : ℤ)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [equivariantBulkMonomialWeight]
  | insert b s hbs ih =>
    rw [Finset.sum_insert hbs, equivariantBulkMonomialWeight_add, ih, Finset.sum_insert hbs,
      equivariantBulkMonomialWeight_single degree (toIdx b) (g b)]

/-- The encoding of a bulk monomial as an ordered pair of even exponents and an odd
support, as in the graded Novikov and bulk completion. -/
def equivariantBulkEncode {L : ℕ} (degree : Fin (L + 1) → ℕ) (m : Idx →₀ ℕ) :
    ({a : Idx // Even (equivariantBulkDegree degree a)} →₀ ℕ) ×
      Finset {a : Idx // Odd (equivariantBulkDegree degree a)} :=
  (m.comapDomain Subtype.val Subtype.val_injective.injOn,
    m.support.subtype fun a => Odd (equivariantBulkDegree degree a))

/-- The decoding of an ordered pair of even exponents and an odd support to a monomial. -/
def equivariantBulkDecode {L : ℕ} (degree : Fin (L + 1) → ℕ)
    (mb : ({a : Idx // Even (equivariantBulkDegree degree a)} →₀ ℕ) ×
      Finset {a : Idx // Odd (equivariantBulkDegree degree a)}) : Idx →₀ ℕ :=
  (∑ b ∈ mb.1.support, Finsupp.single (b : Idx) (mb.1 b)) +
    ∑ b ∈ mb.2, Finsupp.single (b : Idx) 1

/-- The odd part of a monomial is marked odd when the odd support contains the index. -/
theorem equivariantBulkDecode_apply {L : ℕ} (degree : Fin (L + 1) → ℕ)
    (mb : ({a : Idx // Even (equivariantBulkDegree degree a)} →₀ ℕ) ×
      Finset {a : Idx // Odd (equivariantBulkDegree degree a)}) (a : Idx) :
    equivariantBulkDecode degree mb a =
      (if h : Even (equivariantBulkDegree degree a) then mb.1 ⟨a, h⟩ else 0) +
        (if h : Odd (equivariantBulkDegree degree a) then
          (if ⟨a, h⟩ ∈ mb.2 then 1 else 0) else 0) := by
  classical
  unfold equivariantBulkDecode
  rw [Finsupp.add_apply]
  congr 1
  · have h1 : (∑ b ∈ mb.1.support, Finsupp.single (b : Idx) (mb.1 b)) a =
        if h : Even (equivariantBulkDegree degree a) then mb.1 ⟨a, h⟩ else 0 := by
      rw [Finset.sum_apply']
      by_cases ha : Even (equivariantBulkDegree degree a)
      · rw [dif_pos ha]
        have hne : ∀ b ∈ mb.1.support, b ≠ (⟨a, ha⟩ :
            {a : Idx // Even (equivariantBulkDegree degree a)}) →
            (Finsupp.single (b : Idx) (mb.1 b)) a = 0 := by
          intro b _ hbne
          by_cases hba : (b : Idx) = a
          · exact absurd (Subtype.ext hba) hbne
          · simp [Finsupp.single_apply, hba]
        by_cases hb : (⟨a, ha⟩ :
            {a : Idx // Even (equivariantBulkDegree degree a)}) ∈ mb.1.support
        · rw [Finset.sum_eq_single_of_mem _ hb hne]
          simp [Finsupp.single_apply]
        · rw [Finsupp.notMem_support_iff.mp hb]
          apply Finset.sum_eq_zero
          intro b hbmem
          by_cases hba : (b : Idx) = a
          · exfalso
            apply hb
            have : b = (⟨a, ha⟩ : {a : Idx // Even (equivariantBulkDegree degree a)}) :=
              Subtype.ext hba
            rw [this] at hbmem
            exact hbmem
          · simp [Finsupp.single_apply, hba]
      · rw [dif_neg ha]
        apply Finset.sum_eq_zero
        intro b _
        by_cases hba : (b : Idx) = a
        · exfalso
          apply ha
          rw [← hba]
          exact b.2
        · simp [Finsupp.single_apply, hba]
    exact h1
  · have h2 : (∑ b ∈ mb.2, Finsupp.single (b : Idx) 1) a =
        if h : Odd (equivariantBulkDegree degree a) then
          (if ⟨a, h⟩ ∈ mb.2 then 1 else 0) else 0 := by
      rw [Finset.sum_apply']
      by_cases ha : Odd (equivariantBulkDegree degree a)
      · rw [dif_pos ha]
        have hne : ∀ b ∈ mb.2, b ≠ (⟨a, ha⟩ :
            {a : Idx // Odd (equivariantBulkDegree degree a)}) →
            (Finsupp.single (b : Idx) 1) a = 0 := by
          intro b _ hbne
          by_cases hba : (b : Idx) = a
          · exact absurd (Subtype.ext hba) hbne
          · simp [Finsupp.single_apply, hba]
        by_cases hb : (⟨a, ha⟩ :
            {a : Idx // Odd (equivariantBulkDegree degree a)}) ∈ mb.2
        · rw [if_pos hb, Finset.sum_eq_single_of_mem _ hb hne]
          simp [Finsupp.single_apply]
        · rw [if_neg hb]
          apply Finset.sum_eq_zero
          intro b hbmem
          by_cases hba : (b : Idx) = a
          · exfalso
            apply hb
            have : b = (⟨a, ha⟩ : {a : Idx // Odd (equivariantBulkDegree degree a)}) :=
              Subtype.ext hba
            rw [this] at hbmem
            exact hbmem
          · simp [Finsupp.single_apply, hba]
      · rw [dif_neg ha]
        apply Finset.sum_eq_zero
        intro b _
        by_cases hba : (b : Idx) = a
        · exfalso
          apply ha
          rw [← hba]
          exact b.2
        · simp [Finsupp.single_apply, hba]
    exact h2

/-- Every monomial decoded from an ordered pair has no repeated odd coordinates. -/
theorem oddSquarefree_equivariantBulkDecode {L : ℕ} (degree : Fin (L + 1) → ℕ)
    (mb : ({a : Idx // Even (equivariantBulkDegree degree a)} →₀ ℕ) ×
      Finset {a : Idx // Odd (equivariantBulkDegree degree a)}) :
    TauCeti.OddSquarefree
      (EquivariantConnection.parity (equivariantBulkOdd degree)) (equivariantBulkDecode degree mb) := by
  classical
  rw [TauCeti.oddSquarefree_iff]
  intro a ha
  rw [EquivariantConnection.parity_apply] at ha
  have hodd : Odd (equivariantBulkDegree degree a) := by
    by_contra hno
    have hfalse : equivariantBulkOdd degree a = false := by
      simp [equivariantBulkOdd_apply, hno]
    simp [EquivariantConnection.parity_apply, hfalse] at ha
  rw [equivariantBulkDecode_apply, dif_neg (Nat.not_even_iff_odd.mpr hodd), dif_pos hodd]
  split_ifs <;> norm_num

/-- Decoding the encoding of an odd-squarefree monomial recovers the monomial. -/
theorem equivariantBulkDecode_encode {L : ℕ} (degree : Fin (L + 1) → ℕ) (m : Idx →₀ ℕ)
    (hm : TauCeti.OddSquarefree
      (EquivariantConnection.parity (equivariantBulkOdd degree)) m) :
    equivariantBulkDecode degree (equivariantBulkEncode degree m) = m := by
  classical
  ext a
  rw [equivariantBulkDecode_apply]
  rw [TauCeti.oddSquarefree_iff] at hm
  by_cases ha : Even (equivariantBulkDegree degree a)
  · rw [dif_pos ha, dif_neg (Nat.not_odd_iff_even.mpr ha), add_zero]
    simp [equivariantBulkEncode, Finsupp.comapDomain_apply]
  · have hodd : Odd (equivariantBulkDegree degree a) := Nat.not_even_iff_odd.mp ha
    rw [dif_neg ha, dif_pos hodd, zero_add]
    have hm1 : m a ≤ 1 := hm a (by
      rw [EquivariantConnection.parity_apply]
      simp [equivariantBulkOdd_apply, hodd])
    have hmem : (⟨a, hodd⟩ : {a : Idx // Odd (equivariantBulkDegree degree a)}) ∈
        (equivariantBulkEncode degree m).2 ↔ m a ≠ 0 := by
      simp [equivariantBulkEncode, Finsupp.mem_support_iff]
    by_cases hmem2 : (⟨a, hodd⟩ :
        {a : Idx // Odd (equivariantBulkDegree degree a)}) ∈
        (equivariantBulkEncode degree m).2
    · have hm1' : m a = 1 := by
        have hne : m a ≠ 0 := hmem.mp hmem2
        omega
      rw [hm1', if_pos hmem2]
    · have hz : m a = 0 := by
        by_contra hne
        exact hmem2 (hmem.mpr hne)
      rw [hz, if_neg hmem2]

/-- The first coordinate of the bidegree of a decoded monomial is its total weight. -/
theorem monomialBidegree_fst_decode {L : ℕ} (degree : Fin (L + 1) → ℕ)
    (mb : ({a : Idx // Even (equivariantBulkDegree degree a)} →₀ ℕ) ×
      Finset {a : Idx // Odd (equivariantBulkDegree degree a)}) :
    (CountableSuperPolynomialAlgebra.monomialBidegree (equivariantBulkDegree degree) mb).1 =
      equivariantBulkMonomialWeight degree (equivariantBulkDecode degree mb) := by
  classical
  unfold CountableSuperPolynomialAlgebra.monomialBidegree equivariantBulkDecode
  rw [equivariantBulkMonomialWeight_add,
    equivariantBulkMonomialWeight_sum_single_subtype degree Subtype.val,
    equivariantBulkMonomialWeight_sum_single_subtype degree Subtype.val]
  show mb.1.sum (fun a n => (n : ℤ) * (2 - (equivariantBulkDegree degree a.1 : ℤ))) +
      mb.2.sum (fun a => 2 - (equivariantBulkDegree degree a.1 : ℤ)) =
    _ + _
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by simp

/-- Degrees of the members of a list, indexed by position, with their sum. -/
private theorem exists_get_degrees' {α : Type*} {P : α → ℕ → Prop} {L : List α} {N : List ℕ}
    (h : List.Forall₂ P L N) :
    ∃ e : Fin L.length → ℕ, (∀ i, P (L.get i) (e i)) ∧
      ∑ i, (e i : ℤ) = (N.map fun n : ℕ => (n : ℤ)).sum := by
  induction h with
  | nil => exact ⟨fun i => i.elim0, fun i => i.elim0, rfl⟩
  | @cons x n L N hx _ ih =>
    obtain ⟨e, he, hs⟩ := ih
    refine ⟨Fin.cons n e, fun i => Fin.cases hx he i, ?_⟩
    rw [List.map_cons, List.sum_cons, ← hs]
    exact Fin.sum_univ_succ (fun i : Fin (L.length + 1) => ((Fin.cons n e : _ → ℕ) i : ℤ))

/-- Positionwise relation for a word with a first and a last entry added. -/
private theorem forall₂_cons_map_append' {α I : Type*} {P : α → ℕ → Prop} {f : I → α} {g : I → ℕ}
    {a b : α} {n t : ℕ} (ha : P a n) (hf : ∀ i, P (f i) (g i)) (hb : P b t) (w : List I) :
    List.Forall₂ P ((a :: w.map f) ++ [b]) ((n :: w.map g) ++ [t]) := by
  refine List.Forall₂.cons ha ?_
  induction w with
  | nil => exact List.Forall₂.cons hb List.Forall₂.nil
  | cons i w ih => exact List.Forall₂.cons (hf i) ih

/-- A nonzero homogeneous component of a product coefficient of a homogeneous class of
degree `aDeg` with a homogeneous coefficient of degree `k` sits in the degree forced by
virtual dimension. -/
theorem productCoefficient_component_eq
    [Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ)]
    (pairing : BorelCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[Polynomial ℂ]
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
    (correlator : ↥(effectiveNumericalCurveClasses Y.structureMap) → ℕ →
      List (BorelCohomologyRing (ComplexPoint Y.over) ℂ) →
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
    (hpair : ∀ x y : BorelCohomologyRing (ComplexPoint Y.over) ℂ,
      IsGeometricBorelDescendantValue Y 3 0 ![x, y, 1] (fun _ => 0) (pairing x y))
    (hcor : ∀ (d : ↥(effectiveNumericalCurveClasses Y.structureMap))
        (xs : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
        (b : BorelCohomologyRing (ComplexPoint Y.over) ℂ),
      IsGeometricBorelDescendantValue Y (xs ++ [b]).length d (xs ++ [b]).get
        (fun i => if i.val = xs.length then 0 else 0) (correlator d 0 xs b))
    (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ)
    (aDeg k : ℕ)
    (a' : (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) aDeg : Type))
    (c' : (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) k : Type))
    (l : ℕ)
    (hl : (EquivariantConnection.gradedProductCoefficient pairing (equivariantBulkOdd degree)
        (fun j => DirectSum.of (fun t : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
          (equivariantBulkDegree degree j) (equivariantBulkClass Y φ j
            (equivariantBulkDegree degree j)))
        correlator (decide (Odd aDeg))
        (DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
          aDeg a')
        (DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
          k c')
        d m) l ≠ 0) :
    (l : ℤ) = (aDeg : ℤ) + (k : ℤ) - novikovCurveDegree Y d -
      equivariantBulkMonomialWeight degree m := by
  classical
  set a := DirectSum.of (fun t : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type)) aDeg a' with ha_def
  set c := DirectSum.of (fun t : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type)) k c' with hc_def
  set bulk := fun j => DirectSum.of (fun t : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type))
      (equivariantBulkDegree degree j) (equivariantBulkClass Y φ j
        (equivariantBulkDegree degree j)) with hbulk_def
  set x := EquivariantConnection.gradedProductCoefficient pairing (equivariantBulkOdd degree)
      bulk correlator (decide (Odd aDeg)) a c d m with hx_def
  set V := ∑ k'' ∈ c.support,
      ((-1 : ℚ) ^ (if Odd k'' ∧ Odd (TauCeti.oddDegree (EquivariantConnection.parity
          (equivariantBulkOdd degree)) m) then 1 else 0)) •
        descendantBulkCoefficient (equivariantBulkOdd degree) m
          (fun word => correlator d 0 (a :: DirectSum.of _ k'' (c k'') :: word.map bulk))
    with hV_def
  have hx : x = ((-1 : ℤ) ^ (if decide (Odd aDeg) then
        TauCeti.oddDegree (EquivariantConnection.parity (equivariantBulkOdd degree)) m else 0)) •
      pairing.symm V := by
    rw [hx_def, hV_def]
    exact EquivariantConnection.gradedProductCoefficient_eq pairing (equivariantBulkOdd degree)
      bulk correlator (decide (Odd aDeg)) a c d m
  set s := ((-1 : ℤ) ^ (if decide (Odd aDeg) then
        TauCeti.oddDegree (EquivariantConnection.parity (equivariantBulkOdd degree)) m else 0))
    with hs_def
  set yc := DirectSum.of (fun q => borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q)
      l (x l) with hyc_def
  have hy_ne : yc ≠ 0 := by
    intro h0
    apply hl
    have h1 := congrArg (fun z : BorelCohomologyRing (ComplexPoint Y.over) ℂ => z l) h0
    simp only [hyc_def, DirectSum.of_eq_same] at h1
    exact h1
  have hBy_ne : pairing yc ≠ 0 :=
    fun h0 => hy_ne ((map_eq_zero_iff pairing pairing.injective).mp h0)
  obtain ⟨b0, hb0⟩ : ∃ b0, pairing yc b0 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hBy_ne (LinearMap.ext hcon)
  have hb0sum : b0 = ∑ t ∈ b0.support,
      DirectSum.of (fun q => borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q) t
        (b0 t) := (DirectSum.sum_support_of b0).symm
  obtain ⟨t, htne⟩ : ∃ t, pairing yc
      (DirectSum.of (fun q => borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q) t
        (b0 t)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hb0
    rw [hb0sum, map_sum]
    exact Finset.sum_eq_zero (fun t _ => hcon t)
  set bt := DirectSum.of (fun q => borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q) t
      (b0 t) with hbt_def
  obtain ⟨r, hr⟩ : ∃ r, (pairing yc bt).coeff r ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact htne (Polynomial.ext hcon)
  have hyc_hom : ∀ q, yc q ≠ 0 → q = l := by
    intro q hq
    by_contra hne
    exact hq (by rw [hyc_def]; exact DirectSum.of_eq_of_ne _ _ _ hne)
  have hbt_hom : ∀ q, bt q ≠ 0 → q = t := by
    intro q hq
    by_contra hne
    exact hq (by rw [hbt_def]; exact DirectSum.of_eq_of_ne _ _ _ hne)
  have hone_hom : ∀ q, (1 : BorelCohomologyRing (ComplexPoint Y.over) ℂ) q ≠ 0 →
      q = 0 := by
    intro q hq
    by_contra hne
    apply hq
    rw [DirectSum.one_def]
    exact DirectSum.of_eq_of_ne _ _ _ hne
  have hpair_r : 2 * (r : ℤ) = (l : ℤ) + (t : ℤ) -
      2 * (TopologicalSpace.dim Y.over.left : ℤ) := by
    have hins : ∀ (i : Fin 3) q, (![yc, bt, 1] i) q ≠ 0 → q = ![l, t, 0] i := by
      intro i q hq
      fin_cases i
      · have h1 := hyc_hom q (by simpa using hq)
        simpa using h1
      · have h2 := hbt_hom q (by simpa using hq)
        simpa using h2
      · have h3 := hone_hom q (by simpa using hq)
        simpa using h3
    have h := integral_coeff_eq Y 3 0 ![yc, bt, 1] ![l, t, 0] (fun _ => 0)
      (pairing yc bt) (hpair yc bt) hins r hr
    rw [Fin.sum_univ_three] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, map_zero, Nat.cast_zero, Nat.cast_ofNat] at h
    linarith
  have hsum_coeff : ((pairing x) bt).coeff r = (pairing yc bt).coeff r := by
    have hxsum : x = ∑ s ∈ x.support,
        DirectSum.of (fun q => borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q) s
          (x s) := (DirectSum.sum_support_of x).symm
    have hterm : ∀ s ≠ l,
        ((pairing (DirectSum.of (fun q => borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint Y.over) q) s (x s))) bt).coeff r = 0 := by
      intro s hs
      by_contra hne
      set ys := DirectSum.of (fun q => borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint Y.over) q) s (x s) with hys_def
      have hys_hom : ∀ q, ys q ≠ 0 → q = s := by
        intro q hq
        by_contra hne2
        exact hq (by rw [hys_def]; exact DirectSum.of_eq_of_ne _ _ _ hne2)
      have hins : ∀ (i : Fin 3) q, (![ys, bt, 1] i) q ≠ 0 → q = ![s, t, 0] i := by
        intro i q hq
        fin_cases i
        · have h1 := hys_hom q (by simpa using hq)
          simpa using h1
        · have h2 := hbt_hom q (by simpa using hq)
          simpa using h2
        · have h3 := hone_hom q (by simpa using hq)
          simpa using h3
      have h := integral_coeff_eq Y 3 0 ![ys, bt, 1] ![s, t, 0] (fun _ => 0)
        (pairing ys bt) (hpair ys bt) hins r hne
      rw [Fin.sum_univ_three] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, map_zero, Nat.cast_zero, Nat.cast_ofNat] at h
      have h2 : 2 * (r : ℤ) = (s : ℤ) + (t : ℤ) -
          2 * (TopologicalSpace.dim Y.over.left : ℤ) := by linarith
      omega
    calc ((pairing x) bt).coeff r
        = ∑ s ∈ x.support, ((pairing (DirectSum.of (fun q => borelCohomology
            (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q) s (x s))) bt).coeff r := by
          nth_rewrite 1 [hxsum]
          rw [map_sum, LinearMap.sum_apply, ← Polynomial.lcoeff_apply, map_sum]
          simp only [Polynomial.lcoeff_apply]
      _ = (pairing yc bt).coeff r := by
          apply Finset.sum_eq_single l
          · intro s _ hs
            exact hterm s hs
          · intro hnot
            exact absurd (DFinsupp.mem_support_iff.mpr hl) hnot
  have hBx : pairing x = s • V := by
    rw [hx]
    have h := map_zsmul pairing s (pairing.symm V)
    rw [h, LinearEquiv.apply_symm_apply]
  have hV_bt : (V bt).coeff r ≠ 0 := by
    intro hz
    apply hr
    rw [← hsum_coeff, hBx]
    have hsmul : (s • V) bt = s • (V bt) := rfl
    rw [hsmul]
    have hcoeff : ((s • (V bt)).coeff r) = s • ((V bt).coeff r) := rfl
    rw [hcoeff, hz]
    simp
  have hV_bt' : ∃ k'' ∈ c.support,
      ((descendantBulkCoefficient (equivariantBulkOdd degree) m
        (fun word => correlator d 0 (a :: DirectSum.of _ k'' (c k'') :: word.map bulk))) bt).coeff r
        ≠ 0 := by
    have hcoeff : (V bt).coeff r = ∑ k'' ∈ c.support,
        (((-1 : ℚ) ^ (if Odd k'' ∧ Odd (TauCeti.oddDegree (EquivariantConnection.parity
            (equivariantBulkOdd degree)) m) then 1 else 0)) •
          ((descendantBulkCoefficient (equivariantBulkOdd degree) m
            (fun word => correlator d 0 (a :: DirectSum.of _ k'' (c k'') :: word.map bulk))) bt)).coeff r := by
      rw [hV_def, LinearMap.sum_apply, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, LinearMap.smul_apply]
    rw [hcoeff] at hV_bt
    by_contra hcon
    push_neg at hcon
    apply hV_bt
    apply Finset.sum_eq_zero
    intro k'' hk''
    have hqc : ∀ (q : ℚ) (p' : Polynomial ℂ), (q • p').coeff r = q • p'.coeff r := fun _ _ => rfl
    rw [hqc, hcon k'' hk'']
    simp
  obtain ⟨k'', hk''mem, hk''ne⟩ := hV_bt'
  have hk''eq : k'' = k := by
    have hne : c k'' ≠ 0 := DFinsupp.mem_support_iff.mp hk''mem
    by_contra hne'
    exact hne (DirectSum.of_eq_of_ne _ _ _ hne')
  have hsingle : DirectSum.of (fun t => borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint Y.over) t) k (c k) = c := by
    rw [hc_def, DirectSum.of_eq_same]
  have hdesc_bt : (descendantBulkCoefficient (equivariantBulkOdd degree) m
      (fun word => correlator d 0 (a :: c :: word.map bulk)) bt).coeff r ≠ 0 := by
    have h1 := hk''ne
    rw [hk''eq, hsingle] at h1
    exact h1
  have hdesc_apply : (descendantBulkCoefficient (equivariantBulkOdd degree) m
      (fun word => correlator d 0 (a :: c :: word.map bulk))) bt =
      descendantBulkCoefficient (equivariantBulkOdd degree) m
        (fun word => (correlator d 0 (a :: c :: word.map bulk)) bt) :=
    descendantBulkCoefficient_apply (m := m) (equivariantBulkOdd degree) _ bt
  have hdesc_coeff : (descendantBulkCoefficient (equivariantBulkOdd degree) m
      (fun word => (correlator d 0 (a :: c :: word.map bulk)) bt)).coeff r ≠ 0 := by
    rw [← hdesc_apply]
    exact hdesc_bt
  obtain ⟨word, hword, hword_ne⟩ :=
    descendantBulkCoefficient_coeff_ne_zero_exists (m := m) (equivariantBulkOdd degree) _ r
      hdesc_coeff
  set marks := (a :: c :: word.map bulk) ++ [bt] with hmarks_def
  have hmarks_len : marks.length = word.length + 3 := by simp [hmarks_def]
  have ha' : ∀ q, a q ≠ 0 → q = aDeg :=
    fun q hq => by_contra fun h => hq (by rw [ha_def]; exact DirectSum.of_eq_of_ne _ _ _ h)
  have hc' : ∀ q, c q ≠ 0 → q = k :=
    fun q hq => by_contra fun h => hq (by rw [hc_def]; exact DirectSum.of_eq_of_ne _ _ _ h)
  have hbw : ∀ j, ∀ q, (bulk j) q ≠ 0 → q = equivariantBulkDegree degree j :=
    fun j q hq => by_contra fun h => hq (by rw [hbulk_def]; exact DirectSum.of_eq_of_ne _ _ _ h)
  have hmarks_prop : List.Forall₂ (fun (x : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
        (n : ℕ) => ∀ q, x q ≠ 0 → q = n) marks
      ((aDeg :: k :: word.map (fun j => equivariantBulkDegree degree j)) ++ [t]) := by
    refine List.Forall₂.cons ha' ?_
    exact forall₂_cons_map_append' hc' hbw hbt_hom word
  obtain ⟨e, he, hes⟩ := exists_get_degrees' hmarks_prop
  have hcor_eq := integral_coeff_eq Y marks.length d marks.get e
    (fun i => if i.val = (a :: c :: word.map bulk).length then 0 else 0)
    (correlator d 0 (a :: c :: word.map bulk) bt)
    (hcor d (a :: c :: word.map bulk) bt) he r hword_ne
  have hsumψ : (∑ i : Fin marks.length,
      2 * (((if i.val = (a :: c :: word.map bulk).length then 0 else 0 : ℕ) : ℤ))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : i.val = (a :: c :: word.map bulk).length <;> simp [h]
  rw [Finset.sum_add_distrib, hes, hsumψ] at hcor_eq
  obtain ⟨hword_sum, hword_len⟩ := bulkWord_degree_sum (equivariantBulkDegree degree) m hword
  have hlenZ : (marks.length : ℤ) = (word.length : ℤ) + 3 := by
    rw [hmarks_len]
    push_cast
    ring
  rw [hlenZ] at hcor_eq
  have hlenZ2 : (word.length : ℤ) = m.sum (fun i c => (c : ℤ)) := by
    rw [hword_len]
    norm_cast
  have hN : (((aDeg :: k :: word.map (fun j => equivariantBulkDegree degree j)) ++ [t]).map
        fun n : ℕ => (n : ℤ)).sum = (aDeg : ℤ) + (k : ℤ) +
      (word.map (fun j => (equivariantBulkDegree degree j : ℤ))).sum + (t : ℤ) := by
    simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_nil,
      List.sum_nil, List.map_map, Function.comp_def]
    ring
  rw [hN, hword_sum] at hcor_eq
  have hbulkdeg : equivariantBulkMonomialWeight degree m =
      2 * m.sum (fun i c => (c : ℤ)) -
        m.sum (fun i c => (c : ℤ) * (equivariantBulkDegree degree i : ℤ)) := by
    unfold equivariantBulkMonomialWeight
    have hsplit : m.sum (fun j n => (n : ℤ) * (2 - (equivariantBulkDegree degree j : ℤ))) =
        m.sum (fun j n => 2 * (n : ℤ) - (n : ℤ) * (equivariantBulkDegree degree j : ℤ)) :=
      Finsupp.sum_congr (fun j _ => by ring)
    rw [hsplit, Finsupp.sum_sub]
    have h1 : m.sum (fun j n => 2 * (n : ℤ)) = 2 * m.sum (fun i c => (c : ℤ)) := by
      have h4 : m.sum (fun j n => (n : ℤ) + (n : ℤ)) =
          m.sum (fun i c => (c : ℤ)) + m.sum (fun i c => (c : ℤ)) := Finsupp.sum_add
      have h5 : m.sum (fun j n => (2 : ℤ) * (n : ℤ)) =
          m.sum (fun j n => (n : ℤ) + (n : ℤ)) := Finsupp.sum_congr (fun j _ => by ring)
      linarith
    rw [h1]
  rw [hlenZ2] at hcor_eq
  linarith [hpair_r]

end HodgeAtoms

