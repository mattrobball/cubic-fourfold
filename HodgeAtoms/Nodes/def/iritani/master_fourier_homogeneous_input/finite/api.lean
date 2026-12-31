module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
import all HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.actual_effective_monoid_and_cones.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Finiteness of chamber exponents below a fixed exponent in the effective monoid, from the
positive ample energy extended to the whole lattice, and the two survival statements at zero in
the blowup chamber. -/
@[blueprint "master_fourier_homogeneous_input_finite"]
theorem masterFourierHomogeneousInput_finite (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) :
    ∀ l : N₁[X.over] × (Fin 3 → ℤ),
      {β | β ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ∧
        l - β ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1}.Finite ∧
      {β | β ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ∧
        l - β ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.2}.Finite ∧
      {β | β ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ∧
        l - β ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1}.Finite ∧
      (∀ d ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1, d ≠ 0 →
        -d ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.2) ∧
      (-(0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ)) ∉
        (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.2 := by
  set lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g with hlat
  have hcoord_surj := masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g
  have hmemOrd : ∀ v : N₁[X.over] × (Fin 3 → ℤ), v.2 2 = 0 →
      v ∈ masterOrdinaryCoordinateSubgroup N₁[X.over] := by
    intro v hv
    exact hv
  set tE : ℝ := -masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
    ⟨(0, ![0, -1, 0]), hmemOrd _ (by simp)⟩ with htE
  set Eext : (N₁[X.over] × (Fin 3 → ℤ)) → ℝ := fun v =>
    masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
      ⟨(v.1, ![v.2 0, v.2 1, 0]), hmemOrd _ (by simp)⟩ + (v.2 2 : ℝ) * tE with hEextdef
  have hEext_add : ∀ u v : N₁[X.over] × (Fin 3 → ℤ), Eext (u + v) = Eext u + Eext v := by
    intro u v
    have hsub : (⟨((u + v).1, ![(u + v).2 0, (u + v).2 1, 0]), hmemOrd _ (by simp)⟩ :
        masterOrdinaryCoordinateSubgroup N₁[X.over]) =
        ⟨(u.1, ![u.2 0, u.2 1, 0]), hmemOrd _ (by simp)⟩ +
        ⟨(v.1, ![v.2 0, v.2 1, 0]), hmemOrd _ (by simp)⟩ := by
      apply Subtype.ext
      refine Prod.ext_iff.mpr ⟨rfl, ?_⟩
      funext i
      fin_cases i <;> simp [Pi.add_apply]
    calc Eext (u + v) = masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
          ⟨((u + v).1, ![(u + v).2 0, (u + v).2 1, 0]), hmemOrd _ (by simp)⟩ +
          (((u + v).2 2 : ℤ) : ℝ) * tE := rfl
      _ = (masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
            ⟨(u.1, ![u.2 0, u.2 1, 0]), hmemOrd _ (by simp)⟩ + (u.2 2 : ℝ) * tE) +
          (masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
            ⟨(v.1, ![v.2 0, v.2 1, 0]), hmemOrd _ (by simp)⟩ + (v.2 2 : ℝ) * tE) := by
          rw [hsub, map_add]
          simp only [Prod.snd_add, Pi.add_apply]
          push_cast
          ring
      _ = Eext u + Eext v := rfl
  have hEext_zero : Eext 0 = 0 := by
    have hsub0 : (⟨((0 : N₁[X.over] × (Fin 3 → ℤ)).1,
        ![((0 : N₁[X.over] × (Fin 3 → ℤ)).2 0), ((0 : N₁[X.over] × (Fin 3 → ℤ)).2 1), 0]),
        hmemOrd _ (by simp)⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) = 0 := by
      apply Subtype.ext
      refine Prod.ext_iff.mpr ⟨rfl, ?_⟩
      funext i
      fin_cases i <;> simp
    show masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
        ⟨((0 : N₁[X.over] × (Fin 3 → ℤ)).1,
          ![((0 : N₁[X.over] × (Fin 3 → ℤ)).2 0), ((0 : N₁[X.over] × (Fin 3 → ℤ)).2 1), 0]),
          hmemOrd _ (by simp)⟩ + (((0 : N₁[X.over] × (Fin 3 → ℤ)).2 2 : ℤ) : ℝ) * tE = 0
    rw [hsub0]
    simp
  have hEext_nsmul : ∀ (k : ℕ) (v : N₁[X.over] × (Fin 3 → ℤ)),
      Eext (k • v) = (k : ℝ) * Eext v := by
    intro k v
    induction k with
    | zero => simp [hEext_zero]
    | succ k ih =>
      rw [succ_nsmul, hEext_add, ih]
      push_cast
      ring
  have hEext_neg : ∀ v : N₁[X.over] × (Fin 3 → ℤ), Eext (-v) = -Eext v := by
    intro v
    have h := hEext_add v (-v)
    rw [add_neg_cancel, hEext_zero] at h
    linarith
  have hQW_coord2 : ∀ β ∈ lat.2.1.1, β.2 2 = 0 := by
    intro β hβ
    obtain ⟨δ, -, rfl⟩ := AddSubmonoid.mem_map.mp hβ
    rfl
  have henergy : ∀ β : lat.2.1.1,
      0 ≤ masterEffectiveEnergy X.over I r hr codimension g hcoord_surj ω β ∧
      (β ≠ 0 → 0 < masterEffectiveEnergy X.over I r hr codimension g hcoord_surj ω β) := by
    intro β
    obtain ⟨hpos, -⟩ := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω
    refine ⟨?_, hpos β⟩
    by_cases hβ0 : β = 0
    · subst hβ0
      rw [map_zero]
    · exact le_of_lt (hpos β hβ0)
  have hEext_QW : ∀ (β : N₁[X.over] × (Fin 3 → ℤ)) (hβ : β ∈ lat.2.1.1), Eext β =
      masterEffectiveEnergy X.over I r hr codimension g hcoord_surj ω ⟨β, hβ⟩ := by
    intro β hβ
    have hβ2 : β.2 2 = 0 := hQW_coord2 β hβ
    have hsub : (⟨(β.1, ![β.2 0, β.2 1, 0]), hmemOrd _ (by simp)⟩ :
        masterOrdinaryCoordinateSubgroup N₁[X.over]) =
        masterEffectiveToOrdinary X.over I r hr codimension g ⟨β, hβ⟩ := by
      apply Subtype.ext
      refine Prod.ext_iff.mpr ⟨rfl, ?_⟩
      funext i
      fin_cases i
      · rfl
      · rfl
      · exact hβ2.symm
    show masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
        ⟨(β.1, ![β.2 0, β.2 1, 0]), hmemOrd _ (by simp)⟩ + (β.2 2 : ℝ) * tE = _
    rw [hβ2, hsub]
    simp only [Int.cast_zero, zero_mul, add_zero]
    rfl
  have hfibre : ((0, ![1, -1, 0]) : N₁[X.over] × (Fin 3 → ℤ)) ∈ lat.2.1.1 ∧
      ((0, ![0, 1, 0]) : N₁[X.over] × (Fin 3 → ℤ)) ∈ lat.2.1.1 :=
    blowupFiberClasses_mem_qW (K := ℂ) ℂ X.over I r hr codimension _ g
  have hEord1 : masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
        ⟨(0, ![1, 0, 0]), hmemOrd _ (by simp)⟩ +
      masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
        ⟨(0, ![0, -1, 0]), hmemOrd _ (by simp)⟩ =
      masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
        ⟨(0, ![1, -1, 0]), hmemOrd _ (by simp)⟩ := by
    rw [← map_add]
    congr 1
    apply Subtype.ext
    refine Prod.ext_iff.mpr ⟨rfl, ?_⟩
    funext i
    fin_cases i <;> simp [Pi.add_apply]
  have hEord2 : masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
        ⟨(0, ![0, 1, 0]), hmemOrd _ (by simp)⟩ +
      masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
        ⟨(0, ![0, -1, 0]), hmemOrd _ (by simp)⟩ = 0 := by
    rw [← map_add]
    have hsum0 : (⟨(0, ![0, 1, 0]), hmemOrd _ (by simp)⟩ +
        ⟨(0, ![0, -1, 0]), hmemOrd _ (by simp)⟩ :
        masterOrdinaryCoordinateSubgroup N₁[X.over]) = 0 := by
      apply Subtype.ext
      refine Prod.ext_iff.mpr ⟨rfl, ?_⟩
      funext i
      fin_cases i <;> simp [Pi.add_apply]
    rw [hsum0, map_zero]
  have hEext_u : Eext (0, ![1, 0, -1]) = Eext (0, ![1, -1, 0]) := by
    show masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
        ⟨(0, ![1, 0, 0]), hmemOrd _ (by simp)⟩ + (((![1, 0, -1] : Fin 3 → ℤ) 2 : ℤ) : ℝ) * tE =
      masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
        ⟨(0, ![1, -1, 0]), hmemOrd _ (by simp)⟩ + (((![1, -1, 0] : Fin 3 → ℤ) 2 : ℤ) : ℝ) * tE
    rw [htE]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Int.cast_neg, Int.cast_one, Int.cast_zero,
      zero_mul, add_zero, neg_zero, neg_mul, mul_neg, neg_neg, one_mul]
    exact hEord1
  have hEext_v : Eext (0, ![0, -1, 1]) = 0 := by
    show masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
        ⟨(0, ![0, -1, 0]), hmemOrd _ (by simp)⟩ + (((![0, -1, 1] : Fin 3 → ℤ) 2 : ℤ) : ℝ) * tE = 0
    rw [htE]
    simp only [Matrix.cons_val_two, Matrix.head_cons, Int.cast_one, one_mul]
    simp
  have hEext_u' : Eext (0, ![0, 1, -1]) = 0 := by
    show masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
        ⟨(0, ![0, 1, 0]), hmemOrd _ (by simp)⟩ + (((![0, 1, -1] : Fin 3 → ℤ) 2 : ℤ) : ℝ) * tE = 0
    rw [htE]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Int.cast_neg, Int.cast_one, neg_mul,
      mul_neg, neg_neg, one_mul]
    exact hEord2
  have hEext_v' : Eext (0, ![0, 0, 1]) = Eext (0, ![0, 1, 0]) := by
    show masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
        ⟨(0, ![0, 0, 0]), hmemOrd _ (by simp)⟩ + (((![0, 0, 1] : Fin 3 → ℤ) 2 : ℤ) : ℝ) * tE =
      masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
        ⟨(0, ![0, 1, 0]), hmemOrd _ (by simp)⟩ + (((![0, 1, 0] : Fin 3 → ℤ) 2 : ℤ) : ℝ) * tE
    have hsub00 : (⟨(0, ![0, 0, 0]), hmemOrd (0, ![0, 0, 0]) (by simp)⟩ :
        masterOrdinaryCoordinateSubgroup N₁[X.over]) = 0 := by
      apply Subtype.ext
      refine Prod.ext_iff.mpr ⟨rfl, ?_⟩
      funext i
      fin_cases i <;> simp
    rw [htE, hsub00, map_zero]
    simp only [Matrix.cons_val_two, Matrix.head_cons, Int.cast_one, Int.cast_zero, one_mul,
      zero_mul, zero_add, add_zero]
    have hneg : masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
        ⟨(0, ![0, -1, 0]), hmemOrd _ (by simp)⟩ =
        -masterOrdinaryEnergy X.over I r hr codimension g hcoord_surj ω
        ⟨(0, ![0, 1, 0]), hmemOrd _ (by simp)⟩ := by
      linarith [hEord2]
    rw [hneg]
    simp
  have hEfibre1_nonneg : 0 ≤ Eext (0, ![1, -1, 0]) := by
    rw [hEext_QW _ hfibre.1]
    exact (henergy ⟨_, hfibre.1⟩).1
  have hEfibre2_pos : 0 < Eext (0, ![0, 1, 0]) := by
    rw [hEext_QW _ hfibre.2]
    apply (henergy ⟨_, hfibre.2⟩).2
    intro hzero
    have hval := congrArg Subtype.val hzero
    have hcoord := congrFun (congrArg Prod.snd hval) 1
    simp at hcoord
  have hEfibre2_nonneg : 0 ≤ Eext (0, ![0, 1, 0]) := le_of_lt hEfibre2_pos
  have hCXdecomp : ∀ x ∈ lat.2.1.2.1, ∃ q ∈ lat.2.1.1, ∃ s1 s2 : ℕ,
      x = q + s1 • ((0, ![1, 0, -1]) : N₁[X.over] × (Fin 3 → ℤ)) +
        s2 • ((0, ![0, -1, 1]) : N₁[X.over] × (Fin 3 → ℤ)) := by
    intro x hx
    obtain ⟨a, ha, yv, hyv, rfl⟩ := AddSubmonoid.mem_sup.mp hx
    obtain ⟨q, hq, yu, hyu, rfl⟩ := AddSubmonoid.mem_sup.mp ha
    obtain ⟨s1, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hyu
    obtain ⟨s2, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hyv
    exact ⟨q, hq, s1, s2, rfl⟩
  have hCtdecomp : ∀ x ∈ lat.2.1.2.2, ∃ q ∈ lat.2.1.1, ∃ s1 s2 : ℕ,
      x = q + s1 • ((0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ)) +
        s2 • ((0, ![0, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ)) := by
    intro x hx
    obtain ⟨a, ha, yv, hyv, rfl⟩ := AddSubmonoid.mem_sup.mp hx
    obtain ⟨q, hq, yu, hyu, rfl⟩ := AddSubmonoid.mem_sup.mp ha
    obtain ⟨s1, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hyu
    obtain ⟨s2, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hyv
    exact ⟨q, hq, s1, s2, rfl⟩
  have hQWnonneg : ∀ x ∈ lat.2.1.1, 0 ≤ Eext x := by
    intro x hx
    rw [hEext_QW x hx]
    exact (henergy ⟨x, hx⟩).1
  have hCnonnegCX : ∀ x ∈ lat.2.1.2.1, 0 ≤ Eext x := by
    rintro x hx
    obtain ⟨q, hq, s1, s2, rfl⟩ := hCXdecomp x hx
    rw [hEext_add, hEext_add, hEext_nsmul, hEext_nsmul, hEext_u, hEext_v]
    simp only [mul_zero, add_zero]
    exact add_nonneg (hQWnonneg q hq) (mul_nonneg (Nat.cast_nonneg _) hEfibre1_nonneg)
  have hCnonnegCt : ∀ x ∈ lat.2.1.2.2, 0 ≤ Eext x := by
    rintro x hx
    obtain ⟨q, hq, s1, s2, rfl⟩ := hCtdecomp x hx
    rw [hEext_add, hEext_add, hEext_nsmul, hEext_nsmul, hEext_u', hEext_v']
    simp only [mul_zero, add_zero]
    exact add_nonneg (hQWnonneg q hq) (mul_nonneg (Nat.cast_nonneg _) hEfibre2_nonneg)
  have hfin_of_Eext : ∀ (C : AddSubmonoid (N₁[X.over] × (Fin 3 → ℤ))),
      (∀ x ∈ C, 0 ≤ Eext x) → ∀ l : N₁[X.over] × (Fin 3 → ℤ),
      {β | β ∈ lat.2.1.1 ∧ l - β ∈ C}.Finite := by
    intro C hC l
    apply Set.Finite.subset
      (Set.Finite.image Subtype.val
        ((masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω).2 (Eext l + 1)))
    rintro β ⟨hβ, hlβ⟩
    refine ⟨⟨β, hβ⟩, ?_, rfl⟩
    have hEq : Eext l = Eext β + Eext (l - β) := by
      have h := hEext_add β (l - β)
      rwa [add_sub_cancel] at h
    have hle : Eext β ≤ Eext l := by
      rw [hEq]
      exact le_add_of_nonneg_right (hC _ hlβ)
    show masterEffectiveEnergy X.over I r hr codimension g hcoord_surj ω ⟨β, hβ⟩ < Eext l + 1
    rw [← hEext_QW β hβ]
    linarith
  have hsurv1 : ∀ d ∈ lat.2.1.1, d ≠ 0 → -d ∉ lat.2.1.2.2 := by
    intro d hd hd0 hmem
    obtain ⟨q, hq, s1, s2, hdecomp⟩ := hCtdecomp (-d) hmem
    have hEd : 0 < Eext d := by
      rw [hEext_QW d hd]
      apply (henergy ⟨d, hd⟩).2
      intro hzero
      exact hd0 (congrArg Subtype.val hzero)
    have h1 : Eext (-d) = Eext q + (s2 : ℝ) * Eext (0, ![0, 1, 0]) := by
      rw [hdecomp, hEext_add, hEext_add, hEext_nsmul, hEext_nsmul, hEext_u', hEext_v']
      ring
    have hnn : 0 ≤ (s2 : ℝ) * Eext (0, ![0, 1, 0]) :=
      mul_nonneg (Nat.cast_nonneg _) hEfibre2_nonneg
    rw [hEext_neg] at h1
    have hq0 : 0 ≤ Eext q := hQWnonneg q hq
    linarith
  have hsurv2 : (-(0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ)) ∉ lat.2.1.2.2 := by
    intro hmem
    obtain ⟨q, hq, s1, s2, hdecomp⟩ := hCtdecomp _ hmem
    have h1 : Eext (-(0, ![0, 1, -1])) =
        Eext q + (s2 : ℝ) * Eext (0, ![0, 1, 0]) := by
      rw [hdecomp, hEext_add, hEext_add, hEext_nsmul, hEext_nsmul, hEext_u', hEext_v']
      ring
    rw [hEext_neg, hEext_u'] at h1
    have hq0 : 0 ≤ Eext q := hQWnonneg q hq
    have hnn : 0 ≤ (s2 : ℝ) * Eext (0, ![0, 1, 0]) :=
      mul_nonneg (Nat.cast_nonneg _) hEfibre2_nonneg
    have hs2 : (s2 : ℝ) * Eext (0, ![0, 1, 0]) = 0 := by linarith
    have hs2z : s2 = 0 := by
      rcases mul_eq_zero.mp hs2 with h | h
      · exact Nat.cast_eq_zero.mp h
      · exact absurd h (ne_of_gt hEfibre2_pos)
    have hcoord := congrArg (fun v : N₁[X.over] × (Fin 3 → ℤ) => v.2 2) hdecomp
    simp only [Prod.snd_neg, Pi.neg_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul, hQW_coord2 q hq, Matrix.cons_val_two,
      Matrix.head_cons] at hcoord
    rw [hs2z] at hcoord
    simp [hQW_coord2 q hq] at hcoord <;> omega
  intro l
  exact ⟨hfin_of_Eext _ hCnonnegCX l, hfin_of_Eext _ hCnonnegCt l,
    hfin_of_Eext _ hQWnonneg l, hsurv1, hsurv2⟩

end HodgeAtoms
