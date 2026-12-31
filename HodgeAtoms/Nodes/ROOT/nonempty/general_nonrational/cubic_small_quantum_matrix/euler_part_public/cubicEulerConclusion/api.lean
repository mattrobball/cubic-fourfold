module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.correlator_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.matrix_entries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.matrix_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.zero_bulk_pairing
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part_public.cubicEulerConclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import Mathlib.Algebra.Group.Pointwise.Set.Small
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.Submodule.Order
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.GradedAlgebra.Noetherian
import Mathlib.Topology.Order.Separable
import TauCeti.Topology.Algebra.ConstMulAction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part_public.cubicEulerConclusion

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open scoped MonoidalCategory DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes


universe u


/-- The Euler conclusion follows from the cubic inputs: `φ j` is homogeneous of degree `2 j`, the
Poincaré pairing of the `φ` is `3` on complementary indices and `0` otherwise, `c₁ = 3 φ 1`, the
degree-zero correlators are the classical ones, the tangent degree is `3 D` for a degree `D` that
detects `0` and `ℓ`, and the primitive space lies in degree `4`. -/
theorem cubicEulerConclusion_of_inputs
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (φ : Module.Basis (Fin 5) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin 5 → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hdeg2 : ∀ i : Fin 5, 1 ≤ i.val → i.val ≤ 1 → deg i = 2)
    (hdeg : ∀ i : Fin 5, 1 < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (hms : (1:ℕ) ≤ 4)
    (L : ℕ)
    (ee : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (z : _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup Y.scheme)
    (hz : QuotientAddGroup.mk z ∈ effectiveNumericalCurveClasses Y.structureMap) :
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    let HC' : ℕ → Type := fun r =>
      ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op T))
    let toX := complexPointULiftToBetti Y.over
    let toPlain : (⨁ r : ℕ, HC' r) ≃ₗ[ℂ]
        ⨁ r : ℕ, ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) :=
      DirectSum.congrLinearEquiv fun r =>
        (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).toLinearEquiv
    let input : Fin 5 → ⨁ r : ℕ, ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) :=
      fun j => toPlain (φ j : ⨁ r : ℕ, HC' r)
    let ℓ : ↥(effectiveNumericalCurveClasses Y.structureMap) := ⟨QuotientAddGroup.mk z, hz⟩
    let d := TopologicalSpace.dim Y.scheme
    letI : SmoothOfRelativeDimension d Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
    letI : IsProper (Y.over.left ↘ Spec (.of ℂ)) := by
      change IsProper Y.structureMap
      exact IsProjective.isProper (f := Y.structureMap)
    letI : SmoothOfRelativeDimension d (Y.over.left ↘ Spec (.of ℂ)) := by
      change SmoothOfRelativeDimension d Y.structureMap
      infer_instance
    (∀ j : Fin 5, ∃ x : HC' (2 * j.val),
      (φ j : ⨁ r : ℕ, HC' r) = DirectSum.of _ (2 * j.val) x) →
    (∀ i k : Fin 5, (canonicalPoincarePairing Y).1 (toX (φ i : ⨁ r : ℕ, HC' r))
      (toX (φ k : ⨁ r : ℕ, HC' r)) = if i.val + k.val = 4 then 3 else 0) →
    (DirectSum.of (fun r => Singular.Cohomology ℂ T r) 2 (complexifiedTangentChernClass Y) =
      (3 : ℂ) • toX (φ 1 : ⨁ r : ℕ, HC' r)) →
    (∀ j k : Fin 5, numericalPrimaryCorrelator Y 3 0 ![input 1, input j, input k] =
      if j.val + k.val = 3 then 3 else 0) →
    ∀ D : ↥(effectiveNumericalCurveClasses Y.structureMap) → ℕ,
    (∀ β, numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) d β = 3 * (D β : ℤ)) →
    (∀ β, D β = 0 → β = 0) → D ℓ = 1 → (∀ β, D β = 1 → β = ℓ) →
    (∀ v ∈ (hodgeClassSpaces Y).1.2, ∃ x : HC' 4,
      (v : ⨁ r : ℕ, HC' r) = DirectSum.of _ 4 x) →
    cubicEulerConclusion Y A hA φ deg hφ hunit hdeg2 hdeg hms L ee z hz := by
  intro T HC' toX toPlain input ℓ d hφd hP hc hC0 D hDt hD0 hDℓ hD1 hprim
  unfold cubicEulerConclusion
  intro T₀ I Meff energy Cbar κ HC₀ toX₀ toPlain₀ ℓ₀ input₀ a b _
  have hto : ∀ w, complexBettiToTauCeti T (toX w) = toPlain w := fun w =>
    complexBettiToTauCeti_complexPointULiftToBetti Y.over w
  have hD00 : D 0 = 0 := by
    have h : (3 : ℤ) * (D 0 : ℤ) = 0 := (hDt 0).symm.trans (map_zero _)
    omega
  have hweight : ∀ (W : Submodule ℂ (⨁ r : ℕ, HC' r))
      (_ : W = (hodgeClassSpaces Y).1.1 ∨ W = (hodgeClassSpaces Y).1.2)
      (J : Type) [Fintype J] (b' : Module.Basis J ℂ W) (N : Matrix J J Cbar)
      (_ : IsScalarExtensionMatrix (k := ℂ) κ (fun j => toX (b' j : ⨁ r : ℕ, HC' r)) N)
      (dJ : J → ℕ)
      (_ : ∀ j, ∃ x : HC' (dJ j), (b' j : ⨁ r : ℕ, HC' r) = DirectSum.of _ (dJ j) x)
      (l j : J) (β : Meff), (N l j).coeff β 0 ≠ 0 →
      (2 : ℤ) * (3 * (D β : ℤ)) = (dJ j : ℤ) + 2 - dJ l := by
    intro W hW J _ b' N hN dJ hd l j β hne
    have hgrade := ((eulerEntriesRestricted Y A hA 4 1 hms φ deg hφ hunit hdeg2 hdeg L ee
      W hW J b' N hN).2.2 dJ hd).1 l j
    have hβ := TauCeti.NovikovSeries.mem_gradeByCoeff.mp hgrade β
    by_contra hdegree
    refine hne (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hβ ⟨0, ?_⟩))
    intro h
    simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero,
      Finset.sum_const_zero] at h
    rw [hDt β] at h
    omega
  have hℓ0 : ℓ ≠ 0 := by
    intro h
    rw [h, hD00] at hDℓ
    exact Nat.zero_ne_one hDℓ
  have hinput : ∀ j : Fin 5, ∃ y : ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (2 * j.val)), input j = DirectSum.of _ (2 * j.val) y := by
    intro j
    obtain ⟨x, hx⟩ := hφd j
    refine ⟨(actualComplexPointSingularCohomologyULiftIso Y.over ℂ (2 * j.val)).toLinearEquiv x, ?_⟩
    change toPlain (φ j : ⨁ r : ℕ, HC' r) = _
    rw [hx]
    exact congrLinearEquiv_of _ _ _
  have hsw : numericalPrimaryCorrelator Y 3 ℓ ![input 1, input 4, input 2] =
      numericalPrimaryCorrelator Y 3 ℓ ![input 1, input 2, input 4] := by
    obtain ⟨y1, h1⟩ := hinput 1
    obtain ⟨y2, h2⟩ := hinput 2
    obtain ⟨y4, h4⟩ := hinput 4
    rw [h1, h2, h4]
    exact numericalPrimaryCorrelator_swap_even Y ℓ _ _ _ (even_two_mul _) (even_two_mul _)
      (even_two_mul _) y1 y2 y4
  let q : Cbar := TauCeti.NovikovSeries.single ℓ 1
  have hq : ∀ (β : Meff) (ex : I →₀ ℕ),
      q.coeff β ex = if β = ℓ ∧ ex = 0 then 1 else 0 := by
    intro β ex
    by_cases hβ : β = ℓ
    · rw [hβ]
      change (TauCeti.NovikovSeries.single ℓ (1 : MvPowerSeries I ℂ) :
        TauCeti.NovikovSeries (MvPowerSeries I ℂ) Meff energy).coeff ℓ ex = _
      rw [TauCeti.NovikovSeries.coeff_single_same]
      by_cases hex : ex = 0
      · rw [if_pos ⟨rfl, hex⟩, hex]
        change MvPowerSeries.coeff (0 : I →₀ ℕ) (1 : MvPowerSeries I ℂ) = 1
        rw [MvPowerSeries.coeff_one, if_pos rfl]
      · rw [_root_.if_neg (fun h => hex h.2)]
        change MvPowerSeries.coeff ex (1 : MvPowerSeries I ℂ) = 0
        rw [MvPowerSeries.coeff_one, _root_.if_neg hex]
    · rw [_root_.if_neg (fun h => hβ h.1)]
      change ((TauCeti.NovikovSeries.single ℓ (1 : MvPowerSeries I ℂ) :
        TauCeti.NovikovSeries (MvPowerSeries I ℂ) Meff energy).coeff β) ex = 0
      rw [TauCeti.NovikovSeries.coeff_single_of_ne hβ]
      rfl
  refine ⟨q, hq, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := restrictedQuantumEulerOperator_matrix_exists Y A hA 4 1 hms φ deg hφ hunit
      hdeg2 hdeg L ee _ (Or.inl rfl) (Fin 5) φ
    refine ⟨N, hN, fun l j β => ?_⟩
    have hNval : ∀ l j : Fin 5, (N l j).coeff β 0 =
        numericalPrimaryCorrelator Y 3 β ![input 1, input j, input (Fin.rev l)] := by
      intro l j
      have hpair : ∑ l', (canonicalPoincarePairing Y).1 (toX (φ l' : ⨁ r : ℕ, HC' r))
            (toX (φ (Fin.rev l) : ⨁ r : ℕ, HC' r)) * (N l' j).coeff β 0 =
          numericalPrimaryCorrelator Y 3 β
            ![complexBettiToTauCeti T (DirectSum.of (fun r => Singular.Cohomology ℂ T r) 2
                (complexifiedTangentChernClass Y)),
              complexBettiToTauCeti T (toX (φ j : ⨁ r : ℕ, HC' r)),
              complexBettiToTauCeti T (toX (φ (Fin.rev l) : ⨁ r : ℕ, HC' r))] :=
        restrictedQuantumEulerOperator_zeroBulk_pairing Y A hA 4 1 hms φ deg hφ hunit hdeg2 hdeg
          L ee (Fin 5) _ N hN j _ β
      have hsm : (numericalPrimaryCorrelator Y 3 β) ![(3 : ℂ) • toPlain (φ 1 : ⨁ r : ℕ, HC' r),
          toPlain (φ j : ⨁ r : ℕ, HC' r), toPlain (φ (Fin.rev l) : ⨁ r : ℕ, HC' r)] =
        (3 : ℂ) • (numericalPrimaryCorrelator Y 3 β) ![toPlain (φ 1 : ⨁ r : ℕ, HC' r),
          toPlain (φ j : ⨁ r : ℕ, HC' r), toPlain (φ (Fin.rev l) : ⨁ r : ℕ, HC' r)] :=
        MultilinearMap.cons_smul _ _ _ _
      rw [hc, map_smul, hto, hto, hto, hsm,
        Finset.sum_eq_single l
          (fun l' _ hl' => by
            rw [hP, _root_.if_neg, zero_mul]
            have h1 := l.isLt
            have h2 := l'.isLt
            have h3 : l'.val ≠ l.val := fun h => hl' (Fin.ext h)
            rw [Fin.val_rev]
            omega)
          (fun h => absurd (Finset.mem_univ l) h),
        hP, if_pos (by have h1 := l.isLt; rw [Fin.val_rev]; omega), smul_eq_mul] at hpair
      exact mul_left_cancel₀ (three_ne_zero' ℂ) hpair
    let co : Cbar →ₗ[ℂ] ℂ :=
      { toFun := fun f => MvPowerSeries.coeff 0 (f.coeff β)
        map_add' := fun a b =>
          (congrArg (MvPowerSeries.coeff 0) (TauCeti.NovikovSeries.coeff_add a b β)).trans
            (map_add (MvPowerSeries.coeff 0) _ _)
        map_smul' := fun c a =>
          (congrArg (MvPowerSeries.coeff 0) (TauCeti.NovikovSeries.coeff_smul c a β)).trans
            (map_smul (MvPowerSeries.coeff 0) c _) }
    have hco1 : co 1 = if β = 0 then 1 else 0 := by
      change MvPowerSeries.coeff 0 ((1 : Cbar).coeff β) = _
      rw [TauCeti.NovikovSeries.coeff_one]
      split_ifs
      · exact MvPowerSeries.coeff_zero_one
      · exact map_zero _
    have hcoq : co q = if β = ℓ then 1 else 0 := by
      change (q.coeff β) 0 = _
      rw [hq]
      simp only [and_true]
    refine (hNval l j).trans (Eq.trans ?_ (cubicEulerMatrix_entry_coeff co q a b l j).symm)
    refine cubicEulerMatrix_entry_values
      (fun j k => numericalPrimaryCorrelator Y 3 β ![input 1, input j, input k])
      a b (co 1) (co q) (D β) ?_ ?_ ?_ ?_ l j
    · intro l j hne
      have hne' : (N l j).coeff β 0 ≠ 0 := by
        rw [hNval]
        exact hne
      have h := hweight _ (Or.inl rfl) (Fin 5) φ N hN (fun j => 2 * j.val) hφd l j β hne'
      push_cast at h
      omega
    · intro hd
      have hβ := hD0 β hd
      refine ⟨by rw [hco1, if_pos hβ], ?_, fun j k => ?_⟩
      · rw [hcoq, _root_.if_neg]
        intro h
        rw [h, hDℓ] at hd
        exact Nat.one_ne_zero hd
      · change numericalPrimaryCorrelator Y 3 β _ = _
        rw [hβ]
        exact hC0 j k
    · intro hd
      have hβ := hD1 β hd
      refine ⟨by rw [hco1, _root_.if_neg (hβ ▸ hℓ0)], by rw [hcoq, if_pos hβ], ?_, ?_, ?_⟩
      · change numericalPrimaryCorrelator Y 3 β _ = 3 * ((1 / 3 : ℂ) * numericalPrimaryCorrelator Y 3 ℓ _)
        rw [hβ, ← mul_assoc]
        norm_num
        rfl
      · change numericalPrimaryCorrelator Y 3 β _ = 3 * ((1 / 3 : ℂ) * numericalPrimaryCorrelator Y 3 ℓ _)
        rw [hβ, ← mul_assoc]
        norm_num
        rfl
      · change numericalPrimaryCorrelator Y 3 β _ = 3 * ((1 / 3 : ℂ) * numericalPrimaryCorrelator Y 3 ℓ _)
        rw [hβ, hsw, ← mul_assoc]
        norm_num
        rfl
    · intro hd
      refine ⟨?_, ?_⟩
      · rw [hco1, _root_.if_neg]
        intro h
        rw [h, hD00] at hd
        omega
      · rw [hcoq, _root_.if_neg]
        intro h
        rw [h, hDℓ] at hd
        omega
  · intro J _ b'
    obtain ⟨N, hN⟩ := restrictedQuantumEulerOperator_matrix_exists Y A hA 4 1 hms φ deg hφ hunit
      hdeg2 hdeg L ee _ (Or.inr rfl) J b'
    refine ⟨N, hN, fun l j β => ?_⟩
    by_contra hne
    have h := hweight _ (Or.inr rfl) J b' N hN (fun _ => 4) (fun j => hprim _ (b' j).2) l j β hne
    push_cast at h
    omega


end HodgeAtoms
