module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Order.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_interior_dual_weights.cone_interior_dual_weights_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_interior_dual_weights.degeneration_ample_sheaves
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_numerical_detecting_family_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degeneration_blowup_picard_generated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.one_cycle_pairing_picard_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_dominates_degree

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward

universe v

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- Over an algebraically closed field `K`, the curve cones `C_X` and `C_X̃` in the equivariant
curve lattice `N₁(X) × ℤ³` admit additive real weight homomorphisms `ℓX` and `ℓXt` that are
strictly positive on nonzero cone elements and lie in the interior of the respective dual cones for
the topology of pointwise convergence. -/
@[blueprint "blowup_interior_dual_weights"]
theorem blowupInteriorDualWeights_exists
    {K : Type} [Field K] [IsAlgClosed K] (R : Type v) [Semiring R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model) :
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    let lat := equivariantCurveLattice (K := K) R X I r hr hcodim model g
    ∃ (ℓX : (NX × (Fin 3 → ℤ)) →+ ℝ)
      (_ : ∀ x ∈ lat.2.1.2.1, x ≠ 0 → 0 < ℓX x)
      (_ : ℓX ∈ @interior _
        (TopologicalSpace.induced (fun f : (NX × (Fin 3 → ℤ)) →+ ℝ => (f : _ → ℝ)) inferInstance)
        {f | ∀ c : lat.2.1.2.1, 0 ≤ f c.val})
      (ℓXt : (NX × (Fin 3 → ℤ)) →+ ℝ)
      (_ : ∀ x ∈ lat.2.1.2.2, x ≠ 0 → 0 < ℓXt x),
      ℓXt ∈ @interior _
        (TopologicalSpace.induced (fun f : (NX × (Fin 3 → ℤ)) →+ ℝ => (f : _ → ℝ)) inferInstance)
        {f | ∀ c : lat.2.1.2.2, 0 ≤ f c.val} := by
  classical
  intro NX lat
  let XP1 : Over S[K] := X ⊗ Pline[S[K]]
  let pr1 := (fst X Pline[S[K]]).left
  have hpr1 : IsProper pr1 := by
    change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
    infer_instance
  have hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst X Pline[S[K]])]
    infer_instance
  let phiHat := C[X,I].blowUpπ
  have hphiHat : IsProper phiHat := by
    let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := phiHat ≫ XP1.hom
  have hw : IsProper w := inferInstance
  have hphiBase : phiHat ≫ XP1.hom = w := rfl
  let NW := oneCycleGroup C[X,I].blowUp ⧸
    (⨅ L : InvertibleSheaf C[X,I].blowUp, (oneCyclePairing w L).ker)
  let c : NW →+ NX × (Fin 3 → ℤ) := lat.1.2.1
  let QW : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.1
  -- 1. Ample invertible sheaves on X and W
  obtain ⟨⟨AX, hAX⟩, ⟨H, hH⟩⟩ := degenerationAmpleSheaves_exists X C[X,I]
  -- 2. Injective finite-coordinate map φ : NX →+ (Fin b → ℤ)
  obtain ⟨b, M, hM⟩ := exists_finite_numerical_detecting_family_general X.hom AX hAX
  let φ : NX →+ (Fin b → ℤ) :=
    { toFun := fun d j => degreeOnNumericalQuotient X.hom (M j) d
      map_zero' := by funext j; simp
      map_add' := fun d₁ d₂ => by funext j; simp }
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun d hd => ?_
    induction d using QuotientAddGroup.induction_on with
    | H z =>
      refine (QuotientAddGroup.eq_zero_iff z).2 (AddSubgroup.mem_iInf.2 fun L => ?_)
      exact AddMonoidHom.mem_ker.2 (hM z (fun j => congrFun hd j) L)
  -- 3. Express H in Pic(W) and build e₀ : NX × ℤ³ →+ ℤ matching deg_W(H, ·) on c(N₁(W))
  obtain ⟨MH, aH, bH, hH_pic⟩ := degenerationBlowup_picard_generated X I r hr hcodim model g H
  let XinfL : InvertibleSheaf C[X,I].blowUp :=
    (HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model g).toInvertibleSheaf.dual
  let DhatL : InvertibleSheaf C[X,I].blowUp :=
    g.deformationCartier.toInvertibleSheaf.dual
  let e₀ : (NX × (Fin 3 → ℤ)) →+ ℤ :=
    { toFun := fun x => degreeOnNumericalQuotient X.hom MH x.1 + aH * x.2 0 - bH * x.2 1
      map_zero' := by simp
      map_add' := fun x y => by simp [map_add]; ring }
  have hproj_deg : ∀ (L : InvertibleSheaf X.left) (δ : NW),
      degreeOnNumericalQuotient X.hom L (c δ).1 =
        degreeOnNumericalQuotient w ((InvertibleSheaf.pullback phiHat).obj
          ((InvertibleSheaf.pullback pr1).obj L)) δ := by
    intro L δ
    induction δ using QuotientAddGroup.induction_on with
    | H z =>
      let zXP : oneCycleGroup XP1.left :=
        ⟨AlgebraicCycle.map phiHat (fun x => Order.height x) (fun y => Order.height y) z.1,
          properCycleMap_support phiHat hphiBase z⟩
      have h1 := properCyclePairing_projection_formula phiHat hphiBase
        ((InvertibleSheaf.pullback pr1).obj L) z
      have h2 := properCyclePairing_projection_formula pr1 (Over.w (fst X Pline[S[K]])) L zXP
      exact h2.trans h1
  have he₀_c : ∀ δ : NW, e₀ (c δ) = degreeOnNumericalQuotient w H δ := by
    intro δ
    obtain ⟨ρ, hρ⟩ := oneCyclePairing_picardHom w
    induction δ using QuotientAddGroup.induction_on with
    | H z =>
      have hM : degreeOnNumericalQuotient X.hom MH (c (QuotientAddGroup.mk z)).1 =
          oneCyclePairing w ((InvertibleSheaf.pullback phiHat).obj
            ((InvertibleSheaf.pullback pr1).obj MH)) z := hproj_deg MH (QuotientAddGroup.mk z)
      have hInf : (c (QuotientAddGroup.mk z)).2 0 = oneCyclePairing w XinfL z := rfl
      have hD : (c (QuotientAddGroup.mk z)).2 1 = -oneCyclePairing w DhatL z := rfl
      change degreeOnNumericalQuotient X.hom MH (c (QuotientAddGroup.mk z)).1 +
          aH * (c (QuotientAddGroup.mk z)).2 0 - bH * (c (QuotientAddGroup.mk z)).2 1 =
        oneCyclePairing w H z
      rw [hM, hInf, hD, ← hρ H, hH_pic, ofMul_mul, ofMul_mul, ofMul_zpow, ofMul_zpow,
        map_add, map_add, map_zsmul, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.add_apply,
        AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, hρ, hρ, hρ]
      simp only [zsmul_eq_mul, Int.cast_id]
      dsimp only [phiHat, pr1, XinfL, DhatL]
      ring
  -- 4. Positivity of e₀ on QW and linear dominance of all invertible sheaves by H on M_W
  have hQW2 : ∀ q ∈ QW, q.2 2 = 0 := by
    rintro _ ⟨δ, _, rfl⟩
    rfl
  let ωH : AmpleRealDivisorClass C[X,I].blowUp :=
    ⟨1, Nat.one_pos, fun _ => H, fun _ => hH, fun _ => 1, fun _ => one_pos⟩
  have hωH_pos := (ampleCurveEnergy_pos_and_finite w ωH).1
  have hωH_eq : ∀ δ : NW, ampleCurveEnergy w ωH δ = (degreeOnNumericalQuotient w H δ : ℝ) := by
    intro δ
    change ∑ i : Fin 1, (1 : ℝ) * (degreeOnNumericalQuotient w H δ : ℝ) = _
    simp
  have he₀_pos : ∀ q ∈ QW, q ≠ 0 → 0 < e₀ q := by
    rintro _ ⟨δ, hδ, rfl⟩ hne
    have hδne : (⟨δ, hδ⟩ : effectiveNumericalCurveClasses w) ≠ 0 := by
      intro h0
      apply hne
      have hδ0 : δ = 0 := congrArg Subtype.val h0
      rw [hδ0, map_zero]
    have hpos : (0 : ℝ) < (degreeOnNumericalQuotient w H δ : ℝ) := by
      rw [← hωH_eq δ]
      exact hωH_pos ⟨δ, hδ⟩ hδne
    change 0 < e₀ (c δ)
    rw [he₀_c δ]
    exact_mod_cast hpos
  have he₀_nonneg : ∀ q ∈ QW, 0 ≤ e₀ q := by
    intro q hq
    by_cases h0 : q = 0
    · rw [h0, map_zero]
    · exact le_of_lt (he₀_pos q hq h0)
  have : CompactSpace C[X,I].blowUp := QuasiCompact.compactSpace_of_compactSpace w
  have hdom : ∀ L : InvertibleSheaf C[X,I].blowUp, ∃ nL : ℕ,
      ∀ δ ∈ effectiveNumericalCurveClasses w,
        |degreeOnNumericalQuotient w L δ| ≤ (nL : ℤ) * degreeOnNumericalQuotient w H δ := by
    intro L
    obtain ⟨nL, hnL⟩ := HodgeAtoms.exists_abs_degree_le_ample_degree w H L hH
    refine ⟨nL, fun δ hδ => ?_⟩
    rw [effectiveNumericalCurveClasses_eq] at hδ
    rw [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClassesOverField_def] at hδ
    induction hδ using AddSubmonoid.closure_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      obtain ⟨d, hheight, hd⟩ :=
        TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp x.property
      have hx : Order.height x.val = 1 := by
        have hd' : d = 1 := Int.ofNat.inj hd
        simpa [hd'] using hheight
      exact hnL ⟨x.val, hx⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add, map_add, mul_add]
      exact (abs_add_le _ _).trans (add_le_add ha hb)
  choose nM hnM using fun j : Fin b =>
    hdom ((InvertibleSheaf.pullback phiHat).obj ((InvertibleSheaf.pullback pr1).obj (M j)))
  obtain ⟨nInf, hnInf⟩ := hdom XinfL
  obtain ⟨nDhat, hnDhat⟩ := hdom DhatL
  let C : ℕ := (Finset.univ.sup nM) + nInf + nDhat
  have hbound_A : ∀ q ∈ QW, ∀ j : Fin b, |φ q.1 j| ≤ (C : ℤ) * e₀ q := by
    rintro _ ⟨δ, hδ, rfl⟩ j
    have heq : φ (c δ).1 j = degreeOnNumericalQuotient w
        ((InvertibleSheaf.pullback phiHat).obj ((InvertibleSheaf.pullback pr1).obj (M j))) δ :=
      hproj_deg (M j) δ
    have hle : (nM j : ℤ) ≤ (C : ℤ) := by
      have h1 : nM j ≤ Finset.univ.sup nM := Finset.le_sup (Finset.mem_univ j)
      have h2 : nM j ≤ C := by dsimp [C]; omega
      exact_mod_cast h2
    have he0 : 0 ≤ degreeOnNumericalQuotient w H δ := by
      rw [← he₀_c δ]
      exact he₀_nonneg (c δ) ⟨δ, hδ, rfl⟩
    change |φ (c δ).1 j| ≤ (C : ℤ) * e₀ (c δ)
    rw [heq, he₀_c δ]
    exact (hnM j δ hδ).trans (mul_le_mul_of_nonneg_right hle he0)
  have hbound_0 : ∀ q ∈ QW, |q.2 0| ≤ (C : ℤ) * e₀ q := by
    rintro _ ⟨δ, hδ, rfl⟩
    have hle : (nInf : ℤ) ≤ (C : ℤ) := by
      have : nInf ≤ C := by dsimp [C]; omega
      exact_mod_cast this
    have he0 : 0 ≤ degreeOnNumericalQuotient w H δ := by
      rw [← he₀_c δ]
      exact he₀_nonneg (c δ) ⟨δ, hδ, rfl⟩
    change |(c δ).2 0| ≤ (C : ℤ) * e₀ (c δ)
    rw [he₀_c δ]
    exact (hnInf δ hδ).trans (mul_le_mul_of_nonneg_right hle he0)
  have hbound_1 : ∀ q ∈ QW, |q.2 1| ≤ (C : ℤ) * e₀ q := by
    rintro _ ⟨δ, hδ, rfl⟩
    have hle : (nDhat : ℤ) ≤ (C : ℤ) := by
      have : nDhat ≤ C := by dsimp [C]; omega
      exact_mod_cast this
    have he0 : 0 ≤ degreeOnNumericalQuotient w H δ := by
      rw [← he₀_c δ]
      exact he₀_nonneg (c δ) ⟨δ, hδ, rfl⟩
    have hneg : |(c δ).2 1| = |degreeOnNumericalQuotient w DhatL δ| := by
      change |-degreeOnNumericalQuotient w DhatL δ| = _
      exact abs_neg _
    change |(c δ).2 1| ≤ (C : ℤ) * e₀ (c δ)
    rw [hneg, he₀_c δ]
    exact (hnDhat δ hδ).trans (mul_le_mul_of_nonneg_right hle he0)
  -- 5. Fiber classes in Q_W and apply abstract interior dual weights theorem
  obtain ⟨hf1, hf2⟩ := blowupFiberClasses_mem_qW (K := K) R X I r hr hcodim model g
  exact coneInteriorDualWeights_abstract φ hφ QW hQW2 hf1 hf2 e₀ (by simp [e₀])
    he₀_nonneg he₀_pos C hbound_A hbound_0 hbound_1

end HodgeAtoms.BlowupCoefficientRings
