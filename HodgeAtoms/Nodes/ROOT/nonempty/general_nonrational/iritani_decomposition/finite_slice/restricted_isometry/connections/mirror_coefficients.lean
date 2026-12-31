module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_center_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.chart_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.center_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq

/-!
The coefficients of the normalized series of the finite slice, read from the points of the
cohomology of the blowup, the source and the center on the exponents of the completed ring.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj Classical DirectSum
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

private theorem ite_iff {M : Type} {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} (h : P ↔ Q)
    (x y : M) : (if P then x else y) = if Q then x else y :=
  if_congr h rfl rfl

/-- The ramification index is the stride times `r - 1`, and the stride is positive. -/
theorem finiteSlice_stride (r : ℕ) (hr : 2 ≤ r) :
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let stride : ℤ := (s : ℤ) / ((r : ℤ) - 1)
    0 < stride ∧ (s : ℤ) = stride * ((r - 1 : ℕ) : ℤ) := by
  intro s stride
  have hc : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h := sub_one_mul_ramificationStride r hr (by exact_mod_cast hr) 1
  rw [mul_one, mul_one, hc] at h
  have hs : 0 < (s : ℤ) := by
    exact_mod_cast ramificationIndex_pos (r : ℤ) (by exact_mod_cast hr)
  have h' : (s : ℤ) = stride * ((r - 1 : ℕ) : ℤ) := by
    rw [hc, mul_comm]
    exact h.symm
  refine ⟨?_, h'⟩
  have hr' : (0 : ℤ) < ((r - 1 : ℕ) : ℤ) := by omega
  rw [h'] at hs
  by_contra hle
  have hle' : stride ≤ 0 := not_lt.1 hle
  nlinarith

set_option backward.defeqAttrib.useBackward true in
/-- Coefficients of the three families of normalized series, read from points on the exponents of
the completed ring. -/
theorem finiteSlice_mirror_coefficients
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ)
    [instK : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [orderK : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))] :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    (b : Module.Basis (Fin N) A H) → (one : Fin N) → (degree : Fin N → ℕ) →
      (hb1 : b one = 1) → (hbdeg : ∀ i k, k ≠ degree i → (b i) k = 0) →
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)) →
      (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P) →
      let K := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
      (bXt : Module.Basis K ℂ (OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) →
      (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp) →
      let lattice := equivariantCurveLattice ℂ X.over I r hr codimension _ g
      let D := lattice.2.1.1
      let energy : D →+ ℝ := masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
      let parity : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
      let R := TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy
      let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ hUnitX hUnitZ N
        b one degree hb1 hbdeg P hP bXt ω
      let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
      let coord (d : D) := d.val
      let NX := oneCycleGroup X.over.left ⧸
        (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
      let Λ := NX × (Fin 3 → ℤ)
      let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
      let stride : ℤ := (s : ℤ) / ((r : ℤ) - 1)
      let sub := blowupSubstitutionCoordinates NX s
      let la (l : Λ) : Λ × ℤ := (sub.1 l, sub.2 l)
      let scale (l : Λ × ℤ) : Λ × ℤ := (l.1, stride * l.2)
      let cn := masterCenterNormalData X I r hr codimension
      let coords := finiteSliceMasterCoordinates X I r hr codimension g h bX bZ hUnitX hUnitZ N b
      let hj (j : Fin (r - 1)) : OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ :=
        letI : IsProjective X.over.hom := X.projective
        letI : SmoothOfRelativeDimension cn.2.2.1 (Z[X.over,I]).hom := cn.2.2.2.1
        letI : T2Space (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.1
        letI : SecondCountableTopology (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.2.1
        DirectSum.lof ℂ ℕ (fun q => Hℂ (TopCat.of (ComplexPoint cn.1.over)) q) 2
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) 2).hom
            (fourierInitialConstants X.over I cn.2.2.1 r j.val hr cn.2.2.2.2.1
              cn.2.2.2.2.2.1).2.2)
      let shift (j : Fin (r - 1)) (l : Λ × ℤ) (m : J →₀ ℕ) :
          OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ :=
        (if l = 0 ∧ m = 0 then hj j else 0) -
          (if l = (0, -stride) ∧ m = 0 then
            (((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) •
              (1 : OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ) else 0)
      (∀ pt : Λ × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing
          (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ,
        (∀ l m, pt (la l) m = P.blowup.primary l m) →
        (∀ l m, l ∉ Set.range la → pt l m = 0) →
        (∀ β m k, ¬ stride ∣ k → pt (β, k) m = 0) ∧
          ∀ α (β : D) n k, (((maps.1 α).coeff β).coeff n).coeff k =
            finiteSliceRestrictionCoefficient parity coords
              (fun m => bXt.repr (pt (β.val, stride * k) m) α) n) ∧
      (∀ pt : Λ × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ,
        (∀ l m, pt (la l) m = P.source.primary l m) →
        (∀ l m, l ∉ Set.range la → pt l m = 0) →
        (∀ β m k, ¬ stride ∣ k → pt (β, k) m = 0) ∧
          ∀ (i : Σ q, ιX q) (β : D) n k, (((maps.2.1 i).coeff β).coeff n).coeff k =
            finiteSliceRestrictionCoefficient parity coords
              (fun m => (bX i.1).repr (pt (β.val, stride * k) m i.1) i.2) n) ∧
      ∀ (j : Fin (r - 1)) (pt : Λ × ℤ → (J →₀ ℕ) →
          OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ),
        (∀ l m, pt (scale l) m = (P.center j).primary l m + shift j (scale l) m) →
        (∀ l m, l ∉ Set.range scale → pt l m = shift j l m) →
        (∀ β m k, ¬ stride ∣ k → pt (β, k) m = 0) ∧
          ∀ (i : Σ q, ιZ q) (β : D) n k, (((maps.2.2 j i).coeff β).coeff n).coeff k =
            finiteSliceRestrictionCoefficient parity coords
              (fun m => (bZ i.1).repr
                ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                  (M := ModuleCat.of ℂ ℂ)
                  (TopCat.ofHom (Point.continuousMap cn.2.1.inv)) i.1).hom
                  (pt (β.val, stride * k) m i.1)) i.2) n := by
  let _ : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let _ : Smooth X.over.hom := X.smooth
  let _ : IsProjective X.over.hom := X.projective
  intro F A H J bulk b one degree hb1 hbdeg P hP K bXt ω lattice D energy parity R maps lat coord
    NX Λ s stride sub la scale cn coords hj shift
  have hcoeff := finiteSliceNormalizedSeries_coeff X I r hr codimension g h bX bZ hUnitX hUnitZ N
    b one degree hb1 hbdeg P hP bXt ω
  dsimp only at hcoeff
  obtain ⟨hst, hs⟩ := finiteSlice_stride r hr
  have hq : ((r - 1 : ℕ) : ℤ) ≠ 0 := by omega
  have hD : ∀ β : D, β.val.2 2 = 0 := fun β =>
    equivariantCurveLattice_qW_snd_two_eq_zero ℂ X.over I r hr codimension _ g β.2
  refine ⟨fun pt hpt hoff => ⟨?_, fun α β n k => ?_⟩, fun pt hpt hoff => ⟨?_, fun i β n k => ?_⟩,
    fun j pt hpt hoff => ⟨fun β m k hk => ?_, fun i β n k => ?_⟩⟩
  · exact fun β m k => (finiteSlice_chart_series s stride ((r - 1 : ℕ) : ℤ) hst.ne' hs hq parity coords
      (0 : OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ →ₗ[ℂ] ℂ)
      P.blowup.primary pt hpt hoff).1 β k m
  · have h1 := (hcoeff.1 α β n k)
    have h2 := (finiteSlice_chart_series s stride ((r - 1 : ℕ) : ℤ) hst.ne' hs hq parity coords
      (Finsupp.lapply (R := ℂ) α ∘ₗ bXt.repr.toLinearMap)
      P.blowup.primary pt hpt hoff).2 β.val (hD β) n k
    refine h1.trans (Eq.trans ?_ h2)
    rw [finiteSliceBlowupMap_def]
    exact if_congr Iff.rfl rfl rfl
  · exact fun β m k => (finiteSlice_chart_series s stride ((r - 1 : ℕ) : ℤ) hst.ne' hs hq parity coords
      (0 : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ →ₗ[ℂ] ℂ)
      P.source.primary pt hpt hoff).1 β k m
  · have h1 := (hcoeff.2.1 i β n k)
    have h2 := (finiteSlice_chart_series s stride ((r - 1 : ℕ) : ℤ) hst.ne' hs hq parity coords
      (Finsupp.lapply (R := ℂ) i.2 ∘ₗ (bX i.1).repr.toLinearMap ∘ₗ
        DirectSum.component ℂ ℕ (fun q => Hℂ (TopCat.of (ComplexPoint X.over)) q) i.1)
      P.source.primary pt hpt hoff).2 β.val (hD β) n k
    refine h1.trans (Eq.trans ?_ h2)
    rw [finiteSliceBaseMap_apply]
    exact if_congr Iff.rfl rfl rfl
  · have hl : ((β, k) : Λ × ℤ) ∉ Set.range scale := by
      rintro ⟨l, hl⟩
      exact hk ⟨l.2, (congrArg Prod.snd hl).symm⟩
    rw [hoff _ m hl]
    have h1 : ¬(((β, k) : Λ × ℤ) = 0 ∧ m = 0) := fun h' => hk (by
      rw [show k = 0 from congrArg Prod.snd h'.1]
      exact dvd_zero _)
    have h2 : ¬(((β, k) : Λ × ℤ) = (0, -stride) ∧ m = 0) := fun h' => hk (by
      rw [show k = -stride from congrArg Prod.snd h'.1]
      exact (dvd_refl stride).neg_right)
    dsimp only [shift]
    rw [ite_eq_right h1, ite_eq_right h2, sub_zero]
  · let L : OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ →ₗ[ℂ] ℂ :=
      Finsupp.lapply (R := ℂ) i.2 ∘ₗ (bZ i.1).repr.toLinearMap ∘ₗ
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap cn.2.1.inv)) i.1).hom ∘ₗ
        DirectSum.component ℂ ℕ (fun q => Hℂ (TopCat.of (ComplexPoint cn.1.over)) q) i.1
    have h1 := hcoeff.2.2 j i β n k
    have h2 := finiteSlice_restriction_shift parity coords L ((P.center j).primary (β.val, k))
      (β.val = 0 ∧ k = 0) (β.val = 0 ∧ k = -1) (hj j)
      ((((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) •
        (1 : OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ)) n
    have h3 : ∀ m, pt (β.val, stride * k) m = (P.center j).primary (β.val, k) m +
        ((if (β.val = 0 ∧ k = 0) ∧ m = 0 then hj j else 0) -
          (if (β.val = 0 ∧ k = -1) ∧ m = 0 then (((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) •
            (1 : OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ) else 0)) := by
      intro m
      have e1 : (scale (β.val, k) = 0) ↔ (β.val = 0 ∧ k = 0) := by
        constructor
        · intro h'
          exact ⟨congrArg Prod.fst h', (mul_eq_zero.mp (congrArg Prod.snd h')).resolve_left hst.ne'⟩
        · rintro ⟨h', rfl⟩
          exact Prod.ext h' (mul_zero _)
      have e2 : (scale (β.val, k) = (0, -stride)) ↔ (β.val = 0 ∧ k = -1) := by
        constructor
        · intro h'
          have h4 : stride * k = -stride := congrArg Prod.snd h'
          exact ⟨congrArg Prod.fst h', mul_left_cancel₀ hst.ne' (by rw [h4, mul_neg_one])⟩
        · rintro ⟨h', rfl⟩
          exact Prod.ext h' (mul_neg_one _)
      exact (hpt (β.val, k) m).trans (congrArg₂ (· + ·) rfl (congrArg₂ (· - ·)
        (if_congr (and_congr_left' e1) rfl rfl) (if_congr (and_congr_left' e2) rfl rfl)))
    refine h1.trans (Eq.trans ?_ (h2.trans ?_))
    · rw [finiteSliceCenterMap_def]
      refine congrArg L (congrArg₂ (· - ·) (congrArg₂ (· + ·) rfl ?_) ?_)
      · exact ite_iff and_assoc.symm _ _
      · exact ite_iff and_assoc.symm _ _
    · refine congrArg (fun f => finiteSliceRestrictionCoefficient parity coords f n) (funext fun m => ?_)
      exact congrArg L (h3 m).symm

end HodgeAtoms
