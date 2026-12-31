module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import TauCeti.RingTheory.NovikovSeries.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_component_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped BigOperators Classical DirectSum TensorProduct MonObj AlgebraicGeometry

namespace HodgeAtoms

open Nodes.«def».proper_numerical_curve_pushforward

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration


set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

section
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] oneCycleGroup

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)

set_option cleanup.letToHave false in
/-- The coefficientwise statement on the native Novikov rings. -/
def IritaniInfinityNovikovKernel
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hgeom : g = masterDegenerationGeometryStandard gKir) : Prop :=
  let XP1 : Over Base := X.over ⊗ Pline
  let hpr1 : IsProper (fst X.over Pline).left := by
    change IsProper (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) Base))
    infer_instance
  let hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst X.over Pline)]
    infer_instance
  let hphiHat : IsProper DeformationCenter[X.over,I].blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let W : Over Base := Over.mk (DeformationCenter[X.over,I].blowUpπ ≫ XP1.hom)
  let hW : IsProper W.hom := inferInstanceAs (IsProper (DeformationCenter[X.over,I].blowUpπ ≫ XP1.hom))
  let infW : X.over ⟶ W :=
    Over.homMk (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) (by
      change (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) ≫
        DeformationCenter[X.over,I].blowUpπ ≫ XP1.hom = X.over.hom
      rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left,
        ← masterBlowup_hom]
      exact Over.w g.infinityComponent)
  let hInfProper : IsProper infW.left := by
    let : IsProper (infW.left ≫ W.hom) := by
      rw [show infW.left ≫ W.hom = X.over.hom from Over.w infW]
      infer_instance
    exact IsProper.of_comp infW.left W.hom
  let iXPush := properNumericalCurvePushforward infW.left (Over.w infW)
  let lat := equivariantCurveLattice ℂ X.over I r hr hcodim (standardProjectiveLineScalingAction Base) g

  let coord := lat.1.2.1
  let MW := effectiveNumericalCurveClasses W.hom
  let MX := effectiveNumericalCurveClasses X.over.hom
  (∀ d, coord (iXPush d) = (d, 0)) ∧
  (∃ heff : (∀ d : MX, iXPush d.val ∈ MW),
    let infinityInclusion : MX →+ MW := (iXPush.comp MX.subtype).codRestrict MW heff
    Function.Injective infinityInclusion ∧
    (∀ δ : MW, δ ∈ Set.range infinityInclusion ↔
      (coord δ.val).2 0 = 0 ∧ (coord δ.val).2 1 = 0) ∧
    (∀ (K : Type*) [Ring K] [Algebra ℂ K] (E : MW →+ ℝ),
      let hw : ∃ c > (0 : ℝ), ∀ d, E (infinityInclusion d) = c * (E.comp infinityInclusion) d :=
        ⟨1, zero_lt_one, fun _ => (one_mul _).symm⟩
      let inc := TauCeti.NovikovSeries.mapRingHom (N := E.comp infinityInclusion) (N' := E) (RingHom.id K) infinityInclusion hw
      Function.Injective inc ∧
      (∀ d, inc (TauCeti.NovikovSeries.single d (1 : K)) =
        TauCeti.NovikovSeries.single (infinityInclusion d) (1 : K)) ∧
      ∀ F : TauCeti.NovikovSeries K MW E, F ∈ Set.range inc ↔
        (∀ δ : MW, (coord δ.val).2 0 • F.coeff δ = 0) ∧
        (∀ δ : MW, ((coord δ.val).2 1 + (coord δ.val).2 2) • F.coeff δ = 0)))

/-- The completed joint kernel via the actual proper inclusion at infinity. -/
@[blueprint "iritani_infinity_novikov_kernel"]
theorem iritaniInfinityNovikovKernel
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hgeom : g = masterDegenerationGeometryStandard gKir):
    IritaniInfinityNovikovKernel X I r hr hcodim g gKir hgeom := by
  unfold IritaniInfinityNovikovKernel
  intro XP1 hpr1 hXP1 hphiHat W hW infW hInfProper iXPush lat coord MW MX
  have hiCoord : ∀ d, coord (iXPush d) = (d, 0) := by
    intro d
    have h : (equivariantCurveLattice ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).1.2.1 (iXPush d) = (d, 0) :=
      (kirwanFixedComponentCoordinates X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).1 d
    exact h
  have hcInj : Function.Injective coord :=
    BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g
  have h2 (δ : _) : (coord δ).2 2 = 0 := rfl
  have hfst (δ : _) : (coord δ).1 =
      properNumericalCurvePushforward (fst X.over Pline).left (Over.w (fst X.over Pline))
        (properNumericalCurvePushforward DeformationCenter[X.over, I].blowUpπ rfl δ) := rfl
  have heff (δ : _) (hδ : δ ∈ MW) : (coord δ).1 ∈ MX := by
    letI := hpr1
    letI := hphiHat
    rw [hfst δ]
    apply SourceMapInjective.properPushforward_mem_effective
    exact SourceMapInjective.properPushforward_mem_effective
      DeformationCenter[X.over, I].blowUpπ rfl hδ
  have hzero (δ : _) (hx : (coord δ).2 0 = 0) (hy : (coord δ).2 1 = 0) :
      coord δ = ((coord δ).1, 0) := by
    refine Prod.ext rfl (funext fun k => ?_)
    fin_cases k
    · exact hx
    · exact hy
    · exact h2 δ
  have hsupport (δ : _) (hδ : δ ∈ MW) :
      (coord δ).2 0 = 0 ∧ (coord δ).2 1 = 0 ↔ ∃ d ∈ MX, iXPush d = δ := by
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨(coord δ).1, heff δ hδ, hcInj ((hiCoord _).trans (hzero δ hx hy).symm)⟩
    · rintro ⟨d, _, rfl⟩
      rw [hiCoord]
      exact ⟨rfl, rfl⟩
  have hinjPush : Function.Injective iXPush := by
    intro a b h
    have hh := congrArg (fun δ => (coord δ).1) h
    simpa only [hiCoord] using hh
  have heffMX : ∀ d : MX, iXPush d.val ∈ MW := by
    intro d
    letI := hInfProper
    exact SourceMapInjective.properPushforward_mem_effective infW.left (Over.w infW) d.property
  refine ⟨hiCoord, heffMX, ?_⟩
  intro infinityInclusion
  have hinjInc : Function.Injective infinityInclusion := by
    intro a b h
    apply Subtype.ext
    apply hinjPush
    have hv := congrArg Subtype.val h
    exact hv
  have hrange : ∀ δ : MW, δ ∈ Set.range infinityInclusion ↔
      (coord δ.val).2 0 = 0 ∧ (coord δ.val).2 1 = 0 := by
    intro δ
    constructor
    · rintro ⟨d, rfl⟩
      have h := hiCoord d.val
      exact ⟨congrFun (congrArg Prod.snd h) 0, congrFun (congrArg Prod.snd h) 1⟩
    · intro h
      obtain ⟨d, hd, hdEq⟩ := (hsupport δ.val δ.property).mp h
      refine ⟨⟨d, hd⟩, ?_⟩
      apply Subtype.ext
      exact hdEq
  refine ⟨hinjInc, hrange, ?_⟩
  intro K _ _ E hw inc
  have intkill : ∀ {n : ℤ} {x : K}, n ≠ 0 → n • x = 0 → x = 0 := by
    intro n x hn h
    have hC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hsmul : (n : ℂ) • x = 0 := by
      rw [Int.cast_smul_eq_zsmul]
      exact h
    rcases smul_eq_zero.mp hsmul with h0 | h0
    · exact absurd h0 hC
    · exact h0
  have hon (b : TauCeti.NovikovSeries K MX (E.comp infinityInclusion)) (d : MX) :
      (inc b).coeff (infinityInclusion d) = b.coeff d := by
    change (TauCeti.NovikovSeries.mapRingHom (RingHom.id K) infinityInclusion hw b).coeff
      (infinityInclusion d) = b.coeff d
    rw [TauCeti.NovikovSeries.mapRingHom_apply]
    exact TauCeti.NovikovSeries.coeff_map_of_injective (RingHom.id K).toAddMonoidHom
      infinityInclusion hw hinjInc b d
  have hoff (b : TauCeti.NovikovSeries K MX (E.comp infinityInclusion)) {δ : MW}
      (hδ : δ ∉ Set.range infinityInclusion) : (inc b).coeff δ = 0 := by
    change (TauCeti.NovikovSeries.mapRingHom (RingHom.id K) infinityInclusion hw b).coeff δ = 0
    rw [TauCeti.NovikovSeries.mapRingHom_apply]
    exact TauCeti.NovikovSeries.coeff_map_eq_zero_of_notMem_range
      (RingHom.id K).toAddMonoidHom infinityInclusion hw b hδ
  have hinjNov : Function.Injective inc :=
    TauCeti.NovikovSeries.mapRingHom_injective (RingHom.id K) infinityInclusion hw
      Function.injective_id hinjInc
  have hsingle (d : MX) : inc (TauCeti.NovikovSeries.single d (1 : K)) =
      TauCeti.NovikovSeries.single (infinityInclusion d) (1 : K) := by
    change (TauCeti.NovikovSeries.mapRingHom (RingHom.id K) infinityInclusion hw
      (TauCeti.NovikovSeries.single d (1 : K))) =
        TauCeti.NovikovSeries.single (infinityInclusion d) (1 : K)
    rw [TauCeti.NovikovSeries.mapRingHom_apply, TauCeti.NovikovSeries.map_single]
    simp
  have hrangeNov : ∀ F : TauCeti.NovikovSeries K MW E, F ∈ Set.range inc ↔
      (∀ δ : MW, (coord δ.val).2 0 • F.coeff δ = 0) ∧
        (∀ δ : MW, ((coord δ.val).2 1 + (coord δ.val).2 2) • F.coeff δ = 0) := by
    intro F
    constructor
    · rintro ⟨b, rfl⟩
      constructor
      · intro δ
        by_cases hδ : δ ∈ Set.range infinityInclusion
        · obtain ⟨d, rfl⟩ := hδ
          have hz : (coord (infinityInclusion d).val).2 0 = 0 := by
            have h := hiCoord d.val
            exact congrFun (congrArg Prod.snd h) 0
          rw [hz]
          simp
        · rw [hoff b hδ]
          simp
      · intro δ
        by_cases hδ : δ ∈ Set.range infinityInclusion
        · obtain ⟨d, rfl⟩ := hδ
          have hz1 : (coord (infinityInclusion d).val).2 1 = 0 := by
            have h := hiCoord d.val
            exact congrFun (congrArg Prod.snd h) 1
          have hz2 : (coord (infinityInclusion d).val).2 2 = 0 :=
            h2 (infinityInclusion d).val
          rw [hz1, hz2]
          simp
        · rw [hoff b hδ]
          simp
    · intro hker
      let b : TauCeti.NovikovSeries K MX (E.comp infinityInclusion) :=
        { coeff := fun d => F.coeff (infinityInclusion d)
          finite_lt := fun C => (F.finite_lt C).preimage hinjInc.injOn }
      refine ⟨b, ?_⟩
      apply TauCeti.NovikovSeries.ext
      intro δ
      by_cases hδ : δ ∈ Set.range infinityInclusion
      · obtain ⟨d, rfl⟩ := hδ
        exact hon b d
      · have hF0 : F.coeff δ = 0 := by
          by_contra hc
          have h0 : (coord δ.val).2 0 = 0 := by
            by_contra hne
            exact hc (intkill hne (hker.1 δ))
          have hsum : (coord δ.val).2 1 + (coord δ.val).2 2 = 0 := by
            by_contra hne
            exact hc (intkill hne (hker.2 δ))
          have h1 : (coord δ.val).2 1 = 0 := by
            have h2' := h2 δ.val
            rw [h2', add_zero] at hsum
            exact hsum
          obtain ⟨d, hd, hdEq⟩ := (hsupport δ.val δ.property).mp ⟨h0, h1⟩
          apply hδ
          refine ⟨⟨d, hd⟩, ?_⟩
          apply Subtype.ext
          exact hdEq
        exact (hoff b hδ).trans hF0.symm
  exact ⟨hinjNov, hsingle, hrangeNov⟩

end

end HodgeAtoms
