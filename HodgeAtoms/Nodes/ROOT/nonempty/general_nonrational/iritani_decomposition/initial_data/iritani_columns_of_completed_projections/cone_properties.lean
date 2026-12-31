module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_component_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.exceptional_cone_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.blowup_pair_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing.api
import Hironaka.Resolution.Algebraic.Kol07.Thm36.RelativeDimensionConstancy
import Oka.AlgebraicGeometry.Modules.Tilde
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_finite_dimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- The blowup Fourier Novikov exponent map lands in `Ct` and has trivial kernel. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.0.HodgeAtoms.iritaniColumns_blowup_cone_inj"]
theorem iritaniColumns_blowup_cone_inj
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    let lat := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice
      ℂ X.over I r hr codimension _ g
    let Ct := lat.2.1.2.2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    (∀ d, ex.2.1 d ∈ Ct) ∧ (∀ d, ex.2.1 d = 0 → d = 0) ∧ ex.2.1 0 = 0 := by
  classical
  dsimp only
  haveI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  haveI : Smooth X.over.hom := X.smooth
  haveI : IsProjective X.over.hom := X.projective
  let lat := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice
    ℂ X.over I r hr codimension _ g
  let QW := lat.2.1.1
  let Ct := lat.2.1.2.2
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let ex := masterFourierNovikovExponents X I r hr codimension g
  have : IsProper I.blowUpπ := by
    have := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  have : IsProper Bl[X.over,I].hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  let XP1 : Over S := X.over ⊗ Pline
  have : IsProper (fst X.over Pline).left := by
    change IsProper (Limits.pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  have : IsProper XP1.hom := by
    rw [← Over.w (fst X.over Pline)]
    infer_instance
  have : IsProper C[X.over,I].blowUpπ := by
    have := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let Wover : Over S := Over.mk (C[X.over,I].blowUpπ ≫ XP1.hom)
  have hWover : IsProper Wover.hom := inferInstanceAs (IsProper (C[X.over,I].blowUpπ ≫ XP1.hom))
  let infW : X.over ⟶ Wover :=
    Over.homMk (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) (by
      change (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) ≫
        C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom = X.over.hom
      rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left, ← masterBlowup_hom]
      exact Over.w g.infinityComponent)
  let spW : Bl[X.over,I] ⟶ Wover :=
    Over.homMk (g.special.left ≫ eqToHom (masterBlowup_left X.over I)) (by
      change (g.special.left ≫ eqToHom (masterBlowup_left X.over I)) ≫
        C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom = Bl[X.over,I].hom
      rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left, ← masterBlowup_hom]
      exact Over.w g.special)
  have : IsProper infW.left := by
    have : IsProper (infW.left ≫ Wover.hom) := by
      rw [show infW.left ≫ Wover.hom = X.over.hom from Over.w infW]
      infer_instance
    exact IsProper.of_comp infW.left Wover.hom
  have : IsProper spW.left := by
    have : IsProper (spW.left ≫ Wover.hom) := by
      rw [show spW.left ≫ Wover.hom = Bl[X.over,I].hom from Over.w spW]
      infer_instance
    exact IsProper.of_comp spW.left Wover.hom
  let phiPush := HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward
    I.blowUpπ (rfl : I.blowUpπ ≫ X.over.hom = Bl[X.over,I].hom)
  let excDegree := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient
    Bl[X.over,I].hom g.ordinaryCartier.toInvertibleSheaf.dual
  obtain ⟨hcX, hcXt⟩ := kirwanFixedComponentCoordinates X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
  obtain ⟨jXt, hjXt, hjXt_inj, _, _, hjXt_mem⟩ := exceptionalConeCoordinates QW phiPush excDegree
  have hex_eq : ∀ d : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses Xt.structureMap,
      ex.2.1 d = jXt d.val := by
    intro d
    exact (masterFourierNovikovExponents_blowup_apply X I r hr codimension g d).trans (hjXt d.val).symm
  have hex_mem : ∀ d, ex.2.1 d ∈ Ct := fun d => by
    rw [hex_eq d]
    refine hjXt_mem d.val ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [← hcXt d.val]
      exact ⟨_, SourceMapInjective.properPushforward_mem_effective spW.left (Over.w spW) d.property, rfl⟩
    · rw [← hcX (phiPush d.val)]
      exact ⟨_, SourceMapInjective.properPushforward_mem_effective infW.left (Over.w infW)
        (SourceMapInjective.properPushforward_mem_effective I.blowUpπ rfl d.property), rfl⟩
  have hpair : Function.Injective (fun x => (phiPush x, excDegree x)) :=
    blowupPushforwardExceptionalDegree_injective X I r hr codimension g
  have hex_eq_zero : ∀ d, ex.2.1 d = 0 → d = 0 := by
    intro d hd
    apply Subtype.ext
    apply hjXt_inj hpair
    change jXt d.val = jXt 0
    rw [← hex_eq d, hd, map_zero]
  have hex_zero : ex.2.1 0 = 0 := by
    rw [hex_eq 0]; exact map_zero jXt
  exact ⟨hex_mem, hex_eq_zero, hex_zero⟩

/-- Cone geometry on `QW = lat.2.1.1` and `Ct = lat.2.1.2.2` for
`lat = equivariantCurveLattice ℂ X.over I r hr codimension _ g` (so
`Ct = QW ⊔ closure {(0, ![0,1,-1])} ⊔ closure {(0, ![0,0,1])}`), with
`q = qExponent NX = (0, ![0, 1, -1])`, together with uniqueness of the blowup ordinary
Fourier solution along multiples of `q` under support of `τ`, `vt`, `bt` in `Ct` and
arbitrary constant primary term. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.0.HodgeAtoms.iritaniColumns_cone_properties"]
theorem iritaniColumns_cone_properties
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleW : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.AmpleRealDivisorClass C[X.over,I].blowUp) :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    let lat := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice
      ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let Ct := lat.2.1.2.2
    let q := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.qExponent
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup X.over.left ⧸
        (⨅ L : InvertibleSheaf X.over.left,
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing X.over.hom L).ker))
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let ex := masterFourierNovikovExponents X I r hr codimension g
    (∀ k : ℤ, k < 0 → k • q ∉ Ct) ∧
    (∀ k : ℕ, 1 ≤ k → ((0, ![-(k : ℤ), (k : ℤ), 0]) : _ × (Fin 3 → ℤ)) ∉ QW) ∧
    (∀ d ∈ QW, d ≠ 0 → -d ∉ Ct) ∧
    ∀ {J : Type} [LinearOrder J] (bulkDegree : J → ℤ)
      (τ : (_ × (Fin 3 → ℤ)) → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (vt : (_ × (Fin 3 → ℤ)) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
      (bt : (_ × (Fin 3 → ℤ)) → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (κ : OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ),
      (∀ l m, l ∉ Ct → τ l m = 0) →
      (∀ l m, l ∉ Ct → vt l m = 0 ∧ ∀ z, bt l m z = 0) →
      OrdinaryFourierSolutionValue Xt bulkDegree ex.2.1 (fun _ => 1) τ vt bt →
      (∀ (j z : ℕ), bt ((j : ℤ) • q) 0 (z : ℤ) = if j = 0 ∧ z = 0 then κ else 0) →
      ∀ k : ℤ, vt (k • q) 0 = if k = 0 then Polynomial.C κ else 0 := by
  classical
  dsimp only
  haveI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  haveI : Smooth X.over.hom := X.smooth
  haveI : IsProjective X.over.hom := X.projective
  let NX := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left,
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing X.over.hom L).ker)
  let Λ := NX × (Fin 3 → ℤ)
  let lat := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice
    ℂ X.over I r hr codimension _ g
  let QW : AddSubmonoid Λ := lat.2.1.1
  let Ct : AddSubmonoid Λ := lat.2.1.2.2
  let q : Λ := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.qExponent NX
  have hq_eq : q = (0, ![0, 1, -1]) := by
    ext
    · rfl
    · rename_i i
      fin_cases i <;> rfl
  let XP1 : Over S := X.over ⊗ Pline
  haveI : IsProper (fst X.over Pline).left := by
    change IsProper (Limits.pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  haveI : IsProper XP1.hom := by
    rw [← Over.w (fst X.over Pline)]
    infer_instance
  haveI : IsProper C[X.over,I].blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := C[X.over,I].blowUpπ ≫ XP1.hom
  haveI : IsProper w := inferInstance
  -- Energy functional on `QW` via injectivity of `lat.1.2.1`.
  have hcoord_inj : Function.Injective lat.1.2.1 :=
    BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr codimension _ g
  have hposW := (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite w ampleW).1
  have hQW_z2 : ∀ l ∈ QW, l.2 2 = 0 := by
    rintro l ⟨δ, _, hδ⟩
    change l.2 2 = 0
    rw [← hδ]
    rfl
  have hchoose_eq : ∀ {l : Λ} (hl : l ∈ QW), lat.1.2.1 hl.choose = l := fun hl => hl.choose_spec.2
  have hQW_pos : ∀ l : QW, l ≠ 0 →
      0 < HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ampleCurveEnergy w ampleW l.property.choose := by
    intro l hl
    have hmem : l.property.choose ∈ HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses w :=
      l.property.choose_spec.1
    have hne : (⟨l.property.choose, hmem⟩ : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses w) ≠ 0 := by
      intro h0
      apply hl
      apply Subtype.ext
      have hδ0 : l.property.choose = 0 := congrArg Subtype.val h0
      change l.val = 0
      rw [← hchoose_eq l.property, hδ0, map_zero]
    exact hposW ⟨l.property.choose, hmem⟩ hne
  have hQW_energy_add : ∀ (a b : Λ) (ha : a ∈ QW) (hb : b ∈ QW),
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ampleCurveEnergy w ampleW (QW.add_mem ha hb).choose =
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ampleCurveEnergy w ampleW ha.choose +
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ampleCurveEnergy w ampleW hb.choose := by
    intro a b ha hb
    have hδ : (QW.add_mem ha hb).choose = ha.choose + hb.choose := by
      apply hcoord_inj
      rw [map_add, hchoose_eq (QW.add_mem ha hb), hchoose_eq ha, hchoose_eq hb]
    rw [hδ, map_add]
  have hQW_energy_nonneg : ∀ (a : Λ) (ha : a ∈ QW),
      0 ≤ HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ampleCurveEnergy w ampleW ha.choose := by
    intro a ha
    by_cases h0 : (⟨a, ha⟩ : QW) = 0
    · have hδ : ha.choose = 0 := by
        apply hcoord_inj
        rw [hchoose_eq ha, map_zero]
        exact congrArg Subtype.val h0
      rw [hδ, map_zero]
    · exact (hQW_pos ⟨a, ha⟩ h0).le
  have hQW_add_eq_zero : ∀ a ∈ QW, ∀ b ∈ QW, a + b = 0 → a = 0 ∧ b = 0 := by
    intro a ha b hb hab
    have hsum0 : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ampleCurveEnergy w ampleW (QW.add_mem ha hb).choose = 0 := by
      have hδ : (QW.add_mem ha hb).choose = 0 := by
        apply hcoord_inj
        rw [hchoose_eq (QW.add_mem ha hb), hab, map_zero]
      rw [hδ, map_zero]
    rw [hQW_energy_add a b ha hb] at hsum0
    have ha0 := hQW_energy_nonneg a ha
    have hb0 := hQW_energy_nonneg b hb
    constructor
    · by_contra hne
      have hp : 0 < HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ampleCurveEnergy w ampleW ha.choose :=
        hQW_pos ⟨a, ha⟩ (fun h => hne (congrArg Subtype.val h))
      linarith
    · by_contra hne
      have hp : 0 < HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ampleCurveEnergy w ampleW hb.choose :=
        hQW_pos ⟨b, hb⟩ (fun h => hne (congrArg Subtype.val h))
      linarith
  have hFib := BlowupCoefficientRings.blowupFiberClasses_mem_qW ℂ X.over I r hr codimension _ g
  -- Projection `πRaw (d, v) = (d, ![v 0, v 1 + v 2, 0])` mapping `Ct` into `QW`.
  let πRaw : Λ →+ Λ :=
    { toFun := fun l => (l.1, ![l.2 0, l.2 1 + l.2 2, 0])
      map_zero' := by
        ext
        · rfl
        · rename_i i; fin_cases i <;> simp
      map_add' := fun a b => by
        ext
        · rfl
        · rename_i i
          fin_cases i
          · rfl
          · change (a.2 1 + b.2 1) + (a.2 2 + b.2 2) = (a.2 1 + a.2 2) + (b.2 1 + b.2 2)
            ring
          · rfl }
  have hπ_QW : ∀ l ∈ QW, πRaw l = l := by
    intro l hl
    have hz := hQW_z2 l hl
    ext
    · rfl
    · rename_i i; fin_cases i <;> simp [πRaw, hz]
  have hπ_q : πRaw (0, ![0, 1, -1]) = 0 := by
    ext
    · rfl
    · rename_i i; fin_cases i <;> simp [πRaw]
  have hπ_S : πRaw (0, ![0, 0, 1]) = (0, ![0, 1, 0]) := by
    ext
    · rfl
    · rename_i i; fin_cases i <;> simp [πRaw]
  -- Decomposition of elements of `Ct`: `l = a + m • q + n • (0, ![0, 0, 1])` with `a ∈ QW`, `m n : ℕ`.
  have hCt_decomp : ∀ l ∈ Ct, ∃ a ∈ QW, ∃ m n : ℕ,
      l = a + (m : ℤ) • (0, ![0, 1, -1]) + (n : ℤ) • (0, ![0, 0, 1]) := by
    intro l hl
    have hsub : Ct = QW ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, 0, 1])} := rfl
    rw [hsub] at hl
    obtain ⟨u, hu, v, hv, rfl⟩ := AddSubmonoid.mem_sup.mp hl
    obtain ⟨a, ha, w₁, hw₁, rfl⟩ := AddSubmonoid.mem_sup.mp hu
    obtain ⟨m, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hw₁
    obtain ⟨n, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hv
    exact ⟨a, ha, m, n, by rw [natCast_zsmul, natCast_zsmul]⟩
  have hπ_Ct_mem : ∀ l ∈ Ct, πRaw l ∈ QW := by
    intro l hl
    obtain ⟨a, ha, m, n, rfl⟩ := hCt_decomp l hl
    rw [map_add, map_add, map_zsmul, map_zsmul, hπ_QW a ha, hπ_q, smul_zero, add_zero, hπ_S, natCast_zsmul]
    exact QW.add_mem ha (QW.nsmul_mem hFib.2 n)
  have hπ_Ct_zero : ∀ l ∈ Ct, πRaw l = 0 → ∃ m : ℕ, l = (m : ℤ) • q := by
    intro l hl h0
    obtain ⟨a, ha, m, n, rfl⟩ := hCt_decomp l hl
    rw [map_add, map_add, map_zsmul, map_zsmul, hπ_QW a ha, hπ_q, smul_zero, add_zero, hπ_S] at h0
    have hn_mem : (n : ℤ) • ((0, ![0, 1, 0]) : Λ) ∈ QW := by
      rw [natCast_zsmul]
      exact QW.nsmul_mem hFib.2 n
    obtain ⟨ha0, hn0⟩ := hQW_add_eq_zero a ha _ hn_mem h0
    have hn_eq : n = 0 := by
      have h1 := congrFun (congrArg Prod.snd hn0) 1
      simp at h1
      exact h1
    subst ha0; subst hn_eq
    refine ⟨m, ?_⟩
    rw [hq_eq, Nat.cast_zero, zero_zsmul, zero_add, add_zero]
  have h1_neg : ∀ k : ℤ, k < 0 → k • q ∉ Ct := by
    intro k hk hmem
    have hπ0 : πRaw (k • q) = 0 := by
      rw [hq_eq, map_zsmul, hπ_q, smul_zero]
    obtain ⟨m, hm⟩ := hπ_Ct_zero (k • q) hmem hπ0
    have hcoord1 := congrFun (congrArg Prod.snd hm) 1
    rw [hq_eq] at hcoord1
    change k * 1 = (m : ℤ) * 1 at hcoord1
    omega
  have h2_strict : ∀ k : ℕ, 1 ≤ k → ((0, ![-(k : ℤ), (k : ℤ), 0]) : Λ) ∉ QW := by
    intro k hk hmem
    have hpos_mem : (k : ℤ) • ((0, ![1, -1, 0]) : Λ) ∈ QW := by
      rw [natCast_zsmul]
      exact QW.nsmul_mem hFib.1 k
    have hsum0 : ((0, ![-(k : ℤ), (k : ℤ), 0]) : Λ) + (k : ℤ) • ((0, ![1, -1, 0]) : Λ) = 0 := by
      ext
      · simp
      · rename_i i; fin_cases i <;> simp
    have hzero := (hQW_add_eq_zero _ hmem _ hpos_mem hsum0).1
    have h1 := congrFun (congrArg Prod.snd hzero) 1
    simp at h1
    omega
  have h3_negQW : ∀ d ∈ QW, d ≠ 0 → -d ∉ Ct := by
    intro d hd hne hmem
    have hπ_mem : πRaw (-d) ∈ QW := hπ_Ct_mem (-d) hmem
    rw [map_neg, hπ_QW d hd] at hπ_mem
    have h0 := (hQW_add_eq_zero d hd (-d) hπ_mem (add_neg_cancel d)).1
    exact hne h0
  refine ⟨h1_neg, h2_strict, h3_negQW, ?_⟩
  -- Part 4: Strong induction on `k : ℕ` for `OrdinaryFourierSolutionValue`.
  intro J _ bulkDegree τ vt bt κ hτ_supp hvt_supp hsol hbt
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let ex := masterFourierNovikovExponents X I r hr codimension g
  obtain ⟨hex_mem, hex_eq_zero, hex_zero⟩ := iritaniColumns_blowup_cone_inj X I r hr codimension g
  -- Build a finite homogeneous `ℂ`-basis of `OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ`.
  let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
  have hQ := finiteDimensional_smoothProjectiveTotalRationalBetti Xt.over
    (by change Nonempty Xt.scheme; infer_instance)
  have hC := Module.Finite.equiv (smoothProjectiveTotalBettiCoefficientComparison Xt.over).1
  have : FiniteDimensional ℂ HT :=
    Module.Finite.equiv (DirectSum.congrLinearEquiv fun n =>
      (actualComplexPointSingularCohomologyULiftIso Xt.over ℂ n).toLinearEquiv)
  let tHom : Set HT := {x | ∃ (n : ℕ) (y : Hℂ (TopCat.of (ComplexPoint Xt.over)) n), x = DirectSum.of _ n y}
  have htspan : ⊤ ≤ Submodule.span ℂ tHom := fun x _ =>
    DirectSum.induction_on x (Submodule.zero_mem _)
      (fun n y => Submodule.subset_span ⟨n, y, rfl⟩)
      (fun _ _ ha hb => Submodule.add_mem _ ha hb)
  have h0li : LinearIndepOn ℂ id (∅ : Set HT) := linearIndepOn_empty ℂ id
  let Bset : Set HT := h0li.extend (Set.empty_subset tHom)
  have hBli : LinearIndepOn ℂ id Bset := h0li.linearIndepOn_extend (Set.empty_subset tHom)
  have hBt : Bset ⊆ tHom := h0li.extend_subset (Set.empty_subset tHom)
  have hBspan : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : Bset → HT)) := by
    rw [Subtype.range_coe]
    exact htspan.trans (Submodule.span_le.mpr (h0li.subset_span_extend (Set.empty_subset tHom)))
  let bRaw : Module.Basis Bset ℂ HT := Module.Basis.mk hBli.linearIndependent hBspan
  have : Finite Bset := Module.Finite.finite_basis bRaw
  obtain ⟨M, ⟨eIdx⟩⟩ := Finite.exists_equiv_fin Bset
  let bFin : Module.Basis (Fin M) ℂ HT := bRaw.reindex eIdx
  have hbMem : ∀ a : Fin M, bFin a ∈ tHom := fun a => by
    dsimp only [bFin, bRaw]
    rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
    exact hBt (eIdx.symm a).property
  let degFin : Fin M → ℕ := fun a => (hbMem a).choose
  have hbHom : ∀ a : Fin M, ∃ c, bFin a = DirectSum.of _ (degFin a) c := fun a => (hbMem a).choose_spec
  obtain ⟨B, cor, _, hSolEval⟩ := (ordinaryFourierSolutionValue_def Xt bulkDegree ex.2.1
    (fun _ => 1) τ vt bt).mp hsol
  have hEval := hSolEval M bFin degFin hbHom
  -- Sum of elements of `Ct` summing to `k • q` forces each summand to be `m_i • q`.
  have hList_mem_Ct : ∀ (L : List Λ), (∀ x ∈ L, x ∈ Ct) → L.sum ∈ Ct := by
    intro L hL
    induction L with
    | nil => exact Ct.zero_mem
    | cons x xs ih =>
      simp only [List.sum_cons]
      exact Ct.add_mem (hL x (by simp)) (ih fun y hy => hL y (by simp [hy]))
  have hList_π_zero : ∀ (L : List Λ), (∀ x ∈ L, x ∈ Ct) → πRaw L.sum = 0 →
      ∀ x ∈ L, ∃ m : ℕ, x = (m : ℤ) • q := by
    intro L hL h0
    induction L with
    | nil => intro x hx; simp at hx
    | cons x xs ih =>
      simp only [List.sum_cons, map_add] at h0
      have hxCt : x ∈ Ct := hL x (by simp)
      have hxsCt : xs.sum ∈ Ct := hList_mem_Ct xs (fun y hy => hL y (by simp [hy]))
      obtain ⟨hx0, hxs0⟩ := hQW_add_eq_zero _ (hπ_Ct_mem x hxCt) _ (hπ_Ct_mem xs.sum hxsCt) h0
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hπ_Ct_zero y hxCt hx0
      · exact ih (fun z hz => hL z (by simp [hz])) hxs0 y hy'
  -- Strong induction on `k : ℕ`: `vt (k • q) 0 = if k = 0 then C κ else 0`.
  have hnat : ∀ k : ℕ, vt ((k : ℤ) • q) 0 = if k = 0 then Polynomial.C κ else 0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      apply Polynomial.ext
      intro z
      have hcoeff : ∀ t z : ℕ,
          (vt ((k : ℤ) • q) 0).natDegree < z + t →
          (vt ((k : ℤ) • q) 0).coeff z = if k = 0 ∧ z = 0 then κ else 0 := by
        intro t
        induction t with
        | zero =>
          intro z hz
          have hz0 : z ≠ 0 := by omega
          have hzero : (vt ((k : ℤ) • q) 0).coeff z = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hz)
          rw [if_neg (by simp only [hz0, and_false, not_false_eq_true])]; exact hzero
        | succ t ihz =>
          intro z hz
          have hbt_kz := (hEval ((k : ℤ) • q) 0 (z : ℤ)).2
          have hbt_val := hbt k z
          let D_Xt := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses Xt.structureMap
          let S_Xt := Λ × (J →₀ ℕ)
          let term : D_Xt × ℕ × Fin M × S_Xt × List (Fin M × S_Xt) → HT := fun t => Id.run do
            let (d, kdeg, a, vIndex, factors) := t
            let labels := factors.map Prod.fst
            let positions := factors.map Prod.snd
            let blocks := vIndex :: positions
            if ex.2.1 d + (blocks.map Prod.fst).sum ≠ (k : ℤ) • q ∨ (blocks.map Prod.snd).sum ≠ 0 ∨
                (kdeg : ℤ) < (z : ℤ) ∨ ¬ labels.Pairwise (· ≤ ·) ∨
                (∃ j, Odd (bulkDegree j) ∧ 1 < (0 : J →₀ ℕ) j) then return 0
            let word := blocks.flatMap fun x => x.2.toMultiset.sort
            let sign : ℂ := bulkKoszulSign bulkDegree word.get
            let coeff := ((bFin.repr ((vt vIndex.1 vIndex.2).coeff kdeg)) a) *
              (factors.map fun x => bFin.repr (τ x.2.1 x.2.2) x.1).prod
            let powers := (labels : Multiset (Fin M)).toFinsupp
            let odd (j : Fin M) := decide (degFin j % 2 = 1)
            return (sign * (1 : ℂ) * coeff) •
              genusZeroFundamentalSolution B bFin odd cor (bFin a) (odd a) d powers ((kdeg : ℤ) - (z : ℤ)).toNat
          have hterm_zero : ∀ t,
              t.1 ≠ 0 ∨ t.2.1 ≠ z ∨ t.2.2.2.1 ≠ ((k : ℤ) • q, 0) ∨ t.2.2.2.2 ≠ [] →
              term t = 0 := by
            rintro ⟨d, kdeg, a, vIndex, factors⟩ hne
            by_contra hnz
            have hcond : ¬ (ex.2.1 d + ((vIndex :: factors.map Prod.snd).map Prod.fst).sum ≠ (k : ℤ) • q ∨
                ((vIndex :: factors.map Prod.snd).map Prod.snd).sum ≠ 0 ∨
                (kdeg : ℤ) < (z : ℤ) ∨ ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
                (∃ j, Odd (bulkDegree j) ∧ 1 < (0 : J →₀ ℕ) j)) := by
              intro hc
              apply hnz
              dsimp only [term, Id.run, bind, pure]
              rw [if_pos hc]
            push_neg at hcond
            rcases hcond with ⟨hl_sum, hm_sum, hk_ge, _, _⟩
            -- Extract `vIndex.2 = 0` and every `x ∈ factors` has `x.2.2 = 0`.
            have hv2 : vIndex.2 = 0 := by
              simp only [List.map_cons, List.sum_cons] at hm_sum
              exact add_eq_zero.mp hm_sum |>.1
            have hfac2 : ∀ x ∈ factors, x.2.2 = 0 := by
              simp only [List.map_cons, List.sum_cons, hv2, zero_add] at hm_sum
              intro x hx
              have hmem_m : x.2.2 ∈ (factors.map Prod.snd).map Prod.snd :=
                List.mem_map.mpr ⟨x.2, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩
              exact List.sum_eq_zero_iff.mp hm_sum x.2.2 hmem_m
            -- Extract nonvanishing of `(vt vIndex.1 0).coeff kdeg` and every `τ x.2.1 0`.
            have hcoeff_nz : ((bFin.repr ((vt vIndex.1 vIndex.2).coeff kdeg)) a) *
                (factors.map fun x => bFin.repr (τ x.2.1 x.2.2) x.1).prod ≠ 0 := by
              intro hc0
              apply hnz
              dsimp only [term, Id.run, bind, pure]
              rw [if_neg (by push_neg; exact ⟨hl_sum, hm_sum, hk_ge, by assumption, by simp⟩)]
              simp [hc0]
            have hv_nz : (vt vIndex.1 0).coeff kdeg ≠ 0 := by
              intro hv0
              apply hcoeff_nz
              rw [hv2, hv0, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_mul]
            have hv_Ct : vIndex.1 ∈ Ct := by
              by_contra hnot
              exact hv_nz (by rw [(hvt_supp vIndex.1 0 hnot).1, Polynomial.coeff_zero])
            have hfac_nz : ∀ x ∈ factors, τ x.2.1 0 ≠ 0 := by
              intro x hx hτx
              apply hcoeff_nz
              have h0_mem : (0 : ℂ) ∈ factors.map (fun y => bFin.repr (τ y.2.1 y.2.2) y.1) := by
                refine List.mem_map.mpr ⟨x, hx, ?_⟩
                rw [hfac2 x hx, hτx, map_zero, Finsupp.coe_zero, Pi.zero_apply]
              rw [List.prod_eq_zero h0_mem, mul_zero]
            have hfac_Ct : ∀ x ∈ factors, x.2.1 ∈ Ct := by
              intro x hx
              by_contra hnot
              exact hfac_nz x hx (hτ_supp x.2.1 0 hnot)
            -- Apply `hList_π_zero` to `[ex.2.1 d, vIndex.1] ++ factors.map (·.2.1)`.
            let L : List Λ := ex.2.1 d :: vIndex.1 :: (factors.map Prod.snd).map Prod.fst
            have hL_sum : L.sum = (k : ℤ) • q := by
              simpa [L, add_assoc] using hl_sum
            have hL_Ct : ∀ y ∈ L, y ∈ Ct := by
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hy
              · exact hex_mem d
              · rcases List.mem_cons.mp hy with rfl | hy
                · exact hv_Ct
                · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
                  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
                  exact hfac_Ct x hx
            have hL_π0 : πRaw L.sum = 0 := by
              rw [hL_sum, hq_eq, map_zsmul, hπ_q, smul_zero]
            have hL_mult := hList_π_zero L hL_Ct hL_π0
            obtain ⟨m₀, hm₀⟩ := hL_mult (ex.2.1 d) (by simp [L])
            obtain ⟨m₁, hm₁⟩ := hL_mult vIndex.1 (by simp [L])
            have hfac_mult : ∀ x ∈ factors, ∃ n : ℕ, x.2.1 = (n : ℤ) • q := by
              intro x hx
              have hmemL : x.2.1 ∈ L := by
                simp only [L, List.mem_cons, List.mem_map]
                exact Or.inr (Or.inr ⟨x.2, ⟨x, hx, rfl⟩, rfl⟩)
              exact hL_mult x.2.1 hmemL
            -- Compare coordinate 1 of `L.sum = k • q`.
            have hsum_nat : m₀ + m₁ + ((factors.map Prod.snd).map (fun p => (p.1.2 1).toNat)).sum = k := by
              have hL_c1 : ∀ (ls : List Λ), ls.sum.2 1 = (ls.map (fun u => u.2 1)).sum := by
                intro ls
                induction ls with
                | nil => rfl
                | cons u us ih =>
                  rw [List.sum_cons, List.map_cons, List.sum_cons, Prod.snd_add, Pi.add_apply, ih]
              have hq1 : ∀ n : ℕ, (((n : ℤ) • q).2 1) = (n : ℤ) := fun n => by
                rw [hq_eq]; change (n : ℤ) * 1 = (n : ℤ); omega
              have htail : ∀ (fs : List (Fin M × S_Xt)),
                  (∀ x ∈ fs, ∃ n : ℕ, x.2.1 = (n : ℤ) • q) →
                  (((fs.map Prod.snd).map Prod.fst).map (fun u : Λ => u.2 1)).sum =
                    (((fs.map Prod.snd).map (fun p => (p.1.2 1).toNat)).sum : ℤ) := by
                intro fs hfs
                induction fs with
                | nil => simp
                | cons x xs ih =>
                  obtain ⟨n, hxn⟩ := hfs x (by simp)
                  simp only [List.map_cons, List.sum_cons, Nat.cast_add]
                  rw [ih (fun y hy => hfs y (by simp [hy])), hxn, hq1 n, Int.toNat_natCast]
              have h1' : (m₀ : ℤ) + ((m₁ : ℤ) +
                  (((factors.map Prod.snd).map (fun p => (p.1.2 1).toNat)).sum : ℤ)) = (k : ℤ) := by
                have h1 := congrFun (congrArg Prod.snd hL_sum) 1
                rw [hL_c1] at h1
                dsimp only [L] at h1
                rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hm₀, hm₁,
                  hq1 m₀, hq1 m₁, hq1 k, htail factors hfac_mult] at h1
                exact h1
              have hcast : ((m₀ + m₁ + ((factors.map Prod.snd).map (fun p => (p.1.2 1).toNat)).sum : ℕ) : ℤ) = (k : ℤ) := by
                push_cast
                rw [List.map_map]
                change (m₀ : ℤ) + (m₁ : ℤ) +
                    (List.map (fun p => ((p.1.2 1).toNat : ℤ)) (List.map Prod.snd factors)).sum = (k : ℤ)
                linarith [h1']
              exact Nat.cast_injective hcast
            -- Case split on `m₁ < k`.
            have hm₁_eq : m₁ = k := by
              by_contra hm₁_ne
              have hm₁_lt : m₁ < k := by omega
              by_cases hm₁0 : m₁ = 0
              · -- `m₁ = 0` and `k > 0`: IH gives `vt 0 0 = C κ`, forcing `kdeg = 0`, `z = 0`, `d = 0`, `factors = []`, contradiction!
                have hvt0 : vt 0 0 = Polynomial.C κ := by
                  have h0 := ih 0 (by omega)
                  simpa using h0
                rw [hm₁, hm₁0, Nat.cast_zero, zero_zsmul, hvt0] at hv_nz
                have hkdeg0 : kdeg = 0 := by
                  by_contra hknz
                  exact hv_nz (by simp [Polynomial.coeff_C, hknz])
                have hz0 : z = 0 := by omega
                have hpow0 : ((kdeg : ℤ) - (z : ℤ)).toNat = 0 := by omega
                have hgfs_nz : genusZeroFundamentalSolution B bFin (fun j => decide (degFin j % 2 = 1)) cor
                    (bFin a) (decide (degFin a % 2 = 1)) d ((factors.map Prod.fst : Multiset (Fin M)).toFinsupp) 0 ≠ 0 := by
                  intro hg0
                  apply hnz
                  dsimp only [term, Id.run, bind, pure]
                  rw [if_neg (by push_neg; exact ⟨hl_sum, hm_sum, hk_ge, by assumption, by simp⟩)]
                  rw [hpow0, hg0, smul_zero]
                have hdp : d = 0 ∧ (factors.map Prod.fst : Multiset (Fin M)).toFinsupp = 0 := by
                  by_contra hnot
                  exact hgfs_nz (by unfold genusZeroFundamentalSolution; dsimp only; exact if_neg hnot)
                have hd0 : d = 0 := hdp.1
                have hm₀0 : m₀ = 0 := by
                  rw [hd0, hex_zero] at hm₀
                  have h1 := congrFun (congrArg Prod.snd hm₀) 1
                  rw [hq_eq] at h1
                  change (0 : ℤ) = (m₀ : ℤ) * 1 at h1
                  omega
                have hfac_nil : factors = [] := by
                  cases factors with
                  | nil => rfl
                  | cons x xs =>
                    have hne0 : ((x.1 :: xs.map Prod.fst : Multiset (Fin M)).toFinsupp) x.1 ≠ 0 := by
                      simp
                    have h0 := congrArg (fun f : Fin M →₀ ℕ => f x.1) hdp.2
                    rw [Finsupp.coe_zero, Pi.zero_apply] at h0
                    exact (hne0 h0).elim
                rw [hm₁0, hm₀0, hfac_nil] at hsum_nat
                simp at hsum_nat
                omega
              · -- `0 < m₁ < k`: IH gives `vt (m₁ • q) 0 = 0`, contradicting `hv_nz`.
                have hvtm := ih m₁ hm₁_lt
                rw [if_neg hm₁0] at hvtm
                rw [hm₁, hvtm, Polynomial.coeff_zero] at hv_nz
                exact hv_nz rfl
            -- Now `m₁ = k`, so `m₀ = 0`, `d = 0`, `factors = []`, `vIndex = (k • q, 0)`, and `kdeg = z`.
            have hm₀0 : m₀ = 0 := by omega
            have hd0 : d = 0 := hex_eq_zero d (by rw [hm₀, hm₀0, Nat.cast_zero, zero_zsmul])
            have hvIndex_eq : vIndex = ((k : ℤ) • q, 0) := Prod.ext (by rw [hm₁, hm₁_eq]) hv2
            have hkdeg_eq : kdeg = z := by
              by_contra hk_ne
              have hzlt : z < kdeg := by omega
              have hzero := ihz kdeg (by omega)
              have hkdeg0 : kdeg ≠ 0 := by omega
              simp only [hkdeg0, and_false, ↓reduceIte] at hzero
              exact hv_nz (by rw [hvIndex_eq, hzero])
            have hfac_nil : factors = [] := by
              have hgfs_nz : genusZeroFundamentalSolution B bFin (fun j => decide (degFin j % 2 = 1)) cor
                  (bFin a) (decide (degFin a % 2 = 1)) d ((factors.map Prod.fst : Multiset (Fin M)).toFinsupp) 0 ≠ 0 := by
                intro hg0
                apply hnz
                dsimp only [term, Id.run, bind, pure]
                rw [if_neg (by push_neg; exact ⟨hl_sum, hm_sum, hk_ge, by assumption, by simp⟩)]
                rw [hkdeg_eq, sub_self]
                simp only [Int.toNat_zero, hg0, smul_zero]
              have hdp : d = 0 ∧ (factors.map Prod.fst : Multiset (Fin M)).toFinsupp = 0 := by
                by_contra hnot
                exact hgfs_nz (by unfold genusZeroFundamentalSolution; dsimp only; exact if_neg hnot)
              cases factors with
              | nil => rfl
              | cons x xs =>
                have hne0 : ((x.1 :: xs.map Prod.fst : Multiset (Fin M)).toFinsupp) x.1 ≠ 0 := by simp
                have h0 := congrArg (fun f : Fin M →₀ ℕ => f x.1) hdp.2
                rw [Finsupp.coe_zero, Pi.zero_apply] at h0
                exact (hne0 h0).elim
            rcases hne with h | h | h | h
            · exact h hd0
            · exact h hkdeg_eq
            · exact h hvIndex_eq
            · exact h hfac_nil
          -- Collapse `∑ᶠ t, term t` to the finite sum over `a : Fin M`.
          let emb : Fin M → D_Xt × ℕ × Fin M × S_Xt × List (Fin M × S_Xt) :=
            fun a => (0, z, a, ((k : ℤ) • q, 0), [])
          have hemb_inj : Function.Injective emb := fun a₁ a₂ h => by
            simpa [emb] using h
          have hsupp : Function.support term ⊆ Set.range emb := by
            intro t ht
            by_contra hnot
            have hne : t.1 ≠ 0 ∨ t.2.1 ≠ z ∨ t.2.2.2.1 ≠ ((k : ℤ) • q, 0) ∨ t.2.2.2.2 ≠ [] := by
              by_contra hall
              push_neg at hall
              rcases t with ⟨d, kdeg, a, vIndex, factors⟩
              rcases hall with ⟨rfl, rfl, rfl, rfl⟩
              exact hnot ⟨a, rfl⟩
            exact ht (hterm_zero _ hne)
          have hsum_eq : ∑ᶠ t, term t = ∑ a : Fin M, term (emb a) := by
            rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image emb) (by
              intro t ht
              obtain ⟨a, rfl⟩ := hsupp ht
              exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩),
              Finset.sum_image (fun a₁ _ a₂ _ h => hemb_inj h)]
          have hterm_emb : ∀ a : Fin M, term (emb a) =
              (bFin.repr ((vt ((k : ℤ) • q) 0).coeff z) a) • bFin a := by
            intro a
            dsimp only [term, emb, Id.run, bind, pure]
            rw [if_neg]
            · simp [bulkKoszulSign, genusZeroFundamentalSolution]
            · push_neg
              refine ⟨?_, by simp, le_refl _, List.Pairwise.nil, by simp⟩
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              change ex.2.1 0 + (k : ℤ) • q = (k : ℤ) • q
              rw [hex_zero, zero_add]
          have hrecon : ∑ a : Fin M, term (emb a) = (vt ((k : ℤ) • q) 0).coeff z := by
            simp_rw [hterm_emb]
            exact bFin.sum_repr ((vt ((k : ℤ) • q) 0).coeff z)
          have hbt_kz' : bt ((k : ℤ) • q) 0 (z : ℤ) = ∑ᶠ t, term t := by
            refine hbt_kz.trans (finsum_congr fun t => ?_)
            rcases t with ⟨d, kdeg, a, vIndex, factors⟩
            dsimp only [term, Id.run, bind, pure]
            exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
          have hcoeff_eq : (vt ((k : ℤ) • q) 0).coeff z = if k = 0 ∧ z = 0 then κ else 0 := by
            rw [← hrecon, ← hsum_eq, ← hbt_kz', hbt_val]
          exact hcoeff_eq
      have hresult := hcoeff ((vt ((k : ℤ) • q) 0).natDegree + 1) z (by omega)
      rw [hresult]
      by_cases hk0 : k = 0
      · subst hk0
        by_cases hz0 : z = 0
        · subst hz0; simp
        · simp [Polynomial.coeff_C, hz0]
      · simp [hk0]
  -- Extend from `ℕ` to all `k : ℤ`.
  intro k
  by_cases hk : 0 ≤ k
  · have hcond : (k.toNat = 0) = (k = 0) := by
      apply propext
      rw [Int.toNat_eq_zero]
      exact ⟨fun h => le_antisymm h hk, fun h => le_of_eq h⟩
    have hn : vt ((k.toNat : ℤ) • q) 0 =
        if k.toNat = 0 then Polynomial.C κ else 0 := hnat k.toNat
    rw [Int.toNat_of_nonneg hk] at hn
    simp only [hcond] at hn
    exact hn
  · have hneg : k < 0 := by omega
    rw [if_neg (by omega : k ≠ 0)]
    exact (hvt_supp (k • q) 0 (h1_neg k hneg)).1

end HodgeAtoms
