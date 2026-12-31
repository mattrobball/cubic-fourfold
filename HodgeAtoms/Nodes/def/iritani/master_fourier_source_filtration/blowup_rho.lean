module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_component_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_projection_formula
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.ample_pullback_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.product_projective_line_smooth_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The projection `(d, ![a, b, c]) ↦ (d, ![a, b + c, 0])` of the chamber lattice onto the
ordinary subgroup. It sends the blowup chamber monoid into `Q_W`, kills `q`, and sends the
exceptional shift class `S` to the fibre class `(0, ![0, 1, 0])`. -/
private def blowupChamberProjection {A : Type*} [AddCommGroup A] :
    (A × (Fin 3 → ℤ)) →+ (A × (Fin 3 → ℤ)) where
  toFun l := (l.1, ![l.2 0, l.2 1 + l.2 2, 0])
  map_zero' := by
    ext
    · rfl
    · rename_i i
      fin_cases i <;> simp
  map_add' a b := by
    ext
    · rfl
    · rename_i i
      fin_cases i
      · rfl
      · change (a.2 1 + b.2 1) + (a.2 2 + b.2 2) = (a.2 1 + a.2 2) + (b.2 1 + b.2 2)
        ring
      · rfl

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- Every element of the blowup chamber monoid `Ct` decomposes as an element of `Q_W` plus a
natural multiple of `q = (0, ![0, 1, -1])` plus a natural multiple of `S = (0, ![0, 0, 1])`. -/
@[blueprint "blowup_chamber_decomp"]
theorem blowupCt_decomp :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    ∀ l ∈ lat.2.1.2.2, ∃ a ∈ lat.2.1.1, ∃ m n : ℕ,
      l = a + (m : ℤ) • ((0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ)) +
        (n : ℤ) • ((0, ![0, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ)) := by
  intro lat l hl
  have hsub : lat.2.1.2.2 = lat.2.1.1 ⊔
      AddSubmonoid.closure {((0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ))} ⊔
      AddSubmonoid.closure {((0, ![0, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ))} := rfl
  rw [hsub] at hl
  obtain ⟨u, hu, v, hv, rfl⟩ := AddSubmonoid.mem_sup.mp hl
  obtain ⟨a, ha, w₁, hw₁, rfl⟩ := AddSubmonoid.mem_sup.mp hu
  obtain ⟨m, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hw₁
  obtain ⟨n, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hv
  exact ⟨a, ha, m, n, by rw [natCast_zsmul, natCast_zsmul]⟩

/-- The blowup Novikov exponent of every effective curve class of the blowup lies in the
blowup chamber monoid `Ct`. -/
@[blueprint "blowup_exponents_mem_chamber"]
theorem blowupExponents_mem_chamber :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let ex := masterFourierNovikovExponents X I r hr codimension g
    ∀ d : effectiveNumericalCurveClasses Xt.structureMap, ex.2.1 d ∈ lat.2.1.2.2 := by
  intro lat Xt ex d
  haveI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  haveI : Smooth X.over.hom := X.smooth
  haveI : IsProjective X.over.hom := X.projective
  have : IsProper I.blowUpπ := by
    have := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  have : IsProper Bl[X.over,I].hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  let XP1 : Over S := X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  have : IsProper (fst X.over (Over.mk (ProjectiveSpace.toBase (Fin 2) S))).left := by
    change IsProper (Limits.pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  have : IsProper XP1.hom := by
    rw [← Over.w (fst X.over (Over.mk (ProjectiveSpace.toBase (Fin 2) S)))]
    infer_instance
  have : IsProper C[X.over,I].blowUpπ := by
    have := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let Wover : Over S := Over.mk (C[X.over,I].blowUpπ ≫ XP1.hom)
  have hWover : IsProper Wover.hom := inferInstanceAs (IsProper (C[X.over,I].blowUpπ ≫ XP1.hom))
  let infW : X.over ⟶ Wover :=
    Over.homMk (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) (by
      change (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) ≫
        C[X.over,I].blowUpπ ≫ (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom = X.over.hom
      rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left,
        ← masterBlowup_hom]
      exact Over.w g.infinityComponent)
  let spW : Bl[X.over,I] ⟶ Wover :=
    Over.homMk (g.special.left ≫ eqToHom (masterBlowup_left X.over I)) (by
      change (g.special.left ≫ eqToHom (masterBlowup_left X.over I)) ≫
        C[X.over,I].blowUpπ ≫ (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom =
        Bl[X.over,I].hom
      rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left,
        ← masterBlowup_hom]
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
  obtain ⟨hcX, hcXt⟩ := kirwanFixedComponentCoordinates X.over I r hr codimension _ g
  have hex_eq : ex.2.1 d = (phiPush d.val, ![0, -excDegree d.val, excDegree d.val]) :=
    masterFourierNovikovExponents_blowup_apply X I r hr codimension g d
  have hsub : lat.2.1.2.2 = lat.2.1.1 ⊔
      AddSubmonoid.closure {((0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ))} ⊔
      AddSubmonoid.closure {((0, ![0, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ))} := rfl
  have hQW_Ct : lat.2.1.1 ≤ lat.2.1.2.2 := by
    rw [hsub]
    exact le_sup_left.trans le_sup_left
  have hqCt : ((0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ)) ∈ lat.2.1.2.2 := by
    rw [hsub]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl))
  have hSCt : ((0, ![0, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ)) ∈ lat.2.1.2.2 := by
    rw [hsub]
    exact AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl)
  rw [hex_eq]
  by_cases he : 0 ≤ excDegree d.val
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le he
    have hmemQW : (phiPush d.val, ![0, -excDegree d.val, 0]) ∈ lat.2.1.1 := by
      rw [← hcXt d.val]
      exact ⟨_, SourceMapInjective.properPushforward_mem_effective spW.left (Over.w spW)
        d.property, rfl⟩
    have hex_split : (phiPush d.val, ![0, -excDegree d.val, excDegree d.val]) =
        (phiPush d.val, ![0, -excDegree d.val, 0]) +
          (k : ℤ) • ((0, ![0, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ)) := by
      refine Prod.ext ?_ ?_
      · simp
      · funext i
        fin_cases i <;> simp [hk]
    rw [hex_split, natCast_zsmul]
    exact lat.2.1.2.2.add_mem (hQW_Ct hmemQW) (lat.2.1.2.2.nsmul_mem hSCt k)
  · push Not at he
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr he.le)
    have hk' : excDegree d.val = -(k : ℤ) := by omega
    have hmemQW : (phiPush d.val, (0 : Fin 3 → ℤ)) ∈ lat.2.1.1 := by
      rw [← hcX (phiPush d.val)]
      exact ⟨_, SourceMapInjective.properPushforward_mem_effective infW.left (Over.w infW)
        (SourceMapInjective.properPushforward_mem_effective I.blowUpπ rfl d.property), rfl⟩
    have hex_split : (phiPush d.val, ![0, -excDegree d.val, excDegree d.val]) =
        (phiPush d.val, (0 : Fin 3 → ℤ)) +
          (k : ℤ) • ((0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ)) := by
      refine Prod.ext ?_ ?_
      · simp
      · funext i
        fin_cases i <;> simp [hk']
    rw [hex_split, natCast_zsmul]
    exact lat.2.1.2.2.add_mem (hQW_Ct hmemQW) (lat.2.1.2.2.nsmul_mem hqCt k)

/-- The blowup Novikov exponent of a nonzero effective curve class of the blowup is nonzero,
and the exponent of zero is zero. -/
@[blueprint "blowup_exponents_ne_zero"]
theorem blowupExponents_ne_zero :
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let ex := masterFourierNovikovExponents X I r hr codimension g
    (∀ d : effectiveNumericalCurveClasses Xt.structureMap, d ≠ 0 → ex.2.1 d ≠ 0) ∧
    ex.2.1 0 = 0 := by
  intro Xt ex
  refine ⟨fun d hdne hex0 => ?_, ?_⟩
  · haveI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    haveI : Smooth X.over.hom := X.smooth
    haveI : IsProjective X.over.hom := X.projective
    have : IsProper I.blowUpπ := by
      have := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    have : IsProper Bl[X.over,I].hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
    let XP1 : Over S := X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    have : IsProper (fst X.over (Over.mk (ProjectiveSpace.toBase (Fin 2) S))).left := by
      change IsProper (Limits.pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
      infer_instance
    have : IsProper XP1.hom := by
      rw [← Over.w (fst X.over (Over.mk (ProjectiveSpace.toBase (Fin 2) S)))]
      infer_instance
    have : IsProper C[X.over,I].blowUpπ := by
      have := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let Wover : Over S := Over.mk (C[X.over,I].blowUpπ ≫ XP1.hom)
    have hWover : IsProper Wover.hom := inferInstanceAs (IsProper (C[X.over,I].blowUpπ ≫ XP1.hom))
    let spW : Bl[X.over,I] ⟶ Wover :=
      Over.homMk (g.special.left ≫ eqToHom (masterBlowup_left X.over I)) (by
        change (g.special.left ≫ eqToHom (masterBlowup_left X.over I)) ≫
          C[X.over,I].blowUpπ ≫ (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom =
          Bl[X.over,I].hom
        rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left,
          ← masterBlowup_hom]
        exact Over.w g.special)
    have : IsProper spW.left := by
      have : IsProper (spW.left ≫ Wover.hom) := by
        rw [show spW.left ≫ Wover.hom = Bl[X.over,I].hom from Over.w spW]
        infer_instance
      exact IsProper.of_comp spW.left Wover.hom
    haveI hspCI : IsClosedImmersion spW.left := by
      show IsClosedImmersion (g.special.left ≫ eqToHom (masterBlowup_left X.over I))
      rw [g.special_eq]
      infer_instance
    let phiPush := HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward
      I.blowUpπ (rfl : I.blowUpπ ≫ X.over.hom = Bl[X.over,I].hom)
    let excDegree := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient
      Bl[X.over,I].hom g.ordinaryCartier.toInvertibleSheaf.dual
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let iXtPush := HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward
      spW.left (Over.w spW)
    obtain ⟨-, hcXt⟩ := kirwanFixedComponentCoordinates X.over I r hr codimension _ g
    have hex_eq : ex.2.1 d = (phiPush d.val, ![0, -excDegree d.val, excDegree d.val]) :=
      masterFourierNovikovExponents_blowup_apply X I r hr codimension g d
    have hboth : (phiPush d.val, ![0, -excDegree d.val, excDegree d.val]) =
        (0 : N₁[X.over] × (Fin 3 → ℤ)) := hex_eq.symm.trans hex0
    have hpush : phiPush d.val = 0 := congrArg Prod.fst hboth
    have hexc : excDegree d.val = 0 := by
      have h2 := congrFun (congrArg Prod.snd hboth) 2
      simpa using h2
    have hinj : Function.Injective lat.1.2.1 :=
      BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr codimension _ g
    have hi0 : iXtPush d.val = 0 := by
      apply hinj
      rw [hcXt d.val, map_zero]
      exact Prod.ext hpush (by
        funext i
        fin_cases i
        · rfl
        · exact neg_eq_zero.mpr hexc
        · rfl)
    have hY := productProjectiveLineSmoothProjective X
    haveI : IsProjective XP1.hom := hY.2.2
    haveI : Smooth XP1.hom := hY.2.1
    haveI hprojW : IsProjective Wover.hom :=
      (blowup_projectivity (X := XP1) (masterBlowupCentre X.over I)).2
    obtain ⟨A, hA⟩ := @projectiveHasAmpleInvertibleSheaf ℂ _ Wover.left ⟨Wover.hom⟩
      (projectiveToGrothendieckProjective Wover.hom)
    have hA' : HodgeAtoms.IsAmple Xt.scheme
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback spW.left).obj A) :=
      amplePullbackClosedImmersion spW.left A hA
    have hpos := positiveEnergyOnEffectiveNumericalClasses Xt
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback spW.left).obj A)
      (smoothProjectiveComplexVariety_isGrothendieckProjective Xt) hA' d hdne
    have hproj : ∀ x, degreeOnNumericalQuotient Wover.hom A
        (HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward
          spW.left (Over.w spW) x) =
        degreeOnNumericalQuotient Bl[X.over,I].hom
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback spW.left).obj A) x := by
      intro x
      induction x using QuotientAddGroup.induction_on with
      | H z => exact BlowupCoefficientRings.properCyclePairing_projection_formula spW.left (Over.w spW) A z
    have hdeg0 : degreeOnNumericalQuotient Xt.structureMap
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback spW.left).obj A) d.val = 0 := by
      have h1 := hproj d.val
      have hi0' : HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward
          spW.left (Over.w spW) d.val = 0 := hi0
      rw [hi0', map_zero] at h1
      exact h1.symm
    have hpos' : (0 : ℝ) < ((degreeOnNumericalQuotient Xt.structureMap
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback spW.left).obj A) d.val : ℤ) : ℝ) :=
      hpos
    rw [hdeg0] at hpos'
    simp at hpos'
  · have h0 := masterFourierNovikovExponents_blowup_apply X I r hr codimension g 0
    rw [show ex.2.1 0 = (masterFourierNovikovExponents X I r hr codimension g).2.1 0 from rfl, h0]
    exact Prod.ext (map_zero _) (by
      funext i
      fin_cases i
      · rfl
      · exact neg_eq_zero.mpr (map_zero _)
      · exact map_zero _)

/-- There is an additive real energy `ρ` on chamber exponents times bulk monomials which is
positive on every nonzero blowup Novikov exponent, positive at every nonzero pair whose
lattice component lies in `Ct`, and has finite sublevel sets inside `Ct`. -/
@[blueprint "blowup_chamber_rho"]
theorem blowup_exists_rho (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let J := Fin N ×ₗ ℕ
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let ex := masterFourierNovikovExponents X I r hr codimension g
    ∃ ρ : (Λ × (J →₀ ℕ)) →+ ℝ,
      (∀ d : effectiveNumericalCurveClasses Xt.structureMap, d ≠ 0 → 0 < ρ (ex.2.1 d, 0)) ∧
      (∀ (l : Λ) (m : J →₀ ℕ), l ∈ lat.2.1.2.2 → (l ≠ 0 ∨ m ≠ 0) → 0 < ρ (l, m)) ∧
      (∀ (l : Λ) (m : J →₀ ℕ), l ∈ lat.2.1.2.2 → 0 ≤ ρ (l, m)) ∧
      ∀ B : ℝ, {p : Λ × (J →₀ ℕ) | p.1 ∈ lat.2.1.2.2 ∧ ρ p ≤ B}.Finite := by
  intro lat Λ J Xt ex
  haveI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  haveI : Smooth X.over.hom := X.smooth
  haveI : IsProjective X.over.hom := X.projective
  have : IsProper I.blowUpπ := by
    have := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  have : IsProper Bl[X.over,I].hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  let XP1 : Over S := X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  have : IsProper (fst X.over (Over.mk (ProjectiveSpace.toBase (Fin 2) S))).left := by
    change IsProper (Limits.pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  have : IsProper XP1.hom := by
    rw [← Over.w (fst X.over (Over.mk (ProjectiveSpace.toBase (Fin 2) S)))]
    infer_instance
  have : IsProper C[X.over,I].blowUpπ := by
    have := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := C[X.over,I].blowUpπ ≫ XP1.hom
  have hw : IsProper w := inferInstanceAs (IsProper (C[X.over,I].blowUpπ ≫ XP1.hom))
  let NW := oneCycleGroup (C[X.over,I].blowUp) ⧸
    (⨅ L : InvertibleSheaf (C[X.over,I].blowUp), (oneCyclePairing w L).ker)
  let MW : AddSubmonoid NW :=
    effectiveNumericalCurveClasses w
  let coordR : NW →+ Λ := lat.1.2.1
  have hinj : Function.Injective coordR :=
    BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr codimension _ g
  have hsurj : ∀ v : Λ, v.2 2 = 0 → ∃ δ, coordR δ = v := by
    intro v hv
    obtain ⟨δ, hδ⟩ := masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g v hv
    exact ⟨δ, hδ⟩
  let L0 := masterOrdinaryCoordinateSubgroup N₁[X.over]
  let e : NW ≃+ L0 :=
    AddEquiv.ofBijective (coordR.codRestrict L0 (fun δ => rfl)) (by
      refine ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun ⟨v, hv⟩ => ?_⟩
      obtain ⟨δ, hδ⟩ := hsurj v hv
      exact ⟨δ, Subtype.ext hδ⟩)
  let E0 : L0 →+ ℝ :=
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ampleCurveEnergy w ω).comp
      e.symm.toAddMonoidHom
  have hE0 : ∀ x : L0, E0 x =
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ampleCurveEnergy
        w ω (e.symm x) := fun x => rfl
  have hQW_L0 : ∀ q ∈ lat.2.1.1, q ∈ L0 := by
    rintro q ⟨δ, -, hδ⟩
    rw [← hδ]
    rfl
  have hδmem : ∀ (q : Λ) (hq : q ∈ L0), q ∈ lat.2.1.1 → e.symm ⟨q, hq⟩ ∈ MW := by
    intro q hq hqQW
    obtain ⟨δ', hδ'mem, hδ'eq⟩ := AddSubmonoid.mem_map.mp hqQW
    have hδeq : e.symm ⟨q, hq⟩ = δ' := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact Subtype.ext hδ'eq.symm
    rw [hδeq]
    exact hδ'mem
  have hposfin := HodgeAtoms.BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite w ω
  have hE0pos : ∀ (q : Λ) (hq : q ∈ L0), q ∈ lat.2.1.1 → q ≠ 0 → 0 < E0 ⟨q, hq⟩ := by
    intro q hq hqQW hq0
    rw [hE0]
    refine hposfin.1 ⟨e.symm ⟨q, hq⟩, hδmem q hq hqQW⟩ (fun h => hq0 ?_)
    have hδ0 : e.symm ⟨q, hq⟩ = 0 := congrArg Subtype.val h
    have hcoord : coordR (e.symm ⟨q, hq⟩) = q :=
      congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
    rw [hδ0, map_zero] at hcoord
    exact hcoord.symm
  have hE0fin : ∀ B : ℝ, {β : lat.2.1.1 | E0 ⟨β.val, hQW_L0 β.val β.property⟩ ≤ B}.Finite := by
    intro B
    refine Set.Finite.of_injOn
      (f := fun β : lat.2.1.1 =>
        (⟨e.symm ⟨β.val, hQW_L0 β.val β.property⟩, hδmem β.val _ β.property⟩ : MW))
      (t := {m : MW | HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ampleCurveEnergy
        w ω m.1 < B + 1}) ?_ ?_ ((hposfin.2 (B + 1)))
    · intro β hβ
      have hβ' : E0 ⟨β.val, hQW_L0 β.val β.property⟩ ≤ B := hβ
      rw [hE0] at hβ'
      exact lt_of_le_of_lt hβ' (by linarith)
    · intro b _ c _ h
      apply Subtype.ext
      have h0 : e.symm ⟨b.val, hQW_L0 b.val b.property⟩ =
          e.symm ⟨c.val, hQW_L0 c.val c.property⟩ := congrArg Subtype.val h
      have hb : coordR (e.symm ⟨b.val, hQW_L0 b.val b.property⟩) = b.val := by
        have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨b.val, hQW_L0 b.val b.property⟩)
        exact h1
      have hc : coordR (e.symm ⟨c.val, hQW_L0 c.val c.property⟩) = c.val := by
        have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨c.val, hQW_L0 c.val c.property⟩)
        exact h1
      rw [← hb, ← hc, h0]
  let y : Λ := (0, ![0, 1, 0])
  have hyQW : y ∈ lat.2.1.1 :=
    (BlowupCoefficientRings.blowupFiberClasses_mem_qW ℂ X.over I r hr codimension _ g).2
  have hyL0 : y ∈ L0 := hQW_L0 y hyQW
  let Ey : ℝ := E0 ⟨y, hyL0⟩
  have hEy : 0 < Ey := hE0pos y hyL0 hyQW (by
    intro h0
    exact one_ne_zero (congrFun (congrArg Prod.snd h0) 1))
  let πL0 : Λ →+ L0 := blowupChamberProjection.codRestrict L0 (by
    intro l
    show (blowupChamberProjection l).2 2 = 0
    simp [blowupChamberProjection])
  let evalLast : Λ →+ ℝ := (Int.castAddHom ℝ).comp
    ((Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 2).comp (AddMonoidHom.snd _ _))
  let Φ : Λ →+ ℝ := (E0.comp πL0) - (Ey / 2) • evalLast
  have hΦ : ∀ l : Λ, Φ l = E0 (πL0 l) - (Ey / 2) * (l.2 2 : ℝ) := by
    intro l
    show (E0.comp πL0) l - ((Ey / 2) • evalLast) l = E0 (πL0 l) - (Ey / 2) * (l.2 2 : ℝ)
    rw [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply]
    congr 1
  have hπ_raw : ∀ l : Λ, (blowupChamberProjection l) =
      (l.1, ![l.2 0, l.2 1 + l.2 2, 0]) := fun l => rfl
  have hπQW : ∀ a : Λ, a ∈ lat.2.1.1 → blowupChamberProjection a = a := by
    intro a ha
    have hz : a.2 2 = 0 := hQW_L0 a ha
    ext
    · rfl
    · rename_i i
      fin_cases i <;> simp [hπ_raw, hz]
  have hπq : blowupChamberProjection ((0, ![0, 1, -1]) : Λ) = 0 := by
    ext
    · rfl
    · rename_i i
      fin_cases i <;> simp [hπ_raw]
  have hπS : blowupChamberProjection ((0, ![0, 0, 1]) : Λ) = y := by
    ext
    · rfl
    · rename_i i
      fin_cases i <;> simp [hπ_raw, y]
  have hΦdecomp : ∀ l ∈ lat.2.1.2.2, ∃ a, ∃ ha : a ∈ lat.2.1.1, ∃ m n : ℕ,
      Φ l = E0 ⟨a, hQW_L0 a ha⟩ + (m : ℝ) * (Ey / 2) + (n : ℝ) * (Ey / 2) ∧
      l = a + (m : ℤ) • ((0, ![0, 1, -1]) : Λ) + (n : ℤ) • ((0, ![0, 0, 1]) : Λ) := by
    intro l hl
    obtain ⟨a, ha, m, n, hl_eq⟩ := blowupCt_decomp X I r hr codimension g l hl
    refine ⟨a, ha, m, n, ?_, hl_eq⟩
    have ha2 : a.2 2 = 0 := hQW_L0 a ha
    have hlast : l.2 2 = -(m : ℤ) + (n : ℤ) := by
      have h2 := congrFun (congrArg Prod.snd hl_eq) 2
      have hq2 : ((![0, 1, -1] : Fin 3 → ℤ) 2) = -1 := by decide
      have hS2 : ((![0, 0, 1] : Fin 3 → ℤ) 2) = 1 := by decide
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha2, hq2,
        hS2] at h2
      omega
    have hπl : πL0 l = ⟨a, hQW_L0 a ha⟩ + n • ⟨y, hyL0⟩ := by
      apply Subtype.ext
      show blowupChamberProjection l = a + (n : ℤ) • y
      rw [hl_eq, map_add, map_add, map_zsmul, map_zsmul, hπQW a ha, hπq, hπS]
      simp [natCast_zsmul]
    have hE0π : E0 (πL0 l) = E0 ⟨a, hQW_L0 a ha⟩ + (n : ℝ) * Ey := by
      rw [hπl, map_add, map_nsmul, nsmul_eq_mul]
    have hlastR : ((l.2 2 : ℤ) : ℝ) = -(m : ℝ) + (n : ℝ) := by exact_mod_cast hlast
    rw [hΦ, hE0π, hlastR]
    ring
  have hE0nn : ∀ (q : Λ) (hq : q ∈ lat.2.1.1), 0 ≤ E0 ⟨q, hQW_L0 q hq⟩ := by
    intro q hq
    by_cases hq0 : q = 0
    · rw [show (⟨q, hQW_L0 q hq⟩ : L0) = 0 from Subtype.ext hq0]
      exact le_of_eq (map_zero E0).symm
    · exact le_of_lt (hE0pos q _ hq hq0)
  have hΦnn : ∀ l ∈ lat.2.1.2.2, 0 ≤ Φ l := by
    intro l hl
    obtain ⟨a, ha, m, n, hΦeq, -⟩ := hΦdecomp l hl
    rw [hΦeq]
    have h1 : (0 : ℝ) ≤ (m : ℝ) * (Ey / 2) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith [hEy.le])
    have h2 : (0 : ℝ) ≤ (n : ℝ) * (Ey / 2) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith [hEy.le])
    linarith [hE0nn a ha]
  have hΦpos : ∀ l ∈ lat.2.1.2.2, l ≠ 0 → 0 < Φ l := by
    intro l hl hl0
    obtain ⟨a, ha, m, n, hΦeq, hl_eq⟩ := hΦdecomp l hl
    have hmnn : (0 : ℝ) ≤ (m : ℝ) * (Ey / 2) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith [hEy.le])
    have hnnn : (0 : ℝ) ≤ (n : ℝ) * (Ey / 2) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith [hEy.le])
    rw [hΦeq]
    by_cases ha0 : a = 0
    · have hE0a0 : E0 ⟨a, hQW_L0 a ha⟩ = 0 := by
        rw [show (⟨a, hQW_L0 a ha⟩ : L0) = 0 from Subtype.ext ha0]
        exact map_zero E0
      rw [hE0a0]
      by_cases hm : m = 0
      · have hn : n ≠ 0 := by
          intro hn
          apply hl0
          rw [hl_eq]
          simp [ha0, hm, hn]
        have hpos : (0 : ℝ) < (n : ℝ) * (Ey / 2) :=
          mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) (by linarith [hEy])
        linarith
      · have hpos : (0 : ℝ) < (m : ℝ) * (Ey / 2) :=
          mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hm) (by linarith [hEy])
        linarith
    · have hpos : 0 < E0 ⟨a, hQW_L0 a ha⟩ := hE0pos a _ ha ha0
      linarith
  let pen : (J →₀ ℕ) →+ ℝ :=
    { toFun := fun m => m.sum (fun j e => (e : ℝ) * (1 + (j.2 : ℝ)))
      map_zero' := by simp
      map_add' := fun x y => Finsupp.sum_add_index (fun j => by simp)
        (fun j a b => by simp [Nat.cast_add, add_mul]) }
  have hpen_eq : ∀ m : J →₀ ℕ, pen m = m.sum (fun j e => (e : ℝ) * (1 + (j.2 : ℝ))) :=
    fun m => rfl
  have hpennn : ∀ m : J →₀ ℕ, 0 ≤ pen m := by
    intro m
    rw [hpen_eq]
    apply Finsupp.sum_nonneg
    intro j _
    have hj : (0 : ℝ) ≤ (j.2 : ℝ) := Nat.cast_nonneg _
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hpenpos : ∀ m : J →₀ ℕ, m ≠ 0 → 0 < pen m := by
    intro m hm
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hm (by ext j; simp [hcon j])
    have hjnn : (0 : ℝ) ≤ (1 : ℝ) + (j.2 : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) j.2
      linarith
    have hterm : (m j : ℝ) * (1 + (j.2 : ℝ)) ≤ pen m := by
      rw [hpen_eq]
      show (m j : ℝ) * (1 + (j.2 : ℝ)) ≤
        ∑ i ∈ m.support, (fun j e => (e : ℝ) * (1 + (j.2 : ℝ))) i (m i)
      exact Finset.single_le_sum (f := fun i => (m i : ℝ) * (1 + (i.2 : ℝ)))
        (fun i _ => mul_nonneg (Nat.cast_nonneg _)
          (by have hi : (0 : ℝ) ≤ (i.2 : ℝ) := Nat.cast_nonneg _; linarith))
        (Finsupp.mem_support_iff.mpr hj)
    have hpos : (0 : ℝ) < (m j : ℝ) * (1 + (j.2 : ℝ)) :=
      mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hj) (by
        have := Nat.cast_nonneg (α := ℝ) j.2
        linarith)
    linarith
  let ρ : (Λ × (J →₀ ℕ)) →+ ℝ :=
    (Φ.comp (AddMonoidHom.fst Λ (J →₀ ℕ))) + (pen.comp (AddMonoidHom.snd Λ (J →₀ ℕ)))
  have hρ : ∀ p : Λ × (J →₀ ℕ), ρ p = Φ p.1 + pen p.2 := by
    intro p
    simp [ρ]
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · intro d hdne
    rw [hρ]
    change Φ (ex.2.1 d) + pen 0 > 0
    rw [map_zero, add_zero]
    exact hΦpos _ (blowupExponents_mem_chamber X I r hr codimension g d)
      ((blowupExponents_ne_zero X I r hr codimension g).1 d hdne)
  · intro l m hl hne
    rw [hρ]
    change Φ l + pen m > 0
    rcases hne with hl0 | hm0
    · have h1 := hΦpos l hl hl0
      have h2 := hpennn m
      linarith
    · have h1 := hΦnn l hl
      have h2 := hpenpos m hm0
      linarith
  · intro l m hl
    rw [hρ]
    change 0 ≤ Φ l + pen m
    exact add_nonneg (hΦnn l hl) (hpennn m)
  · intro B
    by_cases hB : 0 ≤ B
    · have hEy2 : (0 : ℝ) < Ey / 2 := by linarith [hEy]
      have hAfin : {β : lat.2.1.1 | E0 ⟨β.val, hQW_L0 β.val β.property⟩ ≤ B}.Finite :=
        (hE0fin (B + 1)).subset (fun β hβ =>
          le_trans (show E0 ⟨β.val, hQW_L0 β.val β.property⟩ ≤ B from hβ) (by linarith))
      have hMfin : ∀ C : ℝ, 0 ≤ C → {m : ℕ | (m : ℝ) ≤ C}.Finite := by
        intro C hC
        apply Set.Finite.subset (Finset.finite_toSet (Finset.range (⌊C⌋₊ + 1)))
        intro m hm
        simp only [Finset.coe_range, Set.mem_Iio]
        have hle : m ≤ ⌊C⌋₊ := (Nat.le_floor_iff hC).mpr hm
        omega
      let Nb : ℕ := ⌊B⌋₊
      let JB : Finset J := (Finset.univ ×ˢ Finset.range (Nb + 1)).image toLex
      have hJB : ∀ j : J, j ∈ JB ↔ j.2 ≤ Nb := by
        intro j
        obtain ⟨i, k⟩ := j
        constructor
        · intro h
          obtain ⟨⟨a, b⟩, hmem, h2⟩ := Finset.mem_image.mp h
          obtain ⟨-, hb⟩ := Finset.mem_product.mp hmem
          have hb' : b = k := congrArg Prod.snd h2
          rw [Finset.mem_range, Nat.lt_succ_iff] at hb
          omega
        · intro hk
          exact Finset.mem_image.mpr ⟨(i, k),
            Finset.mem_product.mpr ⟨Finset.mem_univ i,
              Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩, rfl⟩
      have hbound : ∀ m : J →₀ ℕ, pen m ≤ B →
          (∀ j, m j ≤ Nb) ∧ (∀ j, m j ≠ 0 → j.2 ≤ Nb) := by
        intro m hm
        rw [hpen_eq] at hm
        have hterm : ∀ j, m j ≠ 0 → (m j : ℝ) * (1 + (j.2 : ℝ)) ≤ B := by
          intro j hj
          refine le_trans ?_ hm
          show (m j : ℝ) * (1 + (j.2 : ℝ)) ≤
            ∑ i ∈ m.support, (fun j e => (e : ℝ) * (1 + (j.2 : ℝ))) i (m i)
          exact Finset.single_le_sum (f := fun i => (m i : ℝ) * (1 + (i.2 : ℝ)))
            (fun i _ => mul_nonneg (Nat.cast_nonneg _)
              (by have hi : (0 : ℝ) ≤ (i.2 : ℝ) := Nat.cast_nonneg _; linarith))
            (Finsupp.mem_support_iff.mpr hj)
        constructor
        · intro j
          by_cases hj : m j = 0
          · simp [hj]
          · have ht := hterm j hj
            have h1 : (m j : ℝ) ≤ B := by
              have hj1 : (0 : ℝ) ≤ (m j : ℝ) := Nat.cast_nonneg _
              have hj2 : (0 : ℝ) ≤ (j.2 : ℝ) := Nat.cast_nonneg _
              nlinarith [ht]
            exact (Nat.le_floor_iff hB).mpr h1
        · intro j hj
          have ht := hterm j hj
          have h1 : (j.2 : ℝ) ≤ B := by
            have hj1 : (1 : ℝ) ≤ (m j : ℝ) := by
              exact_mod_cast Nat.pos_of_ne_zero hj
            have hj2 : (0 : ℝ) ≤ (j.2 : ℝ) := Nat.cast_nonneg _
            nlinarith [ht]
          exact (Nat.le_floor_iff hB).mpr h1
      have hPenfin : {m : J →₀ ℕ | pen m ≤ B}.Finite := by
        refine Set.Finite.of_injOn
          (f := fun m : J →₀ ℕ => fun j : JB =>
            (⟨min (m j.1) Nb, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (Nb + 1)))
          (t := Set.univ) ?_ ?_ Set.finite_univ
        · intro m _
          trivial
        · intro m₁ hm₁ m₂ hm₂ hfeq
          obtain ⟨hb1, hb2⟩ := hbound m₁ hm₁
          obtain ⟨hc1, hc2⟩ := hbound m₂ hm₂
          ext j
          by_cases hjB : j ∈ JB
          · have hjeq := congrFun hfeq ⟨j, hjB⟩
            simp only [Fin.mk.injEq] at hjeq
            rw [Nat.min_eq_left (hb1 j), Nat.min_eq_left (hc1 j)] at hjeq
            exact hjeq
          · have hz1 : m₁ j = 0 := by
              by_contra hz
              exact hjB ((hJB j).mpr (hb2 j hz))
            have hz2 : m₂ j = 0 := by
              by_contra hz
              exact hjB ((hJB j).mpr (hc2 j hz))
            rw [hz1, hz2]
      apply Set.Finite.subset
        (((hAfin.image Subtype.val).prod
          ((hMfin (2 * B / Ey) (by positivity)).prod
            ((hMfin (2 * B / Ey) (by positivity)).prod hPenfin))).image
          (fun t : Λ × ℕ × ℕ × (J →₀ ℕ) =>
            (t.1 + (t.2.1 : ℤ) • ((0, ![0, 1, -1]) : Λ) +
              (t.2.2.1 : ℤ) • ((0, ![0, 0, 1]) : Λ), t.2.2.2)))
      intro p hp
      obtain ⟨a, ha, m, n, hΦeq, hl_eq⟩ := hΦdecomp p.1 hp.1
      have hρp : Φ p.1 + pen p.2 ≤ B := by
        have h2 := hp.2
        rwa [hρ p] at h2
      have hE0a_le : E0 ⟨a, hQW_L0 a ha⟩ ≤ B := by
        have h1 : (0 : ℝ) ≤ (m : ℝ) * (Ey / 2) :=
          mul_nonneg (Nat.cast_nonneg _) (by linarith [hEy.le])
        have h2 : (0 : ℝ) ≤ (n : ℝ) * (Ey / 2) :=
          mul_nonneg (Nat.cast_nonneg _) (by linarith [hEy.le])
        have h3 := hpennn p.2
        linarith [hΦeq ▸ hρp]
      have hm_le : (m : ℝ) * (Ey / 2) ≤ B := by
        have h1 := hE0nn a ha
        have h2 : (0 : ℝ) ≤ (n : ℝ) * (Ey / 2) :=
          mul_nonneg (Nat.cast_nonneg _) (by linarith [hEy.le])
        have h3 := hpennn p.2
        linarith [hΦeq ▸ hρp]
      have hn_le : (n : ℝ) * (Ey / 2) ≤ B := by
        have h1 := hE0nn a ha
        have h2 : (0 : ℝ) ≤ (m : ℝ) * (Ey / 2) :=
          mul_nonneg (Nat.cast_nonneg _) (by linarith [hEy.le])
        have h3 := hpennn p.2
        linarith [hΦeq ▸ hρp]
      have hm_bound : (m : ℝ) ≤ 2 * B / Ey := by
        rw [le_div_iff₀ hEy]
        nlinarith [hm_le]
      have hn_bound : (n : ℝ) ≤ 2 * B / Ey := by
        rw [le_div_iff₀ hEy]
        nlinarith [hn_le]
      have hpen_le : pen p.2 ≤ B := by
        have h1 := hΦnn p.1 hp.1
        linarith
      refine ⟨(a, m, n, p.2), ⟨⟨⟨a, ha⟩, hE0a_le, rfl⟩, hm_bound, hn_bound, hpen_le⟩, ?_⟩
      exact Prod.ext hl_eq.symm rfl
    · push Not at hB
      apply Set.Finite.subset Set.finite_empty
      intro p hp
      exfalso
      have hnn : 0 ≤ ρ p := by
        rw [hρ p]
        exact add_nonneg (hΦnn p.1 hp.1) (hpennn p.2)
      linarith [hp.2]

end HodgeAtoms
