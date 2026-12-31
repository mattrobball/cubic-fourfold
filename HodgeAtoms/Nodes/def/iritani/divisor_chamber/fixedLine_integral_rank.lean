module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_borel_tangent_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
public import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_solution
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_dominates_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.quotient_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.restricted_ample_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
import HodgeAtoms.Nodes.«def».iritani.center_substitution.lattice_rank
import HodgeAtoms.Nodes.def.iritani.effective_curve_energy
import HodgeAtoms.Nodes.def.ample_numerical_divisor_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant
import Mathlib.Tactic
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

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
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open AlgebraicTopology QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass ampleCurveEnergy)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials


/-- An integral ample rank of the master lattice controls the tangent degree
on every closed fixed component. -/
theorem fixedLine_integral_rank
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (Y : SmoothProjectiveComplexVariety)
    [IsProper (Y.over.left ↘ Spec (.of ℂ))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) (Y.over.left ↘ Spec (.of ℂ))]
    (i : Y.over ⟶ (masterEquivariantTarget X I).over) [IsClosedImmersion i.left] :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    ∃ (rk : (N₁[X.over] × (Fin 3 → ℤ)) →+ ℤ) (B : ℤ), 2 ≤ B ∧
      (∀ y ∈ lat.2.1.1, y ≠ 0 → 0 < rk y) ∧
      (∀ n : ℤ, {y ∈ lat.2.1.1 | rk y ≤ n}.Finite) ∧
      ∀ d : effectiveNumericalCurveClasses Y.structureMap,
        2 * numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left)
          (TopologicalSpace.dim Y.over.left) d ≤ B * rk (lat.1.2.1 (masterBlowupCurveEquiv X.over I
            (@numericalInclusionPushforward Y (masterEquivariantTarget X I)
              i.left _ (Over.w i) d).val)) := by
  classical
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  intro lat
  let W := masterEquivariantTarget X I
  let model : Σ G : Grp (Over S), ModObj G.X Pline :=
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩
  let XP1 : Over S := X.over ⊗ Pline
  let pr1 := (fst X.over Pline).left
  have hpr1 : IsProper pr1 := by
    change IsProper (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  have hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst X.over Pline)]
    infer_instance
  let phiHat := (masterBlowupCentre X.over I).blowUpπ
  have hphiHat : IsProper phiHat := by
    haveI : IsLocallyNoetherian XP1.left := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := phiHat ≫ XP1.hom
  have hw : IsProper w := inferInstance
  let NW := oneCycleGroup (masterBlowupCentre X.over I).blowUp ⧸
    (⨅ L : InvertibleSheaf (masterBlowupCentre X.over I).blowUp, (oneCyclePairing w L).ker)
  -- the coordinate map of the blowup and its restriction to the ordinary subgroup
  let coord : NW →+ (N₁[X.over] × (Fin 3 → ℤ)) :=
    (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1
  have hcoord_inj : Function.Injective coord :=
    HodgeAtoms.BlowupCoefficientRings.blowupCurveCoordinate_injective (K := ℂ) ℝ X.over I r hr codimension model g
  have hcoord_surj : ∀ v : N₁[X.over] × (Fin 3 → ℤ), v.2 2 = 0 → ∃ δ, coord δ = v :=
    masterOrdinaryCurveCoord_surjective X.over I r hr codimension model g
  let proj : (N₁[X.over] × (Fin 3 → ℤ)) →+ masterOrdinaryCoordinateSubgroup N₁[X.over] :=
    { toFun := fun v => ⟨(v.1, ![v.2 0, v.2 1, 0]), by
        show ((v.1, ![v.2 0, v.2 1, 0]) : N₁[X.over] × (Fin 3 → ℤ)).2 2 = 0
        rfl⟩
      map_zero' := by
        apply Subtype.ext
        show ((0, ![0, 0, 0]) : N₁[X.over] × (Fin 3 → ℤ)) = 0
        refine Prod.ext rfl ?_
        funext k; fin_cases k <;> simp
      map_add' := by
        intro u v
        apply Subtype.ext
        show ((u.1 + v.1, ![(u + v).2 0, (u + v).2 1, 0]) : N₁[X.over] × (Fin 3 → ℤ)) =
          (u.1, ![u.2 0, u.2 1, 0]) + (v.1, ![v.2 0, v.2 1, 0])
        refine Prod.ext rfl ?_
        funext k; fin_cases k <;> rfl }
  let coordL0 : NW →+ masterOrdinaryCoordinateSubgroup N₁[X.over] :=
    coord.codRestrict (masterOrdinaryCoordinateSubgroup N₁[X.over]) (fun _ => rfl)
  have hbij : Function.Bijective coordL0 := by
    refine ⟨fun a b hab => hcoord_inj (congrArg Subtype.val hab), fun ⟨v, hv⟩ => ?_⟩
    obtain ⟨δ, hδ⟩ := hcoord_surj v hv
    exact ⟨δ, Subtype.ext hδ⟩
  let e : NW ≃+ masterOrdinaryCoordinateSubgroup N₁[X.over] := AddEquiv.ofBijective coordL0 hbij
  let _ : W.scheme.Over (Spec (.of ℂ)) := ⟨W.structureMap⟩
  let _ : IsGrothendieckProjective (W.scheme ↘ Spec (.of ℂ)) :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective W
  obtain ⟨H_W, hH_W⟩ := HodgeAtoms.projectiveHasAmpleInvertibleSheaf ℂ W.scheme
  let ωW : AmpleRealDivisorClass W.scheme :=
    { count := 1
      count_pos := Nat.one_pos
      lineBundle := fun _ => H_W
      lineBundle_ample := fun _ => hH_W
      coefficient := fun _ => 1
      coefficient_pos := fun _ => zero_lt_one }
  have hkey : ∀ y : N₁[W.over],
      ((degreeOnNumericalQuotient W.structureMap H_W y : ℤ) : ℝ) =
        ampleCurveEnergy W.structureMap ωW y := by
    intro y
    have h1 := NumericalDivisorClass.curvePairing_mk_eq_ampleCurveEnergy
      W.structureMap H_W hH_W y
    rw [NumericalDivisorClass.curvePairing_mk] at h1
    exact h1
  let eqW : N₁[W.over] ≃+ NW := masterBlowupCurveEquiv X.over I
  let cc := coord.comp eqW.toAddMonoidHom
  let rk := (degreeOnNumericalQuotient W.structureMap H_W).comp
    (eqW.symm.toAddMonoidHom.comp (e.symm.toAddMonoidHom.comp proj))
  have hrk (d : N₁[W.over]) : rk (cc d) = degreeOnNumericalQuotient W.structureMap H_W d := by
    have he : proj (cc d) = e (eqW d) := by
      apply Subtype.ext
      change ((cc d).1, ![(cc d).2 0, (cc d).2 1, 0]) = cc d
      refine Prod.ext rfl ?_
      funext k
      fin_cases k <;> rfl
    change degreeOnNumericalQuotient W.structureMap H_W (eqW.symm (e.symm (proj (cc d)))) = _
    rw [he, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  have hlift (l) (hl : l ∈ lat.2.1.1) :
      ∃ d : effectiveNumericalCurveClasses W.structureMap, cc d.val = l := by
    obtain ⟨s,hs,rfl⟩ := hl
    refine ⟨⟨eqW.symm s, masterBlowupCurveEquiv_symm_mem_effective X.over I hs⟩, ?_⟩
    change coord (eqW (eqW.symm s)) = coord s
    rw [AddEquiv.apply_symm_apply]
  have hpos (d : effectiveNumericalCurveClasses W.structureMap) (hd : d ≠ 0) :
      0 < rk (cc d.val) := by
    have h := effectiveCurveEnergy_pos W ωW d hd
    rw [hrk]
    exact_mod_cast (show (0 : ℝ) < (degreeOnNumericalQuotient W.structureMap H_W d.val : ℤ)
      from (hkey d.val).symm ▸ h)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
    smoothOfRelativeDimension_dim Y
  let TY := tangentDeterminant (R := ℂ) (X := Y.over.left) (TopologicalSpace.dim Y.over.left)
  let HY := (InvertibleSheaf.pullback i.left).obj H_W
  have hproj := restrictedAmpleProjectionFormula (Z := Y) (Y := W) i.left (Over.w i) H_W hH_W
  let _ : CompactSpace Y.scheme := QuasiCompact.compactSpace_of_compactSpace Y.structureMap
  obtain ⟨n, hn⟩ := exists_abs_degree_le_ample_degree Y.structureMap HY TY hproj.1
  refine ⟨rk, 2 * (n : ℤ) + 2, by omega, ?_, ?_, ?_⟩
  · intro l hl h0
    obtain ⟨d,rfl⟩ := hlift l hl
    apply hpos d
    rintro rfl
    exact h0 (map_zero cc)
  · intro t
    refine ((effectiveCurveEnergy_finite W ωW ((t : ℝ) + 1)).image
      (fun d => cc d.val)).subset ?_
    rintro l ⟨hl,ht⟩
    obtain ⟨d,rfl⟩ := hlift l hl
    refine ⟨d, ?_, rfl⟩
    change ampleCurveEnergy W.structureMap ωW d.val < (t : ℝ) + 1
    rw [← hkey, ← hrk]
    have ht' : ((rk (cc d.val) : ℤ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  · intro d
    let q := numericalInclusionPushforward (Z := Y) (Y := W) i.left (Over.w i) d
    have hdeg : 2 * numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left)
          (TopologicalSpace.dim Y.over.left) d = 2 * degreeOnNumericalQuotient Y.structureMap TY d.val := by
      rw [← actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree Y.over
        (TopologicalSpace.dim Y.over.left) d]
      change gradingOfCurveMonomials (k := ℂ) (X := Y.over.left)
        (TopologicalSpace.dim Y.over.left) 0 (d.val, 0) = _
      simp [gradingOfCurveMonomials, TY, tangentDeterminant] <;> rfl
    have hp := hproj.2 d
    change ((degreeOnNumericalQuotient Y.structureMap HY d.val : ℤ) : ℝ) =
      ((degreeOnNumericalQuotient W.structureMap H_W q.val : ℤ) : ℝ) at hp
    have hb := abs_degreeOnNumericalQuotient_le_of_ample_bound Y.structureMap HY TY n hn d
    rw [Int.cast_inj.mp hp, ← hrk] at hb
    have hq : 0 ≤ rk (cc q.val) := by
      by_cases h : q = 0
      · rw [h]
        exact le_of_eq (by rw [show (0 : effectiveNumericalCurveClasses W.structureMap).val = 0 from rfl,
          map_zero, map_zero])
      exact (hpos q h).le
    rw [hdeg]
    change _ ≤ _ * rk (cc q.val)
    linarith [le_abs_self (degreeOnNumericalQuotient Y.structureMap TY d.val)]

end HodgeAtoms
