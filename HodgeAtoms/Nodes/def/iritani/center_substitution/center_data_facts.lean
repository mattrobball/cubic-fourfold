module

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.lattice_rank
import HodgeAtoms.Nodes.def.iritani.effective_curve_energy
import HodgeAtoms.Nodes.def.ample_numerical_divisor_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass ampleCurveEnergy)
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The numerical curve group of a smooth projective variety has an integral degree which is
positive on nonzero effective classes and has finite sublevel sets on them. -/
theorem exists_effective_integral_rank (Y : SmoothProjectiveComplexVariety) :
    ∃ RK : N₁[Y.over] →+ ℤ,
      (∀ y ∈ effectiveNumericalCurveClasses Y.structureMap, y ≠ 0 → 0 < RK y) ∧
      ∀ n : ℤ, {y | y ∈ effectiveNumericalCurveClasses Y.structureMap ∧ RK y ≤ n}.Finite := by
  classical
  let _ : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
  let _ : IsGrothendieckProjective (Y.scheme ↘ Spec (.of ℂ)) :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  obtain ⟨H_Y, hH_Y⟩ := HodgeAtoms.projectiveHasAmpleInvertibleSheaf ℂ Y.scheme
  let ωY : AmpleRealDivisorClass Y.scheme :=
    { count := 1
      count_pos := Nat.one_pos
      lineBundle := fun _ => H_Y
      lineBundle_ample := fun _ => hH_Y
      coefficient := fun _ => 1
      coefficient_pos := fun _ => zero_lt_one }
  have hkey : ∀ y : N₁[Y.over],
      ((degreeOnNumericalQuotient Y.structureMap H_Y y : ℤ) : ℝ) =
        ampleCurveEnergy Y.structureMap ωY y := by
    intro y
    have h1 := NumericalDivisorClass.curvePairing_mk_eq_ampleCurveEnergy
      Y.structureMap H_Y hH_Y y
    rw [NumericalDivisorClass.curvePairing_mk] at h1
    exact h1
  refine ⟨degreeOnNumericalQuotient Y.structureMap H_Y, ?_, ?_⟩
  · intro y hy hy0
    have hpos : 0 < ampleCurveEnergy Y.structureMap ωY y := by
      have h := effectiveCurveEnergy_pos Y ωY ⟨y, hy⟩ (by
        intro h'
        exact hy0 (congrArg Subtype.val h'))
      exact h
    rw [← hkey y] at hpos
    exact_mod_cast hpos
  · intro n
    have hfin := effectiveCurveEnergy_finite Y ωY ((n : ℝ) + 1)
    refine (hfin.image Subtype.val).subset fun y hy => ?_
    obtain ⟨hy_mem, hrk⟩ := hy
    refine ⟨⟨y, hy_mem⟩, ?_, rfl⟩
    change ampleCurveEnergy Y.structureMap ωY y < (n : ℝ) + 1
    rw [← hkey y]
    have : ((degreeOnNumericalQuotient Y.structureMap H_Y y : ℤ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hrk
    linarith

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The Novikov exponent of the center is the restriction of two homomorphisms on its numerical
curve group. -/
theorem exists_center_exponent_hom :
    ∃ (push : N₁[(masterCenterNormalData X I r hr codimension).1.over] →+
        N₁[X.over] × (Fin 3 → ℤ))
      (rd : N₁[(masterCenterNormalData X I r hr codimension).1.over] →+ ℤ),
      ∀ d : effectiveNumericalCurveClasses
          (masterCenterNormalData X I r hr codimension).1.structureMap,
        (masterFourierNovikovExponents X I r hr codimension g).2.2 d = (push d.val, rd d.val) := by
  classical
  let data := masterCenterNormalData X I r hr codimension
  let Z := data.1
  let incl : Z.scheme ⟶ X.scheme := data.2.1.hom.left ≫ I.subschemeι
  have inclClosed : IsClosedImmersion incl := by
    dsimp only [incl]
    infer_instance
  have inclProper : IsProper incl := by
    dsimp only [incl]
    infer_instance
  have commutes : incl ≫ X.structureMap = Z.structureMap := by
    rw [Category.assoc]
    exact Over.w data.2.1.hom
  haveI := inclProper
  let push : N₁[Z.over] →+ (N₁[X.over] × (Fin 3 → ℤ)) :=
    { toFun := fun y => (properNumericalCurvePushforward incl commutes y, 0)
      map_zero' := by
        ext <;> simp
      map_add' := by
        intro a b
        ext <;> simp }
  let rd : N₁[Z.over] →+ ℤ :=
    degreeOnNumericalQuotient Z.over.hom
      ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj data.2.2.2.2.2.2.1)
  refine ⟨push, rd, fun d => ?_⟩
  have hfst := masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d
  have hsnd := masterFourierNovikovExponents_center_snd X I r hr codimension g d
  apply Prod.ext
  · show ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).1 = push d.val
    rw [hfst]
    rfl
  · show ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 = (push d.val, rd d.val).2
    rw [hsnd]

/-- The lattice coordinate of an effective curve class of the master space is effective and
determines the class. -/
theorem master_curve_coordinate_mem_and_injective :
    letI : IsProjective (masterBlowup X.over I).hom := (masterBlowupStableMapTarget X I).2.2
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    (∀ d : effectiveNumericalCurveClasses (masterBlowup X.over I).hom,
      lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) ∈ lat.2.1.1) ∧
    Function.Injective fun d : effectiveNumericalCurveClasses (masterBlowup X.over I).hom =>
      lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) := by
  letI : IsProjective (masterBlowup X.over I).hom := (masterBlowupStableMapTarget X I).2.2
  refine ⟨fun d => ?_, fun d₁ d₂ h => ?_⟩
  · letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2)
          (Spec (CommRingCat.of ℂ)))).hom) := masterBlowup_blowUpπ_comp_hom_isProper X.over I
    show (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1
        (masterBlowupCurveEquiv X.over I d.val) ∈
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    have hQ : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 =
        (effectiveNumericalCurveClasses ((masterBlowupCentre X.over I).blowUpπ ≫
          (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2)
            (Spec (CommRingCat.of ℂ)))).hom)).map
          (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1 :=
      (equivariantCurveLattice_coordinates ℂ X.over I r hr codimension _ g).2
    rw [hQ]
    exact AddSubmonoid.mem_map.mpr ⟨masterBlowupCurveEquiv X.over I d.val,
      masterBlowupCurveEquiv_mem_effective X.over I d.2, rfl⟩
  · apply Subtype.ext
    apply (masterBlowupCurveEquiv X.over I).injective
    have hcoord : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1 =
        (blowupCurveCoordinateHomomorphism ℂ X.over I r hr codimension _ g).1 :=
      (equivariantCurveLattice_coordinates ℂ X.over I r hr codimension _ g).1
    rw [hcoord] at h
    exact HodgeAtoms.BlowupCoefficientRings.blowupCurveCoordinate_injective
      ℂ X.over I r hr codimension _ g h

end HodgeAtoms

