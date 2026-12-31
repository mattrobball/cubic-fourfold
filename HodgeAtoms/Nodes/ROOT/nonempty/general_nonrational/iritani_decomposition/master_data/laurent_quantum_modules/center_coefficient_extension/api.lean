module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

set_option quotPrecheck false
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

section

variable (X Z : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S), ModObj T.X Pline)
    (g : degenerationGeometry X.over I model)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp)
    (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))

variable (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hd : ∀ i, d (j i) = e i)

local notation "Bcenter" => actualZBulkSeriesRing Z AZ hAZ L φ e hφ hunit

include hN in
set_option cleanup.letToHave false in
/-- The chosen center extension realizes the geometric substitution with its
curve pushforward, normal Chern shift and ample weight. -/
theorem centerCoefficientExtensionHom_spec :
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let lat := equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model g
    ∀ (φX : (NX × (Fin 3 → ℤ)) →+ ℝ) (hφX : ∀ x ∈ lat.2.1.2.1, x ≠ 0 → 0 < φX x)
      (φXt : (NX × (Fin 3 → ℤ)) →+ ℝ) (hφXt : ∀ x ∈ lat.2.1.2.2, x ≠ 0 → 0 < φXt x),
    let A := (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim model g ω
      φX hφX φXt hφXt d).2.2.2.1
    let B := Bcenter
    let i : Z.scheme ⟶ X.scheme := eZ.hom.left ≫ I.subschemeι
    letI : IsClosedImmersion i := by dsimp only [i]; infer_instance
    let hi : i ≫ X.structureMap = Z.structureMap := by
      rw [Category.assoc]
      exact Over.w eZ.hom
    let MZ := effectiveNumericalCurveClasses Z.over.hom
    let ρ := (degreeOnNumericalQuotient Z.over.hom
      ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N)).comp MZ.subtype
    let ν := (if Even (r : ℤ) then (1 : ℤ) else 2) • ρ
    let QW := lat.2.1.1
    let degC := lat.1.2.2.2.comp QW.subtype
    let degA : ℤ := if Even (r : ℤ) then -2 else -1
    let hdegA : degA < 0 := by dsimp only [degA]; split_ifs <;> decide
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let F : B →+* A := centerCoefficientExtensionHom X Z I eZ r hr hcodim model g ω N hN
      AZ hAZ L φ e hφ hunit d j hj hd φX hφX φXt hφXt
    ∃ (π : MZ →+ QW) (laur : LaurentGradedCompletionData ℂ 2 degA)
      (wt : QW →+ ℝ) (hwt : ∀ q, 0 ≤ wt q),
      let tgt := @coneBulkGradedCompletion ℂ inferInstance
        laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 laur.2.2.2.2.2.1
        laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1 QW inferInstance degC wt hwt d
      laur = laurentGradedCompletion ℂ 2 (by decide) degA hdegA ∧
      IsBlowupAmpleCurveWeight ℂ X.over I r hr hcodim model g ω wt ∧
      (∀ c, (π c).1 = ((numericalInclusionPushforward i hi c).1, 0)) ∧
      (∀ c, ((r : ℤ) - 1) * ν c = (s : ℤ) * ρ c) ∧
      centerLaurentSeriesSubstitutionSpec Z AZ hAZ L φ e hφ hunit d j hj hd
        QW degC wt degA laur tgt π ν A F := by
  intro NX lat φX hφX φXt hφXt
  exact (centerCoefficientExtension X Z I eZ r hr hcodim model g ω N hN AZ hAZ L φ e hφ hunit
    d j hj hd φX hφX φXt hφXt).choose_spec

end

end HodgeAtoms
