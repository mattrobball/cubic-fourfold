module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.parity_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial.novikov_to_bulk_single.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.substitution_euler_curve_monomial_zfree_novikov_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.smoothCenterBlowupVariety_over
public import Mathlib.RingTheory.LaurentSeries
public import Hironaka.Scheme.BlowUp.BlowUpAlong
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.curve_monomials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.descended_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.pushforward_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.divisor_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import Mathlib.Algebra.BigOperators.Finprod

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped BigOperators Classical DirectSum TensorProduct MonObj AlgebraicGeometry

namespace HodgeAtoms

open Nodes.«def».proper_numerical_curve_pushforward

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false
set_option linter.unusedSectionVars false

private theorem ite_decidable_congr {M : Type*} (P : Prop) {i₁ i₂ : Decidable P} (x y : M) :
    @ite M P i₁ x y = @ite M P i₂ x y :=
  congrArg (fun i : Decidable P => @ite M P i x y) (Subsingleton.elim i₁ i₂)

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
section

attribute [local irreducible] degreewiseBulkCoordinateCompletion
attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice blowupTargetCompletion blowupLaurent
attribute [local irreducible] coneBulkCoefficient IsNovikovImage

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
  (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
  (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
    (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
  (ℓX : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓX x)
  (hiX : ℓX ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
  (ℓXt : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
  (hiXt : ℓXt ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

local notation "X̃" => smoothCenterBlowupVariety X I r hr hcodim

local notation "Eff[" V "]" => ↥(effectiveNumericalCurveClasses (V).structureMap)
set_option cleanup.letToHave false in
/-- The three curve monomials map into the common Novikov graph. -/
theorem translatedEulerCurveImages
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (X̃).scheme) (hAXt : IsAmple (X̃).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : Function.Injective jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (hg : g = masterDegenerationGeometryStandard gKir)
    (n : ℕ) (hn : 0 < n) (hd : (if Even r then r - 1 else 2 * (r - 1)) ∣ n)
    {σ : Type} (hb : σ → {i : ℕ // 0 < i}) (hi : Function.Injective hb)
    (he : ∀ i, Even (db (hb i)))
    {MY : Type} [AddCommMonoid MY] (energy : MY →+ ℝ)
    (emb : MY →+ ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) × (Fin 3 → ℤ)))
    (hinj : Function.Injective emb)
    (liftBase : Eff[X] → MY) (hLift : ∀ d, emb (liftBase d) = (d.val, 0)) :
  let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db
  let toCompletion := (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
  letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  let bcr := blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db
  let eta := coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
    AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
  let FX : actualZBulkSeriesRing X AX hAX LX φX eX hφX hunitX →+* 𝔸 :=
    (((bcr.2.2.2.2.2.2.1).1.hom).toRingHom).comp eta.1
  let FXt : actualZBulkSeriesRing (X̃) AXt hAXt LXt φXt eXt hφXt hunitXt →+* 𝔸 :=
    (((bcr.2.2.2.2.2.2.2.1).1.hom).toRingHom).comp eta.2
  let FZ : actualZBulkSeriesRing Z AZ hAZ LZ φZ eC hφZ hunitZ →+* 𝔸 :=
    centerCoefficientExtensionHom X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ hdZ ℓX hℓX ℓXt hℓXt

  let s := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
  let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ := fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k
  let mon (J : σ →₀ ℕ) := J.mapDomain (fun i => (⟨hb i, he i⟩ :
      {a : {n : ℕ // 0 < n} // Even (db a)}))
  ∀ (ρ : (blowupLaurent ℂ (r : ℤ)).1 →+* LaurentSeries ℂ),
    (∀ y k, (ρ y).coeff k = if (↑(n / s) : ℤ) ∣ k then lc (k / ↑(n / s)) y else 0) →
    (∀ β : MY, ∃ c : tc.1, c.val = emb β) →
    ∀ G : Subalgebra ℂ (𝔸 × MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)),
    (∀ x y, (x,y) ∈ G ↔
      (∀ (c : tc.1) (J : σ →₀ ℕ), (∀ β, c.val ≠ emb β) →
        ρ (coneBulkCoefficient (d := db) tc.2.2.2 c (mon J, ∅) (toCompletion x)) = 0) ∧
        IsNovikovImage (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1) (d := db)
          tc.2.2.2 lc (n / s) emb energy hb he (toCompletion x) y) →
    letI : IsProper I.blowUpπ :=
      letI := LocallyOfFiniteType.isLocallyNoetherian X.structureMap
      Scheme.IdealSheafData.blowUp.isProper_π I
    let blowupIso := eqToIso (smoothCenterBlowupVariety_over X I r hr hcodim)
    let p : (X̃).scheme ⟶ X.scheme := blowupIso.hom.left ≫ I.blowUpπ
    let hp : p ≫ X.structureMap = (X̃).structureMap :=
      (Category.assoc _ _ _).trans (Over.w blowupIso.hom)
    letI : IsProper p := show IsProper (blowupIso.hom.left ≫ I.blowUpπ) from inferInstance
    let pushRaw := properNumericalCurvePushforward p hp
    let pushT : Eff[(X̃)] →+ Eff[X] := AddMonoidHom.codRestrict
      (pushRaw.comp (effectiveNumericalCurveClasses (X̃).structureMap).subtype) _
      (fun β => SourceMapInjective.properPushforward_mem_effective p hp β.2)
    let exceptional := I.exceptionalDivisor
    let hExceptional : exceptional.IsEffectiveCartierIdeal :=
      (Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible exceptional).mpr
        (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I)
    let OExceptional :=
      «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
        exceptional hExceptional
    let comparisonPush := properNumericalCurvePushforward
      (v := (X̃).structureMap) (w := I.blowUpπ ≫ X.structureMap)
      blowupIso.hom.left (Over.w blowupIso.hom)
    let degreeT : Eff[(X̃)] →+ ℤ :=
      (degreeOnNumericalQuotient (I.blowUpπ ≫ X.structureMap) OExceptional).comp
        (comparisonPush.comp (effectiveNumericalCurveClasses (X̃).structureMap).subtype)
    let iZ : Z.scheme ⟶ X.scheme := eZ.hom.left ≫ I.subschemeι
    letI : IsClosedImmersion iZ := show IsClosedImmersion (eZ.hom.left ≫ I.subschemeι) from inferInstance
    let hiZ : iZ ≫ X.structureMap = Z.structureMap :=
      (Category.assoc _ _ _).trans (Over.w eZ.hom)
    let pushZ : Eff[Z] →+ Eff[X] := numericalInclusionPushforward (Z := Z) (Y := X) iZ hiZ
    let rho : Eff[Z] →+ ℤ := (degreeOnNumericalQuotient Z.over.hom
      ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N)).comp
      (effectiveNumericalCurveClasses Z.over.hom).subtype

    (∀ δ : Eff[(X̃)], (FXt (actualZBulkCurveMonomial (X̃) AXt hAXt LXt φXt eXt hφXt hunitXt δ),
      MvPowerSeries.C (σ := σ) (R := TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)
        (TauCeti.NovikovSeries.single (N := energy) (liftBase (pushT δ)) (HahnSeries.single ((n • degreeT) δ) 1))) ∈ G) ∧
    (∀ δ : Eff[X], (FX (actualZBulkCurveMonomial X AX hAX LX φX eX hφX hunitX δ),
      MvPowerSeries.C (σ := σ) (R := TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)
        (TauCeti.NovikovSeries.single (N := energy) (liftBase δ) (HahnSeries.single 0 1))) ∈ G) ∧
    (∀ δ : Eff[Z], (FZ (actualZBulkCurveMonomial Z AZ hAZ LZ φZ eC hφZ hunitZ δ),
      MvPowerSeries.C (σ := σ) (R := TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)
        (TauCeti.NovikovSeries.single (N := energy) (liftBase (pushZ δ)) (HahnSeries.single (((n / (r-1)) • rho) δ) 1))) ∈ G) := by
  intro tc toCompletion bcr eta FX FXt FZ s lc mon ρ hρ hmem G hG
  let := (blowupLaurent ℂ (r : ℤ)).2.1
  let := (blowupLaurent ℂ (r : ℤ)).2.2.1
  rw [ramificationIndex_eq_ite r hr] at hd
  change s ∣ n at hd
  have hm : 0 < n / s := by
    refine Nat.div_pos (Nat.le_of_dvd hn hd) ?_
    dsimp only [s]
    rw [← ramificationIndex_eq_ite r hr]
    split <;> omega
  have desc := descendedNovikovCoefficients_injective X Z I eZ r hr hcodim g ω N hN
    ℓX hℓX hiX ℓXt hℓXt hiXt db gKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg
  have curves := novikovGraph_curveMonomials
    (GS := (blowupLaurent ℂ (r : ℤ)).2.2.2.1) (A := 𝔸) (MY := MY) (σ := σ)
    (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1) (d := db) tc.2.2.2 toCompletion
    lc (n / s) ρ hρ emb hinj energy hb he G hG hm hi hmem
  have scale (d : ℤ) : (↑(n / s) : ℤ) * (↑s * d) = n • d := by
    rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hd, nsmul_eq_mul]
  have stride (d : ℤ) : (↑(n / s) : ℤ) * ((↑s / ↑(r - 1 : ℕ)) * d) = (n / (r - 1)) • d := by
    have hh : r - 1 ∣ s := by
      change r - 1 ∣ ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
      rw [← ramificationIndex_eq_ite r hr]
      split
      · exact dvd_refl _
      · exact dvd_mul_left _ _
    rw [← mul_assoc, ← Int.natCast_ediv, ← Nat.cast_mul, Nat.div_mul_div hd hh, nsmul_eq_mul]
  intro blowupIso p hp pushRaw pushT exceptional hExceptional OExceptional comparisonPush degreeT iZ hiZ pushZ rho
  refine ⟨?_, ?_, ?_⟩
  · let : IsProper I.blowUpπ :=
      let := LocallyOfFiniteType.isLocallyNoetherian X.structureMap
      Scheme.IdealSheafData.blowUp.isProper_π I
    let : IsProper (I.blowUpπ ≫ X.over.hom) := inferInstance
    let pp := properNumericalCurvePushforward (v := I.blowUpπ ≫ X.over.hom)
      (w := X.over.hom) I.blowUpπ rfl
    let dd := degreeOnNumericalQuotient (I.blowUpπ ≫ X.over.hom) g.ordinaryCartier.toInvertibleSheaf.dual
    refine curves (X̃) AXt hAXt LXt φXt eXt hφXt hunitXt FXt
      (fun d => (pp d.val, 0)) (fun d => ↑s * dd d.val) (fun δ => liftBase (pushT δ)) (n • degreeT)
      ?_ ?_ (fun f c J k => (desc.1 f c (mon J, ∅) 0 k).2.trans
        (finsum_congr fun _ => ite_decidable_congr _ _ _))
    · intro δ
      refine (hLift (pushT δ)).trans ?_
      change (properNumericalCurvePushforward (v := I.blowUpπ ≫ X.over.hom) (w := X.over.hom)
        (𝟙 I.blowUp ≫ I.blowUpπ) (by rw [Category.id_comp]) δ.val, 0) = (pp δ.val, 0)
      have hpush : ∀ (f : I.blowUp ⟶ X.scheme) [IsProper f]
          (hf : f ≫ X.over.hom = I.blowUpπ ≫ X.over.hom), f = I.blowUpπ →
          properNumericalCurvePushforward f hf δ.val = pp δ.val := by
        rintro f _ hf rfl
        rfl
      exact Prod.ext (hpush (𝟙 I.blowUp ≫ I.blowUpπ) (by rw [Category.id_comp]) (Category.id_comp _)) rfl
    · intro δ
      refine (scale (dd δ.val)).trans ?_
      rw [AddMonoidHom.smul_apply]
      apply congrArg (fun x : ℤ => n • x)
      have hx : I.exceptionalDivisor.IsEffectiveCartierIdeal :=
        (Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible I.exceptionalDivisor).mpr
          (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I)
      refine (degree_dual_toInvertibleSheaf_eq_divisor (I.blowUpπ ≫ X.over.hom)
        I.exceptionalDivisor g.ordinaryCartier hx δ.val).trans ?_
      apply congrArg (degreeOnNumericalQuotient (I.blowUpπ ≫ X.over.hom)
        («ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf» I.exceptionalDivisor hx))
      exact (DFunLike.congr_fun
        (Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward_id
          (I.blowUpπ ≫ X.over.hom)) δ.val).symm
  · exact curves X AX hAX LX φX eX hφX hunitX FX (fun δ => (δ.val, 0)) (fun _ => 0) liftBase (fun _ => 0)
      hLift (fun _ => mul_zero _) (fun f c J k => (desc.2.1 f c (mon J, ∅) 0 k).2.trans
        (finsum_congr fun _ => ite_decidable_congr _ _ _))
  · let : IsClosedImmersion iZ := show IsClosedImmersion (eZ.hom.left ≫ I.subschemeι) from inferInstance
    let pp := properNumericalCurvePushforward iZ hiZ
    let dd := degreeOnNumericalQuotient Z.over.hom
      ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N)
    exact curves Z AZ hAZ LZ φZ eC hφZ hunitZ FZ (fun d => (pp d.val, 0))
      (fun d => (↑s / ↑(r - 1 : ℕ)) * dd d.val) (fun δ => liftBase (pushZ δ)) ((n / (r-1)) • rho)
      (fun δ => (hLift (pushZ δ)).trans (congrArg (fun x => (x, (0 : Fin 3 → ℤ))) (numericalInclusionPushforward_coe iZ hiZ δ)))
      (fun δ => stride (dd δ.val)) (fun f c J k => (desc.2.2 f c (mon J, ∅) 0 k).2.trans
        (finsum_congr fun _ => ite_decidable_congr _ _ _))

end
end HodgeAtoms
