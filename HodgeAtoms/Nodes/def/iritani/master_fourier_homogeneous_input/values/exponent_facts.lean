module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.pushforward_exceptional_pair_determines_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_degree_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.finite_ample_energy_sublevel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.one_cycle_pairing_picard_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Nodes.Concepts.SmoothConnectedClosedSubvariety.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.canonical_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.quotient_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_degree_relation

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The source Novikov exponent `ex.1` is additive, vanishes only at zero, has finite
fibres, lands in the source chamber cone, and the lattice weight is even-valued. -/
@[blueprint "master_fourier_homogeneous_input_values_exponent_source_facts"]
theorem sourceExponentFacts (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let ex := masterFourierNovikovExponents X I r hr codimension g
    (∀ d d', ex.1 (d + d') = ex.1 d + ex.1 d') ∧ (∀ d, ex.1 d = 0 → d = 0) ∧
      (∀ x, {d | ex.1 d = x}.Finite) ∧ (∀ d, ex.1 d ∈ lat.2.1.2.1) ∧
      ∀ l, Even (lat.1.2.2.2 l) := by
  intro lat ex
  have hinj : Function.Injective (fun d => ex.1 d) := by
    intro d₁ d₂ h
    apply Subtype.ext
    have h1 : (ex.1 d₁).1 = (ex.1 d₂).1 := congrArg Prod.fst h
    rw [masterFourierNovikovExponents_fst, masterFourierNovikovExponents_fst] at h1
    exact h1
  refine ⟨?_, ?_, ?_, (masterFourierNovikovExponents_mem_cones X I r hr codimension g).1,
    fun l => equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g l⟩
  · intro d d'
    rw [masterFourierNovikovExponents_fst, masterFourierNovikovExponents_fst,
      masterFourierNovikovExponents_fst]
    rfl
  · intro d hd
    have h0 : ex.1 (0 : effectiveNumericalCurveClasses X.structureMap) = 0 := by
      rw [masterFourierNovikovExponents_fst]
      rfl
    exact hinj (hd.trans h0.symm)
  · intro x
    exact (Set.finite_singleton x).preimage hinj.injOn

/-- The blowup Novikov exponent `ex.2.1` is additive, vanishes only at zero, has finite
fibres, lands in the blowup chamber cone, and the lattice weight is even-valued. -/
@[blueprint "master_fourier_homogeneous_input_values_exponent_blowup_facts"]
theorem blowupExponentFacts (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let ex := masterFourierNovikovExponents X I r hr codimension g
    (∀ d d', ex.2.1 (d + d') = ex.2.1 d + ex.2.1 d') ∧ (∀ d, ex.2.1 d = 0 → d = 0) ∧
      (∀ x, {d | ex.2.1 d = x}.Finite) ∧ (∀ d, ex.2.1 d ∈ lat.2.1.2.2) ∧
      ∀ l, Even (lat.1.2.2.2 l) := by
  intro lat ex
  haveI : IsProjective X.over.hom := X.projective
  haveI : IsProper X.over.hom := inferInstance
  haveI : IsProper I.blowUpπ := by
    letI := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π I
  haveI : IsProper (Bl[X.over,I]).hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  let push : _ →+ _ := properNumericalCurvePushforward I.blowUpπ
    (rfl : I.blowUpπ ≫ X.over.hom = (Bl[X.over,I]).hom)
  let exc : _ →+ ℤ := degreeOnNumericalQuotient (Bl[X.over,I]).hom
    g.ordinaryCartier.toInvertibleSheaf.dual
  have hkey : ∀ d, ex.2.1 d = (push d.val, ![0, -exc d.val, exc d.val]) :=
    fun d => masterFourierNovikovExponents_blowup_apply X I r hr codimension g d
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  have hdX_eq := dimSubAdd X I r hr codimension
  have hrd : r ≤ TopologicalSpace.dim X.over.left := by omega
  haveI : SmoothOfRelativeDimension
      (TopologicalSpace.dim X.over.left - r) (I.subschemeι ≫ X.over.hom) := by
    have h := SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
    have hdimZ : TopologicalSpace.dim I.subscheme =
        TopologicalSpace.dim X.over.left - r := by omega
    rwa [hdimZ] at h
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom)
  haveI : SmoothOfRelativeDimension
      (TopologicalSpace.dim X.over.left - r) (I.subschemeι ≫ X.structureMap) :=
    inferInstanceAs (SmoothOfRelativeDimension
      (TopologicalSpace.dim X.over.left - r) (I.subschemeι ≫ X.over.hom))
  haveI : FiniteType X.structureMap := by
    haveI : LocallyOfFiniteType X.structureMap :=
      inferInstanceAs (LocallyOfFiniteType X.over.hom)
    haveI : QuasiCompact X.structureMap := inferInstanceAs (QuasiCompact X.over.hom)
    exact FiniteType.mk
  haveI : FiniteType (I.subschemeι ≫ X.structureMap) := FiniteType.mk
  haveI : Smooth (I.subschemeι ≫ X.structureMap) :=
    inferInstanceAs (Smooth (I.subschemeι ≫ X.over.hom))
  let O_D := «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
    I.exceptionalDivisor
    ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible I.exceptionalDivisor).mpr
      (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I))
  have hODE : ∀ β, degreeOnNumericalQuotient (Bl[X.over,I]).hom O_D β = exc β := by
    intro β
    obtain ⟨ρ, hρ⟩ := HodgeAtoms.BlowupCoefficientRings.oneCyclePairing_picardHom (Bl[X.over,I]).hom
    have hclass : LineBundleClass.mk O_D =
        LineBundleClass.mk g.ordinaryCartier.toInvertibleSheaf.dual := by
      rw [LineBundleClass.mk_eq_mk_iff]
      refine ⟨?_⟩
      rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj,
        AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
      exact (SheafOfModules.dualIso (sheafToModulesIso I.exceptionalDivisor)).symm
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective β
    calc degreeOnNumericalQuotient (Bl[X.over,I]).hom O_D β
        = oneCyclePairing (Bl[X.over,I]).hom O_D z := by
          rw [← hz]
          exact degreeOnNumericalQuotient_mk _ _ _
      _ = ρ (Additive.ofMul (LineBundleClass.mk O_D)) z :=
          (DFunLike.congr_fun (hρ O_D) z).symm
      _ = ρ (Additive.ofMul (LineBundleClass.mk g.ordinaryCartier.toInvertibleSheaf.dual)) z :=
          congrArg (fun L => ρ (Additive.ofMul L) z) hclass
      _ = oneCyclePairing (Bl[X.over,I]).hom g.ordinaryCartier.toInvertibleSheaf.dual z :=
          DFunLike.congr_fun (hρ _) z
      _ = degreeOnNumericalQuotient (Bl[X.over,I]).hom
            g.ordinaryCartier.toInvertibleSheaf.dual β := by
          rw [← hz]
          exact (degreeOnNumericalQuotient_mk _ _ _).symm
      _ = exc β := rfl
  have hZ : SmoothConnectedClosedSubvariety X.structureMap I.subschemeι
      (I.subschemeι ≫ X.structureMap) :=
    SmoothConnectedClosedSubvariety.of_isClosedImmersion rfl
  have hinjPair := pushforwardExceptionalPairDeterminesClass X
    (TopologicalSpace.dim X.over.left) r I hZ hr hrd
  have hinj : Function.Injective (fun d => ex.2.1 d) := by
    intro d₁ d₂ h
    apply Subtype.ext
    change ex.2.1 d₁ = ex.2.1 d₂ at h
    rw [hkey d₁, hkey d₂] at h
    have hpush : push d₁.val = push d₂.val := congrArg Prod.fst h
    have hexc : exc d₁.val = exc d₂.val := by
      have h2 := congrFun (congrArg Prod.snd h) 1
      simp at h2
      exact h2
    have hdeg : degreeOnNumericalQuotient (Bl[X.over,I]).hom O_D d₁.val =
        degreeOnNumericalQuotient (Bl[X.over,I]).hom O_D d₂.val := by
      rw [hODE d₁.val, hODE d₂.val, hexc]
    exact hinjPair (Prod.ext hpush hdeg)
  refine ⟨?_, ?_, ?_, (masterFourierNovikovExponents_mem_cones X I r hr codimension g).2.1,
    fun l => equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g l⟩
  · intro d d'
    rw [hkey, hkey, hkey]
    have hval : (d + d').val = d.val + d'.val := rfl
    have hpush : push (d.val + d'.val) = push d.val + push d'.val := map_add _ _ _
    have hexc : exc (d.val + d'.val) = exc d.val + exc d'.val := map_add _ _ _
    rw [hval, hpush, hexc]
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> simp [Pi.add_apply] <;> ring
  · intro d hd
    have h0 : ex.2.1 (0 : effectiveNumericalCurveClasses
        (smoothCenterBlowupVariety X I r hr codimension).structureMap) = 0 := by
      rw [hkey]
      simp only [AddSubmonoid.coe_zero]
      refine Prod.ext (map_zero _) ?_
      funext i
      fin_cases i
      · rfl
      · exact neg_eq_zero.mpr (map_zero _)
      · exact map_zero _
    exact hinj (hd.trans h0.symm)
  · intro x
    exact (Set.finite_singleton x).preimage hinj.injOn

/-- The center Novikov exponent `ex.2.2` is additive, vanishes only at zero, has finite
fibres, its first component lands in the effective cone, and its weight
`wt l₁ − 2l₂` is twice the tangent first Chern degree on the center. -/
@[blueprint "master_fourier_homogeneous_input_values_exponent_center_facts"]
theorem centerExponentFacts (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    [IsProper (((masterCenterNormalData X I r hr codimension).1.over.left) ↘ Spec (.of ℂ))]
    [SmoothOfRelativeDimension
      (TopologicalSpace.dim ((masterCenterNormalData X I r hr codimension).1.over.left))
      (((masterCenterNormalData X I r hr codimension).1.over.left) ↘ Spec (.of ℂ))] :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let Z := (masterCenterNormalData X I r hr codimension).1
    (∀ d d', ex.2.2 (d + d') = ex.2.2 d + ex.2.2 d') ∧ (∀ d, ex.2.2 d = 0 → d = 0) ∧
      (∀ x, {d | ex.2.2 d = x}.Finite) ∧ (∀ d, (ex.2.2 d).1 ∈ lat.2.1.1) ∧
      ∀ d, lat.1.2.2.2 (ex.2.2 d).1 - 2 * (ex.2.2 d).2 = 2 *
        numericalTangentFirstChernDegree (k := ℂ) (X := Z.over.left)
          (TopologicalSpace.dim Z.over.left) d := by
  intro lat ex Z
  let data := masterCenterNormalData X I r hr codimension
  let incl : Z.scheme ⟶ X.scheme := data.2.1.hom.left ≫ I.subschemeι
  letI : IsClosedImmersion incl := by dsimp only [incl]; infer_instance
  let commutes : incl ≫ X.structureMap = Z.structureMap := by
    rw [Category.assoc]
    exact Over.w data.2.1.hom
  let N : FixedRank Z.scheme r := data.2.2.2.2.2.2.1
  have hN : Nonempty (N.1.obj ≅ SheafOfModules.dual incl.conormal.obj) :=
    ⟨data.2.2.2.2.2.2.2.1⟩
  have hf : ∀ d, (ex.2.2 d).1 =
      ((numericalInclusionPushforward incl commutes d).val, (0 : Fin 3 → ℤ)) :=
    fun d => masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d
  have hsnd : ∀ d, (ex.2.2 d).2 =
      degreeOnNumericalQuotient Z.over.hom ((determinant Z.scheme r).obj N) d.val :=
    fun d => masterFourierNovikovExponents_center_snd X I r hr codimension g d
  haveI : IsProjective X.over.hom := X.projective
  haveI : IsProper X.over.hom := inferInstance
  haveI : IsProjective Z.over.hom := Z.projective
  haveI : IsProper Z.over.hom := inferInstance
  obtain ⟨P⟩ := (inferInstance : IsProjective X.structureMap).nonempty_presentation
  letI := P.isClosedImmersion
  letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) (ULift.{0} ℤ)) :=
    MvPolynomial.gradedAlgebra
  have hfℤ : ∀ i : Fin (P.ambientDimension + 1),
      MvPolynomial.X i ∈ MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) (ULift.{0} ℤ) 1 :=
    fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) i)
  have hleℤ : (HomogeneousIdeal.irrelevant
      (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) (ULift.{0} ℤ))).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X)) :=
    Proj.irrelevant_le_span_range_X _ _
  have hcoverℤ : (⨆ i, Proj.basicOpen (MvPolynomial.homogeneousSubmodule
      (Fin (P.ambientDimension + 1)) (ULift.{0} ℤ)) (MvPolynomial.X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top _ _ hleℤ
  haveI : CompactSpace (Proj (MvPolynomial.homogeneousSubmodule
      (Fin (P.ambientDimension + 1)) (ULift.{0} ℤ))) :=
    QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecZero _)
  let O1_Proj : TauCeti.AlgebraicGeometry.InvertibleSheaf
      (Proj (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) (ULift.{0} ℤ))) :=
    ⟨Proj.twistingSheaf _ 1, Proj.isInvertible_twistingSheaf_of_iSup_eq_top _ hfℤ hcoverℤ 1⟩
  have hO1_Proj : (TauCeti.AlgebraicGeometry.LineBundleClass.mk O1_Proj).IsAmple :=
    Proj.isAmple_twistingSheaf MvPolynomial.X hfℤ hcoverℤ Nat.one_pos
  let fstℙ := CategoryTheory.Limits.pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
    (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) (ULift.{0} ℤ))))
  haveI : MorphismProperty.IsStableUnderBaseChangeAlong (@IsAffineHom)
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) (ULift.{0} ℤ)))) :=
    ⟨fun pb hg => AlgebraicGeometry.isAffineHom_isStableUnderBaseChange.of_isPullback pb hg⟩
  haveI : IsAffineHom fstℙ := MorphismProperty.pullback_snd _ _ (by infer_instance)
  let O1_ℙ : TauCeti.AlgebraicGeometry.InvertibleSheaf
      (ProjectiveSpace (Fin (P.ambientDimension + 1)) (Spec (CommRingCat.of ℂ))) :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback fstℙ).obj O1_Proj
  have hO1_ℙ : HodgeAtoms.IsAmple
      (ProjectiveSpace (Fin (P.ambientDimension + 1)) (Spec (CommRingCat.of ℂ))) O1_ℙ := by
    show (TauCeti.AlgebraicGeometry.LineBundleClass.mk O1_ℙ).IsAmple
    rw [show TauCeti.AlgebraicGeometry.LineBundleClass.mk O1_ℙ =
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback fstℙ
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk O1_Proj) from
      (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk fstℙ O1_Proj).symm]
    exact hO1_Proj.pullback fstℙ
  let A_X : TauCeti.AlgebraicGeometry.InvertibleSheaf X.scheme :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback P.immersion).obj O1_ℙ
  have hA_X' : HodgeAtoms.IsAmple X.scheme A_X := by
    show (TauCeti.AlgebraicGeometry.LineBundleClass.mk A_X).IsAmple
    rw [show TauCeti.AlgebraicGeometry.LineBundleClass.mk A_X =
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback P.immersion
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk O1_ℙ) from
      (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk P.immersion O1_ℙ).symm]
    exact hO1_ℙ.pullback P.immersion
  let A_Z : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.scheme :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback incl).obj A_X
  have hA_Z : HodgeAtoms.IsAmple Z.scheme A_Z := by
    show (TauCeti.AlgebraicGeometry.LineBundleClass.mk A_Z).IsAmple
    rw [show TauCeti.AlgebraicGeometry.LineBundleClass.mk A_Z =
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback incl
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk A_X) from
      (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk incl A_X).symm]
    exact TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.pullback hA_X' incl
  have hP_Z : AlgebraicGeometry.IsGrothendieckProjective Z.structureMap :=
    smoothProjectiveComplexVariety_isGrothendieckProjective Z
  have henergy : ∀ d, degreeOnNumericalQuotient Z.over.hom A_Z d.val =
      degreeOnNumericalQuotient X.over.hom A_X
        (numericalInclusionPushforward incl commutes d).val := by
    intro d
    show degreeOnNumericalQuotient Z.over.hom
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback incl).obj A_X) d.val = _
    simpa [numericalInclusionPushforward] using
      quotientProjectionFormula (v := Z.over.hom) (w := X.over.hom) incl commutes A_X d.val
  refine ⟨fun d d' => masterFourierNovikovExponents_center_add X I r hr codimension g d d',
    ?_, ?_, (masterFourierNovikovExponents_mem_cones X I r hr codimension g).2.2, ?_⟩
  · intro d hd0
    by_contra hdne
    have h2 : (numericalInclusionPushforward incl commutes d).val = 0 := by
      have h1 := congrArg Prod.fst hd0
      rw [hf d] at h1
      exact congrArg Prod.fst h1
    have hpos : (0 : ℝ) < energyOnEffectiveNumericalClasses Z.structureMap A_Z d :=
      positiveEnergyOnEffectiveNumericalClasses Z A_Z hP_Z hA_Z d hdne
    have hval : energyOnEffectiveNumericalClasses Z.structureMap A_Z d =
        ((degreeOnNumericalQuotient X.over.hom A_X
          (numericalInclusionPushforward incl commutes d).val : ℤ) : ℝ) := by
      show ((degreeOnNumericalQuotient Z.structureMap A_Z d.val : ℤ) : ℝ) = _
      rw [show degreeOnNumericalQuotient Z.structureMap A_Z d.val =
        degreeOnNumericalQuotient Z.over.hom A_Z d.val from rfl, henergy d]
    rw [hval, h2] at hpos
    simp at hpos
  · intro x
    haveI hA_Z' : HodgeAtoms.IsAmple Z.scheme A_Z := hA_Z
    refine (finite_ampleEnergy_sublevel Z hP_Z A_Z hA_Z
      ((degreeOnNumericalQuotient X.over.hom A_X x.1.1 : ℤ) : ℝ)).subset ?_
    intro d hd
    have hval : (numericalInclusionPushforward incl commutes d).val = x.1.1 := by
      have h1 := congrArg Prod.fst hd
      rw [hf d] at h1
      exact congrArg Prod.fst h1
    show ((degreeOnNumericalQuotient Z.structureMap A_Z d.val : ℤ) : ℝ) ≤ _
    rw [show degreeOnNumericalQuotient Z.structureMap A_Z d.val =
      degreeOnNumericalQuotient Z.over.hom A_Z d.val from rfl, henergy d, hval]
  · intro d
    haveI : IsProper (X.over.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (IsProper X.over.hom)
    haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
        (X.over.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom)
    haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left)
        (Z.over.left ↘ Spec (.of ℂ)))
    have hw : lat.1.2.2.2 =
        grading_of_curve_monomials.gradingOfCurveMonomials (k := ℂ) (X := X.over.left)
          (TopologicalSpace.dim X.over.left) (r : ℤ) :=
      equivariantCurveLattice_weight X.over I r hr codimension _ g
        (TopologicalSpace.dim X.over.left)
    have hwt1 : lat.1.2.2.2 ((numericalInclusionPushforward incl commutes d).val, (0 : Fin 3 → ℤ)) =
        actualNovikovGrading X.over (TopologicalSpace.dim X.over.left)
          (numericalInclusionPushforward incl commutes d) := by
      rw [hw]
      show grading_of_curve_monomials.gradingOfCurveMonomials (k := ℂ) (X := X.over.left)
          (TopologicalSpace.dim X.over.left) (r : ℤ)
          ((numericalInclusionPushforward incl commutes d).val, (0 : Fin 3 → ℤ)) =
        grading_of_curve_monomials.gradingOfCurveMonomials (k := ℂ) (X := X.over.left)
          (TopologicalSpace.dim X.over.left) 0
          ((numericalInclusionPushforward incl commutes d).val, (0 : Fin 3 → ℤ))
      simp [grading_of_curve_monomials.gradingOfCurveMonomials]
    have hrel := centerTangentDegreeRelation X Z incl commutes r N hN d
    have hZ2 : actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left) d =
        2 * numericalTangentFirstChernDegree (k := ℂ) (X := Z.over.left)
          (TopologicalSpace.dim Z.over.left) d :=
      actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree Z.over
        (TopologicalSpace.dim Z.over.left) d
    have hmain : lat.1.2.2.2 (ex.2.2 d).1 =
        actualNovikovGrading X.over (TopologicalSpace.dim X.over.left)
          (numericalInclusionPushforward incl commutes d) := by
      rw [hf d]
      exact hwt1
    rw [hmain, hsnd d]
    linarith [hrel, hZ2]

end HodgeAtoms
