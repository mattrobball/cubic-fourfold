module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series.api
import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates.api
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.inverse
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.ordinary_cohomology_pullback_of
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.lattice_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_degree_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.descendant_weight_homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_matrix_homogeneous_gen
import HodgeAtoms.Nodes.«def».iritani.graded_basis_component
import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
public noncomputable section

open TauCeti
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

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
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The normalized descendant matrix of the base and of the center branches is homogeneous for the
degrees of the base classes and of the shifted center classes. -/
theorem iritaniActualDescendant_weight
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleX : AmpleRealDivisorClass X.scheme)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (one : Fin N) (hOne : frame.basis one = 1)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    let K := Idx(ιX,ιZ,r)
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let lattice := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let degE : K → ℤ := Sum.elim (fun i => i.1) (fun i => (i.1 : ℤ) + r)
    let wt (w : K → ℤ) (d : DX) (m : K →₀ ℕ) (k z : ℤ) :=
      lattice.1.2.2.2 (d.val, 0) + m.sum (fun i a => (a : ℤ) * (2 - w i)) +
        (if Even r then -2 else -1) * k + 2 * z
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ coords Ψ M, actual coords Ψ M →
    ∀ i j d m k z, coef (M i j) d m k z ≠ 0 → wt deg d m k z = degE j - degE i := by
  intro K DX e p R ux uz coef deg lattice degE wt actual hbasiscoords coords Ψ M hactual
    i j d m k z hcoef
  let IX := Σ d, ιX d
  let IZ := Σ d, ιZ d
  have hdef := iritaniReconstructionInputSeries_def X I r hr codimension g
    ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt coords Ψ M
  change IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt coords Ψ M at hactual
  rw [hdef] at hactual
  obtain ⟨curve, hcurve, hfam, hcmp, hrest⟩ := hactual
  obtain ⟨base, center, hbaseI, hcenterZ, hrest2⟩ := hrest
  obtain ⟨MX, MZ, hMX, hMZ, hnormX, hnormZ, hMmatch⟩ := hrest2
  rw [isDescendantMatrixEvaluation_iff] at hMX

  simp only [isDescendantMatrixEvaluation_iff] at hMZ
  -- the center variety and its inclusion into `X`
  let cn := masterCenterNormalData X I r hr codimension
  let Z := cn.1
  let incl : Z.scheme ⟶ X.scheme := cn.2.1.hom.left ≫ I.subschemeι
  -- instances for the schemes viewed over `Spec (.of ℂ)`
  let : X.scheme.Over (Spec (.of ℂ)) := ⟨X.structureMap⟩
  let : Z.scheme.Over (Spec (.of ℂ)) := ⟨Z.structureMap⟩
  let : IsProper (X.scheme ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper X.structureMap)
  let : IsProper (Z.scheme ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Z.structureMap)
  let : Smooth (X.scheme ↘ Spec (.of ℂ)) := inferInstanceAs (Smooth X.structureMap)
  let : Smooth (Z.scheme ↘ Spec (.of ℂ)) := inferInstanceAs (Smooth Z.structureMap)
  let : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.structureMap :=
    SmoothOfRelativeDimension.of_isIntegral X.structureMap
  let : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.structureMap :=
    SmoothOfRelativeDimension.of_isIntegral Z.structureMap
  let : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.scheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.structureMap)
  let : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left)
      (Z.scheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.structureMap)
  let : IsProper (X.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper X.structureMap)
  let : IsProper (Z.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Z.structureMap)
  let : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.structureMap)
  let : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left)
      (Z.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.structureMap)
  have hincl : IsClosedImmersion incl := by dsimp only [incl, cn, Z]; infer_instance
  have hcommutes : incl ≫ X.structureMap = Z.structureMap := by
    rw [Category.assoc]
    exact Over.w cn.2.1.hom
  -- the lattice grading of a class with zero monomial exponents is twice the tangent degree
  have hlat : ∀ d : DX, lattice.1.2.2.2 (d.val, (0 : Fin 3 → ℤ)) =
      2 * degreeOnNumericalQuotient X.over.hom
        (tangentDeterminant (R := ℂ) (X := X.over.left) (TopologicalSpace.dim X.over.left))
        d.val := by
    intro d
    have h := equivariantCurveLattice_degree_apply X.over I r hr codimension
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
      (TopologicalSpace.dim X.over.left) d.val (0 : Fin 3 → ℤ)
    rw [h]
    simp only [Pi.zero_apply, mul_zero, add_zero]
  have hgradeX : ∀ d : DX,
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
        X.over (TopologicalSpace.dim X.over.left) d =
        2 * degreeOnNumericalQuotient X.over.hom
          (tangentDeterminant (R := ℂ) (X := X.over.left) (TopologicalSpace.dim X.over.left))
          d.val := by
    intro d
    change HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials.gradingOfCurveMonomials
      (k := ℂ) (X := X.over.left) (TopologicalSpace.dim X.over.left) 0 (d.val, 0) = _
    simp [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials.gradingOfCurveMonomials,
      tangentDeterminant]; rfl
  -- the center side
  let Ndet := cn.2.2.2.2.2.2.1
  have hN : Nonempty (Ndet.1.obj ≅ SheafOfModules.dual incl.conormal.obj) :=
    ⟨cn.2.2.2.2.2.2.2.1⟩
  have hgradeZ : ∀ d₀ : effectiveNumericalCurveClasses Z.structureMap,
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
        Z.over (TopologicalSpace.dim Z.over.left) d₀ =
        2 * degreeOnNumericalQuotient Z.over.hom
          (tangentDeterminant (R := ℂ) (X := Z.over.left) (TopologicalSpace.dim Z.over.left))
          d₀.val := by
    intro d₀
    change HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials.gradingOfCurveMonomials
      (k := ℂ) (X := Z.over.left) (TopologicalSpace.dim Z.over.left) 0 (d₀.val, 0) = _
    simp [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials.gradingOfCurveMonomials,
      tangentDeterminant]; rfl
  -- the lattice grading factors through the inclusion of the center
  have happ : ∀ d₀ : effectiveNumericalCurveClasses Z.structureMap,
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
          Z.over (TopologicalSpace.dim Z.over.left) d₀ +
        2 * degreeOnNumericalQuotient Z.over.hom
          ((FiniteLocallyFreeSheaf.determinant Z.over.left r).obj Ndet) d₀.val =
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
          X.over (TopologicalSpace.dim X.over.left)
          (numericalInclusionPushforward incl hcommutes d₀) :=
    fun d₀ => centerTangentDegreeRelation X Z incl hcommutes r Ndet hN d₀
  -- the grading map on the ambient lattice
  let grX : (oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) →+ ℤ :=
    { toFun := fun x => lattice.1.2.2.2 (x, (0 : Fin 3 → ℤ))
      map_zero' := map_zero _
      map_add' := fun a b => by
        show lattice.1.2.2.2 ((a, 0) + (b, 0)) = lattice.1.2.2.2 (a, 0) + lattice.1.2.2.2 (b, 0)
        exact map_add _ _ _ }
  -- the exponent equation, base factor
  have hexpX : ∀ d₀ : DX,
      grX d₀.val + (if Even r then -2 else -1) * (0 : ℤ) =
        2 * numericalTangentFirstChernDegree (k := Complex) (X := X.over.left)
          (TopologicalSpace.dim X.over.left) d₀ := by
    intro d₀
    have h2 := hgradeX d₀
    have h3 : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading X.over (TopologicalSpace.dim X.over.left) d₀ =
        2 * numericalTangentFirstChernDegree (k := Complex) (X := X.over.left)
          (TopologicalSpace.dim X.over.left) d₀ :=
      actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree X.over
        (TopologicalSpace.dim X.over.left) d₀
    show lattice.1.2.2.2 (d₀.val, (0 : Fin 3 → ℤ)) + _ * 0 = _
    rw [mul_zero, add_zero, hlat d₀, ← h2, h3]
  -- the exponent equation, center factor, on the nose for the Fourier exponents
  have hexpZ : ∀ d₀ : effectiveNumericalCurveClasses Z.structureMap,
      grX (numericalInclusionPushforward incl hcommutes d₀).val +
          (if Even r then -2 else -1) *
            (↑(if Even r then 1 else 2 : ℕ) * degreeOnNumericalQuotient Z.over.hom
              ((FiniteLocallyFreeSheaf.determinant Z.over.left r).obj Ndet) d₀.val) =
        2 * numericalTangentFirstChernDegree (k := Complex) (X := Z.over.left)
          (TopologicalSpace.dim Z.over.left) d₀ := by
    intro d₀
    have h1 : grX (numericalInclusionPushforward incl hcommutes d₀).val =
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
          X.over (TopologicalSpace.dim X.over.left)
          (numericalInclusionPushforward incl hcommutes d₀) := by
      show lattice.1.2.2.2 (_, (0 : Fin 3 → ℤ)) = _
      rw [hlat (numericalInclusionPushforward incl hcommutes d₀), hgradeX]
    have h2 : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
          Z.over (TopologicalSpace.dim Z.over.left) d₀ =
        2 * numericalTangentFirstChernDegree (k := Complex) (X := Z.over.left)
          (TopologicalSpace.dim Z.over.left) d₀ :=
      actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree Z.over
        (TopologicalSpace.dim Z.over.left) d₀
    have hstride : (if Even r then (-2 : ℤ) else -1) * (↑(if Even r then 1 else 2 : ℕ) : ℤ) = -2 := by
      by_cases he : Even r <;> simp [he] <;> ring
    have hdu : (if Even r then -2 else -1) *
          (↑(if Even r then 1 else 2 : ℕ) * degreeOnNumericalQuotient Z.over.hom
            ((FiniteLocallyFreeSheaf.determinant Z.over.left r).obj Ndet) d₀.val) =
        -2 * degreeOnNumericalQuotient Z.over.hom
            ((FiniteLocallyFreeSheaf.determinant Z.over.left r).obj Ndet) d₀.val := by
      rw [← mul_assoc, hstride]
    rw [hdu, h1, ← h2]
    have h3 := happ d₀
    linarith [h3]
  -- the slice scalar coefficients are homogeneous, so a nonzero Laurent coefficient
  -- sits at the unique exponent dictated by the index degree
  have hconst : ∀ i : K, ∀ k : ℤ,
      (((coords i).coeff 0).coeff 0).coeff k ≠ 0 →
        deg i + (if Even r then -2 else -1) * k = 2 := by
    intro i k hk
    have hhom := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h bX bZ ux uz N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt hbasiscoords ampleW
    obtain ⟨-, V₀, -, huniq, -, -, -, hsub⟩ := finiteSliceNormalizedSeries_blowup_inverse X I r hr
      codimension g h bX bZ ux uz N frame.basis one frame.degree hOne frame.homogeneous P hP bXt
      hbasiscoords ampleW
    obtain ⟨V, U, hV, hU, hco, -⟩ :=
      (isTranslatedSliceCoordinateFamily_iff _ _ _ _ _ _ _ _ _).mp hfam
    have hVV : V = V₀ := huniq V fun α =>
      ((isAdmissibleCoordinateInverse_iff _ _ _ _).mp hV α).2.2
    subst V
    have hcurve0 : curve 0 = 0 := by
      apply Subtype.ext
      rw [hcurve 0]
      rfl
    let stride : ℕ := if Even r then 1 else 2
    have hco0 : (((coords i).coeff 0).coeff 0).coeff k =
        if (stride : ℤ) ∣ k then (((U i).coeff (curve 0)).coeff 0).coeff (k / stride) else 0 :=
      hco i 0 0 k
    by_contra hne
    by_cases hdvd : (stride : ℤ) ∣ k
    · rw [ite_eq_left hdvd, hcurve0] at hco0
      have hsub0 := hsub (2 - deg i) _ (U i) (by
          intro d n k' hnd
          cases i with
          | inl a => exact hhom.2.1 a d n k' hnd
          | inr a => exact hhom.2.2 a.2.1 ⟨a.1, a.2.2⟩ d n k' hnd)
        (hU i) (curve 0) 0 (k / stride) (by
          intro hc
          apply hne
          have hg : lattice.1.2.2.2 ((0 : DX).val, (0 : Fin 3 → ℤ)) = 0 := by
            have h0 : (0 : DX).val = 0 := map_zero DX.subtype
            rw [hlat 0, h0, map_zero]
            ring
          dsimp only at hc
          rw [Finsupp.sum_zero_index, add_zero, hcurve 0, hg] at hc
          by_cases he : Even r
          · have hs : stride = 1 := ite_eq_left he
            rw [hs, Nat.cast_one] at hc
            rw [ite_eq_left he]
            omega
          · have hs : stride = 2 := ite_eq_right he
            rw [hs, Nat.cast_ofNat] at hc hdvd
            have hkm : (2 : ℤ) * (k / 2) = k := Int.mul_ediv_cancel' hdvd
            rw [ite_eq_right he]
            omega)
      rw [hcurve0] at hsub0
      exact hk (hco0.trans hsub0)
    · rw [ite_eq_right hdvd] at hco0
      exact hk hco0

  let du : ℤ := if Even r then -2 else -1
  have bulk (a : K) (v : LaurentSeries ℂ)
      (hv : ∀ t, v.coeff t ≠ 0 → deg a + du * t = 2)
      (d : DX) (m : K →₀ ℕ) (k : ℤ)
      (hn : (((NovikovSeries.single (0 : DX)
          (SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a) +
          NovikovSeries.single 0
          (SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) v) :
          𝒮(p,e,LaurentSeries ℂ)).coeff d).coeff m).coeff k ≠ 0) :
      d = 0 ∧ m.sum (fun i n => (n : ℤ) * (2 - deg i)) + du * k = 2 - deg a := by
    rw [NovikovSeries.coeff_add] at hn
    by_cases hd : d = 0
    · subst d
      refine ⟨rfl, ?_⟩
      rw [NovikovSeries.coeff_single_same, NovikovSeries.coeff_single_same,
        SuperMvPowerSeries.coeff_add] at hn
      by_cases hm : m = 0
      · subst m
        rw [SuperMvPowerSeries.coeff_X_ne (by intro hh; simpa using congrArg (fun m : K →₀ ℕ => m a) hh), SuperMvPowerSeries.coeff_zero_C,
          zero_add] at hn
        rw [Finsupp.sum_zero_index]
        linarith [hv k hn]
      rw [SuperMvPowerSeries.coeff_C_of_ne_zero hm, add_zero] at hn
      by_cases he : m = Finsupp.single a 1
      · subst m
        rw [SuperMvPowerSeries.coeff_X_same, HahnSeries.coeff_one] at hn
        split at hn
        · subst k
          simp [Finsupp.sum_single_index]
        · exact (hn rfl).elim
      rw [SuperMvPowerSeries.coeff_X_ne he, HahnSeries.coeff_zero] at hn
      exact (hn rfl).elim
    rw [NovikovSeries.coeff_single_of_ne hd, NovikovSeries.coeff_single_of_ne hd, zero_add,
      SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero] at hn
    exact (hn rfl).elim
  let origin := fun a : R => (NovikovSeries.single (0 : DX)
    (SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
      (LaurentSeries (LaurentPolynomial ℂ))) ((a.coeff 0).coeff 0)) : R)
  have norm (J : Type) [Fintype J] [dec : DecidableEq J] (δ : J → ℤ) (A : Matrix J J R)
      (hu : letI : DecidableEq J := Classical.typeDecidableEq J; IsUnit (A.map origin))
      (hw : ∀ i j d m k z, coef (A i j) d m k z ≠ 0 →
        wt deg d m k z = δ j - δ i) :
      ∀ i j d m k z, coef ((Ring.inverse (A.map origin) * A) i j) d m k z ≠ 0 →
        wt deg d m k z = δ j - δ i := by
    have he : dec = Classical.typeDecidableEq J := Subsingleton.elim _ _
    subst dec
    let gr := grX.comp DX.subtype
    let w := fun a => 2 - deg a
    have hA : ∀ i j d m k z, coef (A i j) d m k z ≠ 0 →
        gr d + du * k + m.sum (fun a b => (b : ℤ) * w a) + 2 * z = δ j - δ i := by
      intro i j d m k z hn
      rw [add_right_comm (gr d)]
      exact hw i j d m k z hn
    have hO : ∀ i j d m k z, coef (A.map origin i j) d m k z ≠ 0 →
        gr d + du * k + m.sum (fun a b => (b : ℤ) * w a) + 2 * z = δ j - δ i := by
      intro i j d m k z hn
      dsimp only [coef, Matrix.map_apply, origin] at hn
      by_cases hd : d = 0
      · subst d
        rw [NovikovSeries.coeff_single_same] at hn
        by_cases hm : m = 0
        · subst m
          rw [SuperMvPowerSeries.coeff_zero_C] at hn
          exact hA i j 0 0 k z hn
        rw [SuperMvPowerSeries.coeff_C_of_ne_zero hm, HahnSeries.coeff_zero] at hn
        exact (hn rfl).elim
      rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero,
        HahnSeries.coeff_zero] at hn
      exact (hn rfl).elim
    have hi := loopSeries_homogeneous_matrix_inverse_gen p e gr du 2 w
      (s := δ) (t := δ) _ hu hO
    intro i j d m k z hn
    have hm := loopSeries_homogeneous_matrix_mul_gen p e gr du 2 w
      (sX := δ) (tX := δ) (sY := δ) (tY := δ) rfl _ A hi hA i j d m k z hn
    rw [add_right_comm (gr d)] at hm
    exact hm
  dsimp only at hMmatch
  rw [hMmatch] at hcoef
  rcases i with a | ⟨da,l,a⟩ <;> rcases j with b | ⟨db,l',b⟩
  · refine @norm IX _ (inferInstance : DecidableEq IX) (fun a => a.1) MX hnormX.1 ?_ a b d m k z hcoef
    refine isDescendantCoefficientFamily_weight X base (fun a => a.1)
      (fun a => ⟨_, hbaseI a⟩) deg p DX e _ _ _ _ grX du hMX ?_ (fun d => (hexpX d).symm)
    intro a
    exact bulk (Sum.inl a) _ (hconst _)
  · exact (hcoef (by simp [coef])).elim
  · exact (hcoef (by simp [coef])).elim
  · by_cases he : l = l'
    · subst l'
      simp only [ite_true] at hcoef
      have hc : ∀ a : IZ, ∃ x, center a = DirectSum.of _ a.1 x := by
        intro a
        rw [hcenterZ a]
        dsimp only
        rw [masterBorelSupportGysin_ordinaryCohomologyPullback_of]
        exact ⟨_, rfl⟩
      have hh : ∀ i j d m k z, coef (MZ l i j) d m k z ≠ 0 →
          wt deg d m k z = (j.1 : ℤ) - i.1 := by
        refine isDescendantCoefficientFamily_weight Z center (fun a => a.1) hc deg p DX e
          _ _ _ _ grX du (hMZ l) ?_ (by
            intro d
            dsimp only
            rw [masterFourierNovikovExponents_center_fst_apply, masterFourierNovikovExponents_center_snd]
            exact (hexpZ d).symm)
        intro a
        refine bulk (Sum.inr ⟨a.1,l,a.2⟩) _ ?_
        intro t ht
        by_contra hbad
        apply ht
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_single,
          HahnSeries.coeff_single]
        have hq := not_ne_iff.mp (mt (hconst (Sum.inr ⟨a.1,l,a.2⟩) t) hbad)
        rw [hq]
        change (a.1 : ℤ) + du * t ≠ 2 at hbad
        have h1 : t = -↑(if Even r then 1 else 2 : ℕ) → center.repr 1 a = 0 := by
          intro ht'
          rw [DirectSum.one_def]
          apply gradedBasis_repr_of_ne center _ hc
          intro ha
          apply hbad
          by_cases hr' : Even r <;> simp [ha, du, ht', hr']
        have h2 : t = 0 → center.repr (ordinaryCohomologyPullback ℂ
            (Point.continuousMap cn.2.1.hom) (masterCenterBranchShift X I r hr codimension l)) a = 0 := by
          intro ht'
          rw [masterCenterBranchShift_def]
          dsimp only
          rw [masterBorelSupportGysin_ordinaryCohomologyPullback_of]
          apply gradedBasis_repr_of_ne center _ hc
          intro ha
          apply hbad
          simp [ha, ht']
        apply sub_eq_zero.mpr
        refine Eq.trans (b := (0 : ℂ)) ?_ ?_
        case refine_2 =>
          split
          · exact (h2 (by assumption)).symm
          · rfl
        rw [zero_add]
        by_cases hrp : Even r
        · simp only [hrp, ↓reduceIte] at h1 ⊢
          split
          · rw [h1 (by assumption), mul_zero]
          · rfl
        · simp only [hrp, ↓reduceIte] at h1 ⊢
          split
          · rw [h1 (by assumption), mul_zero]
          · rfl
      have hw := @norm IZ _ (inferInstance : DecidableEq IZ) (fun a => a.1) (MZ l) (hnormZ l).1 hh ⟨da,a⟩ ⟨db,b⟩ d m k z hcoef
      change wt deg d m k z = (db : ℤ) + r - (da + (r : ℤ))
      rw [add_sub_add_right_eq_sub]
      exact hw
    simp [he, coef] at hcoef

end HodgeAtoms
