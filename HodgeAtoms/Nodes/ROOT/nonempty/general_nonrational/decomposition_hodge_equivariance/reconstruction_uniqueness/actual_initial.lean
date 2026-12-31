module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.signed_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_origin
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.actual_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.center_dimensions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.regular_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.quotient_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.psi_is_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_columns_of_comparison
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series.api
public noncomputable section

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

/-- The initial comparison has a regular inverse via polynomial truncation. -/
theorem iritaniActualInitialUnit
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
    let origin (a : R) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ coords Ψ M, actual coords Ψ M →
    IsUnit (Ψ.map origin) ∧ ∀ i j d m k (z : ℤ), z < 0 →
      ((((Ring.inverse (Ψ.map origin) i j).coeff d).coeff m).coeff k).coeff z = 0 := by
  intro K DX e p R origin ux uz actual hbasis coords Ψ M hactual
  have hpos := iritaniActualComparison_nonneg X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hactual
  obtain ⟨curve, hcurve, -, ⟨A, B, C, Aθ, Φθ, ΨW, Tθ, Vθ, hc, -, hV, ha, hx, hz, hu, hsub, hproj⟩, -⟩ :=
    (iritaniReconstructionInputSeries_def X I r hr codimension g
      ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt coords Ψ M).mp hactual
  let eW := masterEffectiveEnergy X.over I r hr codimension g
    (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
  have hen := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW
  have ha0 := IritaniFiniteSliceComparisonColumns.blowupOrigin X I r hr codimension g ampleW h
    bX bZ hUnitX hUnitZ frame one hOne P A B C hc
  have hinit := signedBlowup_isUnit (inst := inferInstanceAs (DecidableEq (Idx(ιX,ιZ,r))))
    p eW hen.1 hen.2 bXt (Sum.elim (fun i => i.1) (fun i => i.1))
    (fun j k => A j 0 0 k) (fun j k => by rw [hbasis]; exact ha0 j k)
    Aθ (fun i j k z => ha i j 0 0 k z)
  have hdec : (fun a b : K => LinearOrder.toDecidableEq a b) =
      (inferInstanceAs (DecidableEq (Idx(ιX,ιZ,r)))) := Subsingleton.elim _ _
  have hzero0 := loopComparison_origin p eW hen.1 Vθ
    (fun i => ((isAdmissibleCoordinateInverse_iff p eW Tθ Vθ).mp hV i).1) Aθ Φθ ΨW
  rw [hdec] at hzero0
  have hzero := hzero0 hu hinit.2 hsub
  have hc0 : curve 0 = 0 := Subtype.ext (hcurve 0)
  let Q : Matrix K K (LaurentSeries (Polynomial ℂ)) := Matrix.of fun i j =>
    (((Ψ i j).coeff 0).coeff 0).map LaurentPolynomial.trunc
  have hcoef (i j : K) (k : ℤ) (m : ℕ) : ((Q i j).coeff k).coeff m =
      ((((Φθ i j).coeff 0).coeff 0).coeff k).coeff (m : ℤ) := by
    change (LaurentPolynomial.trunc ((((Ψ i j).coeff 0).coeff 0).coeff k)).coeff m = _
    rw [LaurentPolynomial.coeff_trunc]
    refine (hproj i j 0 0 k m).trans ?_
    show ((((ΨW i j).coeff (curve 0)).coeff 0).coeff k).coeff (m : ℤ) = _
    rw [hc0, hzero]
  obtain ⟨n, hrn, hn, hd⟩ := relativeDimensions_of_center_coheight X I r codimension
  have hcols := IritaniFiniteSliceComparisonColumns.initialColumns X I r hr codimension g
    ampleW h bX bZ hUnitX hUnitZ frame P A B C hc
  have key := loopOrigin_of_polynomial_unit p e Ψ
  rw [hdec] at key
  refine key hpos ?_
  refine initialPsiIsUnit X I n r hr hrn codimension g h ampleW bX bZ ux uz frame
    one hOne P hP (fun i => B i 0 0) (fun j i => C j i 0 0) hcols Q ?_ ?_
  · intro i j k m
    rw [hcoef]
    refine (hx i j 0 0 k m).trans ?_
    rw [ite_eq_left (Int.natCast_nonneg _)]
    beta_reduce
    rw [TauCeti.oddDegree_apply,
      Finsupp.sum_zero_index, zero_mul, pow_zero, one_mul, Int.toNat_natCast]
  · intro i l j k m
    rw [hcoef]
    refine (hz l i j 0 0 k m).trans ?_
    rw [ite_eq_left (Int.natCast_nonneg _)]
    beta_reduce
    rw [TauCeti.oddDegree_apply,
      Finsupp.sum_zero_index, zero_mul, pow_zero, one_mul, Int.toNat_natCast]

end HodgeAtoms
