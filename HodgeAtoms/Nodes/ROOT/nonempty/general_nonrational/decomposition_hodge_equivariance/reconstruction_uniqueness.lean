module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.unique_normalized_factorization.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.support_uniqueness.loop_support_matrix_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.descendant_ratio_unit_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.ordered_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.constant_vector
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.ps_loop_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.ps_origin_ratio
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.ps_origin_ratio_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.connection_recurrence
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.energy_apply.api
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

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

/-- The shifted geometric descendants and the exact Fourier origin recover the inverse coordinate by the unit residue and the full descended comparison by inverse substitution. For any competing regular decomposition with those origins it suffices to test connection compatibility in the sum of the bulk Euler direction and each ample logarithmic Novikov direction: the transition between its two geometric fundamental frames is horizontal for the reference connection. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness"]
theorem iritaniReconstructionUniqueness
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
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
    let IX := Σ d, ιX d
    let IZ := Σ d, ιZ d
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let S₀ := 𝒮(p,e,LaurentSeries ℂ)
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let origin (a : R) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let scalar (a : LaurentSeries ℂ) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ a)
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let neg (A : Matrix K K R) := ∀ i j d m k (z : ℤ), 0 < z → coef (A i j) d m k z = 0
    let pos (A : Matrix K K R) := ∀ i j d m k (z : ℤ), z < 0 → coef (A i j) d m k z = 0
    let norm (A : Matrix K K R) := ∀ i j d m k, coef (A i j) d m k 0 =
      coef ((1 : Matrix K K R) i j) d m k 0
    let unit (i : K) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (bXt.repr 1 i))))
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let stride : ℤ := if Even r then 1 else 2
    let s := stride * ((r : ℤ) - 1)
    let ex := masterFourierNovikovExponents X I r hr codimension g
    -- `z⁻¹` is the variable of the power series: the solution of the blowup has for each power
    -- of `z` a bounded below Laurent support, but no bound uniform in the power.
    let Rpow := 𝒮(p,e,PowerSeries (LaurentSeries ℂ))
    let originPow (a : Rpow) : Rpow := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let coefPow (a : Rpow) d m k (n : ℕ) := (PowerSeries.coeff n ((a.coeff d).coeff m)).coeff k
    let expansion (A : Matrix K K R) (Q : Matrix K K Rpow) := ∀ i j d m k (z : ℤ),
      coef (A i j) d m k z = if z ≤ 0 then coefPow (Q i j) d m k (-z).toNat else 0
    -- sign between the variables on the right (matrix entries) and on the left (coordinates)
    let sgn (m : K →₀ ℕ) (i : K) : ℂ := (-1) ^ (TauCeti.oddDegree p m * (p i).val)
    let blowSol := IsDescendantPowerSeriesEvaluation Xt bXt deg p DX e
      (fun d => ((ex.2.1 d).1, s * (ex.2.1 d).2 2)) (fun _ => 1)
    let lattice := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let degV : K → ℤ := Sum.elim (fun i => i.1)
      (fun i => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
    let degE : K → ℤ := Sum.elim (fun i => i.1) (fun i => (i.1 : ℤ) + r)
    let wt (d : DX) (m : K →₀ ℕ) (k z : ℤ) :=
      lattice.1.2.2.2 (d.val, 0) + m.sum (fun i a => (a : ℤ) * (2 - deg i)) +
        (if Even r then -2 else -1) * k + 2 * z
    let homogeneous (src tgt : K → ℤ) (A : Matrix K K R) :=
      ∀ i j d m k z, coef (A i j) d m k z ≠ 0 → wt d m k z = src j - tgt i
    let φ : Xt.over ⟶ X.over := Over.homMk I.blowUpπ rfl
    let baseDim := TopologicalSpace.dim X.over.left
    letI : SmoothOfRelativeDimension baseDim X.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom)
    letI : IsProjective X.over.hom := X.projective
    letI : T2Space (ComplexPoint X.over) := IsProjective.complexPoint_t2Space
    letI : SecondCountableTopology (ComplexPoint X.over) :=
      AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := X.over)
    -- `A` solves the pulled-back connection of the solution `S'`: for every ample `L`, with the
    -- derivation of weight `L · d + |m|`, `z ∂A + cup A = A (cup + ∂ potential)`, where the
    -- potential is the `z⁻¹` coefficient of `S'`.
    let solvesConnectionOf (S' : Matrix K K Rpow) (A : Matrix K K R) : Prop :=
      ∀ L : InvertibleSheaf X.scheme, IsAmple X.scheme L →
        let ξ := complexIntegralClass (TopCat.of (ComplexPoint X.over)) 2
          (algebraicLineBundleFirstChernClass X.over baseDim L)
        let pulled := ordinaryCohomologyPullback ℂ (Point.continuousMap φ) (DirectSum.of _ 2 ξ)
        let cup : Matrix K K R := Matrix.of fun i j => TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C
            (LaurentPolynomial.C (bXt.repr (pulled * bXt j) i))))
        let weight (d : DX) (m : K →₀ ℕ) : ℂ :=
          ((degreeOnNumericalQuotient X.structureMap L d.val : ℤ) : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)
        ∃ derivative : Matrix K K R,
          (∀ i j d m k z, coef (derivative i j) d m k z =
            if z = 0 then weight d m * coefPow (S' i j) d m k 1 else 0) ∧
          ∀ i j d m k z, weight d m * coef (A i j) d m k z =
            coef ((A * (cup + derivative) - cup * A) i j) d m k (z + 1)
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    (∃ coords Ψ M, actual coords Ψ M) ∧
    ∀ coords Ψ M, actual coords Ψ M →
    let f (i : K) := coords i - scalar (((coords i).coeff 0).coeff 0)
    let init := Ψ.map origin
    let G := Ring.inverse init * M
    IsUnit (Matrix.of fun i j : K => ((f i).coeff 0).coeff (Finsupp.single j 1)) ∧
    ∃ hInv : ∃! F, IsAdmissibleCoordinateInverse p e f F,
    let F := iritaniCoordinateInverse p e f hInv
    ∃ ΨF : Matrix K K R,
    (∀ i j, IsLoopBulkSubstitution p e F (Ψ i j) (ΨF i j)) ∧
    let N := G * ΨF
    let Ppos := Ring.inverse ΨF
    homogeneous degE degE M ∧ homogeneous degV degV N ∧
    homogeneous degV degV (Ring.inverse N) ∧ homogeneous degE degV Ppos ∧
    homogeneous degV degE ΨF ∧
    (∀ i d m k, (((F i).coeff d).coeff m).coeff k ≠ 0 → wt d m k 0 = 2 - degV i) ∧
    IsUnit init ∧ IsUnit M ∧ neg M ∧ M.map origin = 1 ∧
    IsUnit ΨF ∧ pos ΨF ∧ pos Ppos ∧ ΨF.map origin = init ∧ Ppos.map origin = Ring.inverse init ∧
    IsUnit N ∧ neg N ∧ neg (Ring.inverse N) ∧ norm N ∧ N.map origin = 1 ∧ G = N * Ppos ∧
    (∀ (A B : Matrix K K R), IsUnit A → IsUnit B → neg A → neg (Ring.inverse A) →
      norm A → A.map origin = 1 → pos B → pos (Ring.inverse B) →
      B.map origin = Ring.inverse init → G = A * B → A = N ∧ B = Ppos) ∧
    ∃ desc : Matrix K K Rpow, blowSol F desc ∧
    let B := desc.map originPow
    IsUnit B ∧ expansion N (Ring.inverse B * desc) ∧
    (∀ i d m k (z : ℤ), -1 ≤ z → coef (N.mulVec unit i) d m k z =
      if z = -1 then sgn m i * (((F i).coeff d).coeff m).coeff k else coef (unit i) d m k z) ∧
    (∀ i, coords i = scalar (((coords i).coeff 0).coeff 0) + f i) ∧
    (∀ i j, IsLoopBulkSubstitution p e f (ΨF i j) (Ψ i j)) ∧
    ∀ (coords' : K → S₀) (Ψ' : Matrix K K R),
      (∀ i, ((coords' i).coeff 0).coeff 0 = ((coords i).coeff 0).coeff 0) →
      Ψ'.map origin = init → IsUnit Ψ' → pos Ψ' → pos (Ring.inverse Ψ') →
      let f' (i : K) := coords' i - scalar (((coords' i).coeff 0).coeff 0)
      ∀ (F' : K → S₀), IsAdmissibleCoordinateInverse p e f' F' →
      ∀ (ΨF' : Matrix K K R), (∀ i j, IsLoopBulkSubstitution p e F' (Ψ' i j) (ΨF' i j)) →
      ∀ (S' : Matrix K K Rpow), blowSol F' S' → solvesConnectionOf S' (G * ΨF') →
      F' = F ∧ f' = f ∧ coords' = coords ∧ Ψ' = Ψ := by
  refine fun hbasis => ?_
  let K := Idx(ιX,ιZ,r)
  let IX := Σ d, ιX d
  let IZ := Σ d, ιZ d
  let DX := effectiveNumericalCurveClasses X.structureMap
  let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
  let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
  let S₀ := 𝒮(p,e,LaurentSeries ℂ)
  let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
  let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
  let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
  let origin (a : R) : R := TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
  let scalar (a : LaurentSeries ℂ) : S₀ := TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.C p _ a)
  let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
  let neg (A : Matrix K K R) := ∀ i j d m k (z : ℤ), 0 < z → coef (A i j) d m k z = 0
  let pos (A : Matrix K K R) := ∀ i j d m k (z : ℤ), z < 0 → coef (A i j) d m k z = 0
  let norm (A : Matrix K K R) := ∀ i j d m k, coef (A i j) d m k 0 =
    coef ((1 : Matrix K K R) i j) d m k 0
  let unit (i : K) : R := TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (bXt.repr 1 i))))
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
  let stride : ℤ := if Even r then 1 else 2
  let s := stride * ((r : ℤ) - 1)
  let ex := masterFourierNovikovExponents X I r hr codimension g
  let Rpow := 𝒮(p,e,PowerSeries (LaurentSeries ℂ))
  let originPow (a : Rpow) : Rpow := TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
  let coefPow (a : Rpow) d m k (n : ℕ) := (PowerSeries.coeff n ((a.coeff d).coeff m)).coeff k
  let expansion (A : Matrix K K R) (Q : Matrix K K Rpow) := ∀ i j d m k (z : ℤ),
    coef (A i j) d m k z = if z ≤ 0 then coefPow (Q i j) d m k (-z).toNat else 0
  let sgn (m : K →₀ ℕ) (i : K) : ℂ := (-1) ^ (TauCeti.oddDegree p m * (p i).val)
  let blowSol := IsDescendantPowerSeriesEvaluation Xt bXt deg p DX e
    (fun d => ((ex.2.1 d).1, s * (ex.2.1 d).2 2)) (fun _ => 1)
  let lattice := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let degV : K → ℤ := Sum.elim (fun i => i.1)
    (fun i => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
  let degE : K → ℤ := Sum.elim (fun i => i.1) (fun i => (i.1 : ℤ) + r)
  let wt (d : DX) (m : K →₀ ℕ) (k z : ℤ) :=
    lattice.1.2.2.2 (d.val, 0) + m.sum (fun i a => (a : ℤ) * (2 - deg i)) +
      (if Even r then -2 else -1) * k + 2 * z
  let homogeneous (src tgt : K → ℤ) (A : Matrix K K R) :=
    ∀ i j d m k z, coef (A i j) d m k z ≠ 0 → wt d m k z = src j - tgt i
  let φ : Xt.over ⟶ X.over := Over.homMk I.blowUpπ rfl
  let baseDim := TopologicalSpace.dim X.over.left
  letI : SmoothOfRelativeDimension baseDim X.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom)
  letI : IsProjective X.over.hom := X.projective
  letI : T2Space (ComplexPoint X.over) := IsProjective.complexPoint_t2Space
  letI : SecondCountableTopology (ComplexPoint X.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := X.over)
  let solvesConnectionOf (S' : Matrix K K Rpow) (A : Matrix K K R) : Prop :=
      ∀ L : InvertibleSheaf X.scheme, IsAmple X.scheme L →
        let ξ := complexIntegralClass (TopCat.of (ComplexPoint X.over)) 2
          (algebraicLineBundleFirstChernClass X.over baseDim L)
        let pulled := ordinaryCohomologyPullback ℂ (Point.continuousMap φ) (DirectSum.of _ 2 ξ)
        let cup : Matrix K K R := Matrix.of fun i j => TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C
            (LaurentPolynomial.C (bXt.repr (pulled * bXt j) i))))
        let weight (d : DX) (m : K →₀ ℕ) : ℂ :=
          ((degreeOnNumericalQuotient X.structureMap L d.val : ℤ) : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)
        ∃ derivative : Matrix K K R,
          (∀ i j d m k z, coef (derivative i j) d m k z =
            if z = 0 then weight d m * coefPow (S' i j) d m k 1 else 0) ∧
          ∀ i j d m k z, weight d m * coef (A i j) d m k z =
            coef ((A * (cup + derivative) - cup * A) i j) d m k (z + 1)
  have hNorm := iritaniNormalizedFactorization X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis
  have hRes := inverseCoordinateFromResidue X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis
  refine ⟨hNorm.1, ?_⟩
  intro coords Ψ M hactual
  let f (i : K) := coords i - scalar (((coords i).coeff 0).coeff 0)
  let init := Ψ.map origin
  let G := Ring.inverse init * M
  obtain ⟨hJac, hInvN, hRestN⟩ := hNorm.2 coords Ψ M hactual
  obtain ⟨ΨFN, hSubstN, hRestN⟩ := hRestN
  obtain ⟨hHomM, hHomN, hHomNinv, hHomPpos, hHomΨF, hHomF, hUnitInit, hUnitM, hNegM,
    hMorigin, hUnitΨF, hPosΨF, hPosPpos, hΨForigin, hPposOrigin, hUnitN, hNegN, hNegNinv,
    hNormN, hNorigin, hFactor, hUniqueAB⟩ := hRestN
  obtain ⟨hInvR, ΨFR, hSubstR, rUnitInit, rUnitM, rNegM, rMorigin, rUnitΨF, rPosΨF,
    rPosPpos, rΨForigin, rPposOrigin, rUnitN, rNegN, rNegNinv, rNormN, rNorigin,
    rFactor, hDescEx⟩ := hRes.2 coords Ψ M hactual
  obtain ⟨desc, hdescR, hRestDesc⟩ := hDescEx
  dsimp only at hRestDesc
  obtain ⟨hBUnit, hExpansionR, hResidueR, hResidueMinusR⟩ := hRestDesc
  let F : K → S₀ := iritaniCoordinateInverse p e f hInvN
  have hInvEq : hInvR = hInvN := Subsingleton.elim _ _
  have hF_spec : IsAdmissibleCoordinateInverse p e f F :=
    iritaniCoordinateInverse_spec p e f hInvN
  have hF0 : ∀ i, ((F i).coeff 0).coeff 0 = 0 := fun i =>
    ((isAdmissibleCoordinateInverse_iff p e f F).mp hF_spec i).1
  have hPposRinv : pos (Ring.inverse (Ring.inverse ΨFR)) := by
    rw [Ring.inverse_inverse rUnitΨF]
    exact rPosΨF
  have hUnique := hUniqueAB (G * ΨFR) (Ring.inverse ΨFR) rUnitN (rUnitΨF.ringInverse)
    rNegN rNegNinv rNormN rNorigin rPosPpos hPposRinv rPposOrigin rFactor
  have hNN : G * ΨFR = G * ΨFN := hUnique.1
  have hPP : Ring.inverse ΨFR = Ring.inverse ΨFN := hUnique.2
  have hdescN : blowSol F desc := by
    have hdesc' : blowSol (iritaniCoordinateInverse p e f hInvR) desc := hdescR
    simpa [F, hInvEq] using hdesc'
  have hExpansionN : expansion (G * ΨFN) (Ring.inverse (desc.map originPow) * desc) := by
    have h := hExpansionR
    rwa [show G * ΨFR = G * ΨFN from hNN] at h
  have hResidueN : ∀ i d m k (z : ℤ), -1 ≤ z →
      coef (((G * ΨFN).mulVec unit i)) d m k z =
        if z = -1 then sgn m i * (((F i).coeff d).coeff m).coeff k else coef (unit i) d m k z := by
    intro i d m k z hz
    have h := hResidueR i d m k z hz
    rwa [show G * ΨFR = G * ΨFN from hNN] at h
  have hResidueMinusN : ∀ i d m k,
      coef (((G * ΨFN).mulVec unit i)) d m k (-1) =
        sgn m i * (((F i).coeff d).coeff m).coeff k := by
    intro i d m k
    have h := hResidueMinusR i d m k
    rwa [show G * ΨFR = G * ΨFN from hNN] at h
  have hCoordSplit : ∀ i, coords i = scalar (((coords i).coeff 0).coeff 0) + f i := by
    intro i
    show coords i = scalar (((coords i).coeff 0).coeff 0) +
      (coords i - scalar (((coords i).coeff 0).coeff 0))
    rw [add_sub_cancel]
  have hPosFin := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX
  have hp : ∀ d : DX, d ≠ 0 → 0 < e d := hPosFin.1
  have hfin : ∀ c : ℝ, {d : DX | e d < c}.Finite := hPosFin.2
  have hf0f : ∀ i, ((f i).coeff 0).coeff 0 = 0 := by
    intro i
    change (((coords i - scalar (((coords i).coeff 0).coeff 0)).coeff 0).coeff 0) = 0
    rw [TauCeti.NovikovSeries.coeff_sub, TauCeti.SuperMvPowerSeries.coeff_sub,
      TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_zero_C,
      sub_self]
  have hpar : ∀ i d m, (((F i).coeff d).coeff m) ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = p i :=
    fun i d m => inverseCoordinate_parity X I r hr codimension g ampleX ampleW h bX bZ
      hUnitX hUnitZ frame P one hOne hP bXt coords Ψ M hactual hInvN hHomF i d m
  have hOrd := orderedInverse p e hp hfin f F hf0f hF_spec hpar
  have hLoopOrd := loopBulkSubstitution_orderedInverse p e hp hfin f F hf0f hF_spec hpar
  have hReverse : ∀ i j, IsLoopBulkSubstitution p e f (ΨFN i j) (Ψ i j) :=
    fun i j => hLoopOrd.1 (Ψ i j) (ΨFN i j) (hSubstN i j)
  have hOne' : (1 : Matrix K K R).map origin = 1 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      show TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (((1 : R).coeff 0).coeff 0)) = 1
      refine TauCeti.NovikovSeries.ext fun d =>
        TauCeti.SuperMvPowerSeries.ext (funext fun m => ?_)
      show ((TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.C p _
        (((1 : R).coeff 0).coeff 0))).coeff d).coeff m = ((1 : R).coeff d).coeff m
      rw [TauCeti.NovikovSeries.coeff_one, ite_eq_left rfl,
        TauCeti.SuperMvPowerSeries.coeff_one, ite_eq_left rfl]
      by_cases hd : d = 0
      · subst hd
        rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.NovikovSeries.coeff_one,
          ite_eq_left rfl, TauCeti.SuperMvPowerSeries.coeff_C,
          TauCeti.SuperMvPowerSeries.coeff_one]
      · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd, TauCeti.NovikovSeries.coeff_one,
          ite_eq_right hd]
    · rw [if_neg hij]
      show TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (((0 : R).coeff 0).coeff 0)) = 0
      refine TauCeti.NovikovSeries.ext fun d =>
        TauCeti.SuperMvPowerSeries.ext (funext fun m => ?_)
      show ((TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.C p _
        (((0 : R).coeff 0).coeff 0))).coeff d).coeff m = ((0 : R).coeff d).coeff m
      rw [TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero,
        map_zero, TauCeti.NovikovSeries.single_zero]
  obtain ⟨hIdem, hMul, -, -⟩ :=
    origin_ringHom_matrix (A := LaurentSeries (LaurentPolynomial ℂ)) p e hp
  have hMul' : ∀ M₁ M₂ : Matrix K K R,
      (M₁ * M₂).map origin = M₁.map origin * M₂.map origin := fun M₁ M₂ => hMul M₁ M₂
  have hIdem' : ∀ a : R, origin (origin a) = origin a := fun a => hIdem a
  have hMapUnit : ∀ (M : Matrix K K R), IsUnit M →
      IsUnit (M.map origin) ∧
        (Ring.inverse M).map origin = Ring.inverse (M.map origin) := by
    intro M hM
    have h1 := Ring.inverse_mul_cancel M hM
    have h2 := Ring.mul_inverse_cancel M hM
    have h3 : (Ring.inverse M).map origin * M.map origin = 1 ∧
        M.map origin * (Ring.inverse M).map origin = 1 := by
      constructor
      · rw [← hMul', h1]; exact hOne'
      · rw [← hMul', h2]; exact hOne'
    have hBun : IsUnit (M.map origin) :=
      ⟨⟨M.map origin, (Ring.inverse M).map origin, h3.2, h3.1⟩, rfl⟩
    have hReq : (Ring.inverse M).map origin = Ring.inverse (M.map origin) := by
      calc (Ring.inverse M).map origin
          = Ring.inverse (M.map origin) * M.map origin * (Ring.inverse M).map origin := by
            rw [Ring.inverse_mul_cancel (M.map origin) hBun, one_mul]
        _ = Ring.inverse (M.map origin) := by
            rw [mul_assoc, h3.2, mul_one]
    exact ⟨hBun, hReq⟩
  have hFinal : ∀ (coords' : K → S₀) (Ψ' : Matrix K K R),
      (∀ i, ((coords' i).coeff 0).coeff 0 = ((coords i).coeff 0).coeff 0) →
      Ψ'.map origin = init → IsUnit Ψ' → pos Ψ' → pos (Ring.inverse Ψ') →
      let f' (i : K) := coords' i - scalar (((coords' i).coeff 0).coeff 0)
      ∀ (F' : K → S₀), IsAdmissibleCoordinateInverse p e f' F' →
      ∀ (ΨF' : Matrix K K R), (∀ i j, IsLoopBulkSubstitution p e F' (Ψ' i j) (ΨF' i j)) →
      ∀ (S' : Matrix K K Rpow), blowSol F' S' → solvesConnectionOf S' (G * ΨF') →
      F' = F ∧ f' = f ∧ coords' = coords ∧ Ψ' = Ψ := by
    intro coords' Ψ' hcoord0 hPsiOrig hUnitPsip hPosPsip hPosPsinv f' F' hF' ΨF' hSubF'
      S' hBlow hConn
    have hF'0 : ∀ i, ((F' i).coeff 0).coeff 0 = 0 := fun i =>
      ((isAdmissibleCoordinateInverse_iff (L := LaurentSeries ℂ) p e f' F').mp hF' i).1
    have hInitOrig : init.map origin = init := Matrix.ext fun i j => hIdem' (Ψ i j)
    have hGOrig : G.map origin = Ring.inverse init := by
      have h1 := hMul' (Ring.inverse init) M
      have h2 := (hMapUnit init hUnitInit).2
      rw [show G = Ring.inverse init * M from rfl, h1, h2, hInitOrig,
        show M.map origin = 1 from hMorigin, mul_one]
    have hHOrig : ΨF'.map origin = init := by
      refine Matrix.ext fun i j => ?_
      have h0 := loopBulkSubstitution_origin p e hp F' hF'0 (Ψ' i j) (ΨF' i j) (hSubF' i j)
      have hE : origin (ΨF' i j) = origin (Ψ' i j) :=
        congrArg (fun c => TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
            (LaurentSeries (LaurentPolynomial ℂ))) c)) h0
      calc (ΨF'.map origin) i j = origin (ΨF' i j) := rfl
        _ = origin (Ψ' i j) := hE
        _ = (Ψ.map origin) i j := congrFun (congrFun hPsiOrig i) j
        _ = init i j := rfl
    have hA'orig : (G * ΨF').map origin = 1 := by
      rw [hMul' G ΨF', hGOrig, hHOrig]
      exact Ring.inverse_mul_cancel init hUnitInit
    -- choose an ample class and read the connection recurrence of the competitor
    have hGrothendieck := smoothProjectiveComplexVariety_isGrothendieckProjective X
    letI : X.scheme.Over (Spec (.of ℂ)) := ⟨X.structureMap⟩
    letI : IsGrothendieckProjective (X.scheme ↘ Spec (.of ℂ)) := hGrothendieck
    obtain ⟨L0, hL0⟩ := projectiveHasAmpleInvertibleSheaf ℂ X.scheme
    let ξ0 := complexIntegralClass (TopCat.of (ComplexPoint X.over)) 2
      (algebraicLineBundleFirstChernClass X.over baseDim L0)
    let pulled0 := ordinaryCohomologyPullback ℂ (Point.continuousMap φ) (DirectSum.of _ 2 ξ0)
    let cupMat0 : Matrix K K ℂ := Matrix.of fun i j => bXt.repr (pulled0 * bXt j) i
    let degD0 : DX → ℂ := fun d =>
      ((degreeOnNumericalQuotient X.structureMap L0 d.val : ℤ) : ℂ)
    obtain ⟨derivative, hderiv_def, hrec0⟩ := hConn L0 hL0
    have hdeg0 : ∀ (d : DX) (m : K →₀ ℕ), (d ≠ 0 ∨ m ≠ 0) →
        degD0 d + ((Finsupp.degree m : ℕ) : ℂ) ≠ 0 := by
      intro d m hdm
      by_cases hd : d = 0
      · subst hd
        have hm : m ≠ 0 := hdm.resolve_left (not_not.mpr rfl)
        have hdegm : Finsupp.degree m ≠ 0 := fun h0 =>
          hm ((Finsupp.degree_eq_zero_iff m).mp h0)
        change ((degreeOnNumericalQuotient X.structureMap L0 (0 : DX).val : ℤ) : ℂ) +
          ((Finsupp.degree m : ℕ) : ℂ) ≠ 0
        have hd0 : degreeOnNumericalQuotient X.structureMap L0 (0 : DX).val = 0 := map_zero _
        rw [hd0, Int.cast_zero, zero_add]
        exact Nat.cast_ne_zero.mpr hdegm
      · have hposR : (0 : ℝ) < energyOnEffectiveNumericalClasses X.structureMap L0 d :=
          positiveEnergyOnEffectiveNumericalClasses X L0 hGrothendieck hL0 d hd
        rw [energyOnEffectiveNumericalClasses_apply] at hposR
        have hposZ : (0 : ℤ) < degreeOnNumericalQuotient X.structureMap L0 d.val := by
          exact_mod_cast hposR
        have hsumZ : (0 : ℤ) < degreeOnNumericalQuotient X.structureMap L0 d.val +
            ((Finsupp.degree m : ℕ) : ℤ) := by
          omega
        have hneZ : degreeOnNumericalQuotient X.structureMap L0 d.val +
            ((Finsupp.degree m : ℕ) : ℤ) ≠ 0 := ne_of_gt hsumZ
        dsimp only [degD0]
        exact_mod_cast hneZ
    have hC0 : ∀ i j, ((derivative i j).coeff 0).coeff 0 = 0 := by
      intro i j
      apply HahnSeries.ext; funext k
      apply LaurentPolynomial.ext; intro z
      simp only [HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      change coef (derivative i j) 0 0 k z = 0
      have h := hderiv_def i j 0 0 k z
      rw [h]
      split_ifs with hz
      · simp [degD0, map_zero]
      · rfl
    have hCz0 : ∀ i j d m k z, z ≠ 0 → coef (derivative i j) d m k z = 0 := by
      intro i j d m k z hz
      rw [hderiv_def i j d m k z]
      simp [hz]
    let cup0 : Matrix K K R := Matrix.of fun i j => TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (cupMat0 i j))))
    have hrecMatch : ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
        (degD0 d + ((Finsupp.degree m : ℕ) : ℂ)) * coef ((G * ΨF') i j) d m k z =
          coef (((G * ΨF') * (cup0 + derivative) -
            cup0 * (G * ΨF')) i j) d m k (z + 1) := by
      intro i j d m k z
      have h := hrec0 i j d m k z
      simp only [degD0, cupMat0, cup0, pulled0, ξ0] at h ⊢
      exact h
    have hProps := connectionRecurrence_support (D := DX) (K := K) p e hp hfin
      (A := G * ΨF') (C := derivative) (cupMat := cupMat0) degD0 hdeg0
      (by
        refine Matrix.ext fun i j => ?_
        have h0 := congrFun (congrFun hA'orig i) j
        by_cases hij : i = j
        · simpa only [Matrix.map_apply, Matrix.one_apply, origin, hij] using h0
        · simpa only [Matrix.map_apply, Matrix.one_apply, origin, hij] using h0)
      hC0 hCz0 hrecMatch
    have hNegA' : ∀ i j d m k z, 0 < z → coef ((G * ΨF') i j) d m k z = 0 := hProps.1
    have hNormA' : norm (G * ΨF') := by
      intro i j d m k
      have h := hProps.2.1 i j d m k
      dsimp only [coef, norm] at h ⊢
      by_cases hij : i = j
      · simp [Matrix.one_apply, hij] at h ⊢
        exact h
      · simp [Matrix.one_apply, hij] at h ⊢
        exact h
    have hMinusA' : ∀ i j d m k, (d ≠ 0 ∨ m ≠ 0) →
        (degD0 d + ((Finsupp.degree m : ℕ) : ℂ)) * coef ((G * ΨF') i j) d m k (-1) =
          coef (derivative i j) d m k 0 := hProps.2.2
    have hPosΨF' : pos ΨF' := by
      intro i j d m k z hz
      have hconst : ∀ d' m' k', (d' ≠ 0 ∨ m' ≠ 0) → coef (Ψ' i j) d' m' k' z = 0 :=
        fun d' m' k' _ => hPosPsip i j d' m' k' z hz
      have h := loopBulkSubstitution_const_slice_eq p e hp hfin F' hF'0
        (Ψ' i j) (ΨF' i j) (hSubF' i j) z hconst d m k
      exact h.trans (hPosPsip i j d m k z hz)
    let C := Ring.inverse ΨFN * ΨF'
    have hNC : (G * ΨFN) * C = G * ΨF' := by
      dsimp only [C]
      rw [← mul_assoc, ← hFactor]
    have hC_eq : C = Ring.inverse (G * ΨFN) * (G * ΨF') := by
      calc C = 1 * C := (one_mul C).symm
        _ = (Ring.inverse (G * ΨFN) * (G * ΨFN)) * C := by
            rw [Ring.inverse_mul_cancel (G * ΨFN) hUnitN]
        _ = Ring.inverse (G * ΨFN) * ((G * ΨFN) * C) := by rw [mul_assoc]
        _ = Ring.inverse (G * ΨFN) * (G * ΨF') := by rw [hNC]
    have hPosC : pos C := by
      intro i j d m k z hz
      exact loopSupport_matrix_mul p e (P := fun z => 0 ≤ z) (Q := fun z => 0 ≤ z)
        (R := fun z => 0 ≤ z) (fun _ _ ha hb => add_nonneg ha hb) (Ring.inverse ΨFN) ΨF'
        (fun i j d m k z hz => hPosPpos i j d m k z (not_le.1 hz))
        (fun i j d m k z hz => hPosΨF' i j d m k z (not_le.1 hz)) i j d m k z (not_le.2 hz)
    have hNegC : neg C := by
      intro i j d m k z hz
      rw [hC_eq]
      exact loopSupport_matrix_mul p e (P := fun z => z ≤ 0) (Q := fun z => z ≤ 0)
        (R := fun z => z ≤ 0) (fun _ _ ha hb => add_nonpos ha hb)
        (Ring.inverse (G * ΨFN)) (G * ΨF')
        (fun i j d m k z hz => hNegNinv i j d m k z (not_le.1 hz))
        (fun i j d m k z hz => hNegA' i j d m k z (not_le.1 hz)) i j d m k z (not_le.2 hz)
    have hC_one : C = 1 := by
      refine (normalizedFactorization_overlap (V := K) (Γ := K) (M := DX) p e C hPosC hNegC).2 ?_
      intro i j d m k
      have hsub : (G * ΨFN - 1) * C = G * ΨF' - C := by
        rw [sub_mul, one_mul, hNC]
      have hNsub_neg : ∀ i j d m k (z : ℤ), ¬ z < 0 →
          coef ((G * ΨFN - 1) i j) d m k z = 0 := by
        intro i j d m k z hz
        dsimp only [coef]
        rw [Matrix.sub_apply, TauCeti.NovikovSeries.coeff_sub,
          TauCeti.SuperMvPowerSeries.coeff_sub, HahnSeries.coeff_sub,
          AddMonoidAlgebra.coeff_sub_apply, sub_eq_zero]
        rcases (not_lt.1 hz).eq_or_lt with h0 | h0
        · rw [← h0]
          simpa only [coef, G] using hNormN i j d m k
        · have hNeg := hNegN i j d m k z h0
          dsimp only [coef, G] at hNeg
          rw [hNeg]
          by_cases hij : i = j <;> by_cases hd : d = 0 <;> by_cases hm : m = 0 <;>
            by_cases hk : k = 0 <;>
            simp [Matrix.one_apply, TauCeti.NovikovSeries.coeff_one,
              TauCeti.SuperMvPowerSeries.coeff_one, HahnSeries.coeff_one,
              LaurentPolynomial.coeff_one, hij, hd, hm, hk, h0.ne']
      have h0 := loopSupport_matrix_mul p e (P := fun z => z < 0) (Q := fun z => z ≤ 0)
        (R := fun z => z < 0) (fun _ _ ha hb => add_neg_of_neg_of_nonpos ha hb)
        (G * ΨFN - 1) C hNsub_neg
        (fun i j d m k z hz => hNegC i j d m k z (not_le.1 hz)) i j d m k 0 (lt_irrefl 0)
      rw [hsub, Matrix.sub_apply, TauCeti.NovikovSeries.coeff_sub,
        TauCeti.SuperMvPowerSeries.coeff_sub, HahnSeries.coeff_sub,
        AddMonoidAlgebra.coeff_sub_apply, sub_eq_zero] at h0
      exact h0.symm.trans (hNormA' i j d m k)
    have hΨF'_eq : ΨF' = ΨFN := by
      calc ΨF' = 1 * ΨF' := (one_mul ΨF').symm
        _ = (ΨFN * Ring.inverse ΨFN) * ΨF' := by rw [Ring.mul_inverse_cancel ΨFN hUnitΨF]
        _ = ΨFN * C := by rw [mul_assoc]
        _ = ΨFN := by rw [hC_one, mul_one]
    have hs_ne : s ≠ 0 := by
      dsimp only [s, stride]
      split_ifs <;> omega
    have hexp0 : (fun d : effectiveNumericalCurveClasses Xt.structureMap =>
        ((ex.2.1 d).1, s * (ex.2.1 d).2 2)) 0 = 0 := by
      dsimp only [ex]
      rw [masterFourierNovikovExponents_blowup_apply X I r hr codimension g 0]
      dsimp only
      refine Prod.ext (map_zero _) (mul_eq_zero.mpr (Or.inr (map_zero _)))
    have hS0 := descendantPowerSeriesEvaluation_loop_zero (J := K) (K := K)
      Xt bXt deg p DX e
      (fun d => ((ex.2.1 d).1, s * (ex.2.1 d).2 2)) (fun _ => 1) F' S'
      rfl hexp0 hBlow
    have hBUnit' : IsUnit (S'.map originPow) := by
      have h := (descendantRatioUnitExpansion X I r hr codimension g ampleX ampleW h
        bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis F' hF'0).2 S' hBlow
      exact h.1
    have hResS' : ∀ i d m k, ∑ j,
        coefPow ((Ring.inverse (S'.map originPow) * S') i j) d m k 1 * bXt.repr 1 j =
          sgn m i * (((F' i).coeff d).coeff m).coeff k :=
      ((descendantRatioUnitExpansion X I r hr codimension g ampleX ampleW h
        bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis F' hF'0).2 S' hBlow).2.2
    have hBU' : (S'.map originPow) * (Ring.inverse (S'.map originPow) * S') = S' := by
      rw [← mul_assoc, Ring.mul_inverse_cancel (S'.map originPow) hBUnit', one_mul]
    have hOriginProp := powerSeries_origin_loop_one_of_mul_eq (D := DX) (K := K) p e hp
      S' (S'.map originPow) (Ring.inverse (S'.map originPow) * S') rfl hBU' (by
        intro i j d m k
        have h := hS0 i j d m k
        by_cases hcond : d = 0 ∧ m = 0 ∧ k = 0
        · rw [if_pos hcond] at h ⊢
          by_cases hij : i = j
          · rw [if_pos hij] at h ⊢
            exact h
          · rw [if_neg hij] at h ⊢
            exact h
        · rw [if_neg hcond] at h ⊢
          exact h)
    have hLoopOne := hOriginProp.2
    have hResidueA' : ∀ i d m k, (d ≠ 0 ∨ m ≠ 0) →
        coef (((G * ΨF').mulVec unit i)) d m k (-1) =
          sgn m i * (((F' i).coeff d).coeff m).coeff k := by
      intro i d m k hdm
      have hAminus : ∀ j, coef ((G * ΨF') i j) d m k (-1) =
          coefPow (S' i j) d m k 1 := by
        intro j
        have h := hMinusA' i j d m k hdm
        change (degD0 d + ((Finsupp.degree m : ℕ) : ℂ)) * coef ((G * ΨF') i j) d m k (-1) =
          coef (derivative i j) d m k 0 at h
        dsimp only [degD0] at h
        rw [hderiv_def i j d m k 0] at h
        simp only [if_pos rfl] at h
        exact mul_left_cancel₀ (hdeg0 d m hdm) h
      calc coef (((G * ΨF').mulVec unit i)) d m k (-1)
          = ∑ j, coef ((G * ΨF') i j) d m k (-1) * bXt.repr 1 j := by
              simpa only [unit] using loopMatrix_mulVec_constant_coeff p e (G * ΨF')
                (fun j => bXt.repr 1 j) i d m k (-1)
        _ = ∑ j, coefPow (S' i j) d m k 1 * bXt.repr 1 j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hAminus j]
        _ = ∑ j, coefPow ((Ring.inverse (S'.map originPow) * S') i j) d m k 1 *
              bXt.repr 1 j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simpa only [coefPow] using congrArg (fun x : ℂ => x * bXt.repr 1 j)
                (hLoopOne i j d m k hdm)
        _ = sgn m i * (((F' i).coeff d).coeff m).coeff k := hResS' i d m k
    have hF'_eq : F' = F := by
      funext i
      refine TauCeti.NovikovSeries.ext fun d =>
        TauCeti.SuperMvPowerSeries.ext (funext fun m => ?_)
      apply HahnSeries.ext; funext k
      by_cases hdm : d = 0 ∧ m = 0
      · rcases hdm with ⟨rfl, rfl⟩
        have h1 : ((((F' i).coeff 0).coeff 0).coeff k) = 0 := by
          rw [hF'0 i]; rfl
        have h2 : ((((F i).coeff 0).coeff 0).coeff k) = 0 := by
          rw [hF0 i]; rfl
        rw [h1, h2]
      · have hdm' : d ≠ 0 ∨ m ≠ 0 := by
          by_contra hnot
          push Not at hnot
          exact hdm hnot
        have hres' := hResidueA' i d m k hdm'
        have hresN := hResidueMinusN i d m k
        rw [hΨF'_eq] at hres'
        have hsgn : sgn m i ≠ 0 := by
          dsimp only [sgn]
          exact pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)
        exact mul_left_cancel₀ hsgn (hres'.symm.trans hresN)
    let gen (i : K) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X p
        (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
    have hf'_eq : f' = f := by
      funext i
      have hsub_f' : NovikovSuperSubstitution p e F (f' i) (gen i) := by
        rw [← hF'_eq]
        exact ((isAdmissibleCoordinateInverse_iff (L := LaurentSeries ℂ) p e f' F').mp hF' i).2.1
      have hsub_f : NovikovSuperSubstitution p e F (f i) (gen i) :=
        ((isAdmissibleCoordinateInverse_iff (L := LaurentSeries ℂ) p e f F).mp hF_spec i).2.1
      exact hOrd.2 (f' i) (f i) (gen i) hsub_f' hsub_f
    have hcoords'_eq : coords' = coords := by
      funext i
      have hsplit' : coords' i = scalar (((coords' i).coeff 0).coeff 0) + f' i := by
        show coords' i = scalar (((coords' i).coeff 0).coeff 0) +
          (coords' i - scalar (((coords' i).coeff 0).coeff 0))
        rw [add_sub_cancel]
      rw [hsplit', hcoord0 i, hf'_eq, ← hCoordSplit i]
    have hΨ'_eq : Ψ' = Ψ := by
      refine Matrix.ext fun i j => ?_
      have hsub' : IsLoopBulkSubstitution p e F (Ψ' i j) (ΨFN i j) := by
        rw [← hF'_eq, ← hΨF'_eq]
        exact hSubF' i j
      exact hLoopOrd.2 (Ψ' i j) (Ψ i j) (ΨFN i j) hsub' (hSubstN i j)
    exact ⟨hF'_eq, hf'_eq, hcoords'_eq, hΨ'_eq⟩
  exact ⟨hJac, hInvN, ΨFN, hSubstN, hHomM, hHomN, hHomNinv, hHomPpos, hHomΨF, hHomF,
    hUnitInit, hUnitM, hNegM, hMorigin, hUnitΨF, hPosΨF, hPosPpos, hΨForigin, hPposOrigin,
    hUnitN, hNegN, hNegNinv, hNormN, hNorigin, hFactor, hUniqueAB, desc, hdescN,
    hBUnit, hExpansionN, hResidueN, hCoordSplit, hReverse, hFinal⟩

end HodgeAtoms
