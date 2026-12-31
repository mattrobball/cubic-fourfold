module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns.api
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps.values
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import TauCeti.RingTheory.HahnSeries.Map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.comparison_divisor_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.comparison_divisor_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_column_transport_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.kirwan_values

public noncomputable section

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
open HodgeAtoms.BlowupCoefficientRings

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

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

/-- For a compatible base divisor and weight, the three restricted divisor derivatives of the
`j`-th comparison column are readings of one common weight-shifted element of the Fourier source
filtration. -/
theorem restricted_divisor_derivative_columns
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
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
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let K := Idx(ιX,ιZ,r)
    let IX := Σ d, ιX d
    let IZ := Σ d, ιZ d
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Wdeg := lat.2.1.1
    let stride : ℕ := if Even r then 1 else 2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let L := Λ × ℤ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HY := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let J := Fin N ×ₗ ℕ
    let θ (a : J) : ℤ := 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let chamber (l : L) := l.1 ∈ lat.2.1.2.2 ∧ l.2 = 0
    let laurent (l : L) := l.1 ∈ Wdeg
    let chamberDegree (l : L) := lat.1.2.2.2 l.1
    let laurentDegree (l : L) := lat.1.2.2.2 l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    let G := masterFourierSourceFiltration X I r hr codimension g ampleW N frame.basis frame.degree
    let coordinates := finiteSliceMasterCoordinates X I r hr codimension g h bX bZ uX uZ N frame.basis
    let s : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ)
    let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ hUnitX hUnitZ
    let cX (i : IX) : H := DirectSum.of _ i.1 (c.1 i.1 i.2)
    let cZ (i : Σ q, Fin (r - 1) × ιZ q) : H :=
      DirectSum.of _ (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2)
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ uX uZ i) →
    ∀ (A : K → Wdeg → (K →₀ ℕ) → ℤ → Polynomial HY)
      (B : K → Wdeg → (K →₀ ℕ) → ℤ → Polynomial HX)
      (C : Fin (r - 1) → K → Wdeg → (K →₀ ℕ) → ℤ → Polynomial HZ),
    ∀ (maps : FourierProjectionMaps G
        (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree θ)
        (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree θ)
        (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree θ) r)
      (word : ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → G.1 d),
    CompletedFourierProjections X I r hr codimension g ampleW h N frame.basis frame.degree P maps →
    (∀ d v, ∃ R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ampleW,
      let p_in (β : effectiveNumericalCurveClasses (W[X.over,I]).hom) (ν : J →₀ ℕ) :=
        if β = 0 ∧ ν = 0 then
          Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (frame.basis.repr (DirectSum.of _ d v))
        else 0
      MasterFourierHomogeneousInput X I r hr codimension g ampleW N frame.basis frame.degree d p_in R ∧
        (word d v).val = masterShiftedFourierWord X I r hr codimension g ampleW 0 0 R) →
    (∀ i (d : Wdeg) n k,
      let v := Sum.elim cX cZ i
      let chamberIndex : Λ := (d.val.1, ![d.val.2 0, d.val.2 1 - k / s, k / s])
      A i d n k = (if s ∣ k then finiteSliceRestrictionCoefficient p coordinates
        (fun m => ∑ q ∈ v.support,
          maps.blowupValue q (word q (v q)) (chamberIndex, 0) m) n else 0) ∧
      B i d n k = finiteSliceRestrictionCoefficient p coordinates
        (fun m => ∑ q ∈ v.support,
          maps.baseValue q (word q (v q)) (d.val, k) m) n ∧
      ∀ t, C t i d n k = finiteSliceRestrictionCoefficient p coordinates
        (fun m => ∑ q ∈ v.support,
          maps.centerValue t q (word q (v q)) (d.val, k) m) n) →
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
    letI : IsProjective X.over.hom := X.projective
    letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    letI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
    let chow := (cycleClass (X := X.over.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.over.left ≤ cyclesOfDimension X.over.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl := (projectiveCycleClass X.over 1).toAddMonoidHom.comp (rationalize.comp chow)
    let mk := QuotientAddGroup.mk' (⨅ L, (oneCyclePairing X.over.hom L).ker)
    let exY (d : effectiveNumericalCurveClasses Xt.structureMap) : L :=
      (((ex.2.1 d).1, 0), (stride : ℤ) * ((r : ℤ) - 1) * (ex.2.1 d).2 2)
    let exX (d : effectiveNumericalCurveClasses X.structureMap) : L := ((d.val, 0), 0)
    let exZ (d : effectiveNumericalCurveClasses cn.1.structureMap) : L :=
      (((ex.2.2 d).1.1, 0), (stride : ℤ) * (ex.2.2 d).2)
    let chZ (t : Fin (r - 1)) (d : effectiveNumericalCurveClasses cn.1.structureMap) : ℂ :=
      Complex.exp (hScalar r t.val * ((ex.2.2 d).2 : ℂ))
    let sRam : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ)
    let aExp : Λ := (0, ![0, -1, 1])
    let τY_slice (l : L) (m : K →₀ ℕ) : HY :=
      if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then
        finiteSliceBlowupMap X I r hr codimension g h bX bZ uX uZ N frame.basis frame.degree P
          inferInstance inferInstance (l.1 + (l.2 / sRam) • aExp) m
      else 0
    let τX_slice (l : L) (m : K →₀ ℕ) : HX :=
      if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then
        finiteSliceBaseMap X I r hr codimension g h bX bZ uX uZ N frame.basis frame.degree P
          inferInstance inferInstance (l.1 + (l.2 / sRam) • aExp) m
      else 0
    let τZ_slice (t : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
      if l.1 ∈ Wdeg ∧ (stride : ℤ) ∣ l.2 then
        letI : IsIntegral X.over.left := X.isIntegral
        letI : Smooth X.over.hom := X.smooth
        letI : ModObj (Torus).X W[X.over,I] := g.action
        letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
          CategoryTheory.Hom.mulAction (𝟙_ (Over S))
        letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
          MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
        letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
        letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
          Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
        finiteSliceRestrictionCoefficient p
          (finiteSliceMasterCoordinates X I r hr codimension g h bX bZ uX uZ N frame.basis)
          ((P.center t).primary (l.1, l.2 / (stride : ℤ))) m
      else 0
    let vY₀ (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HY :=
      if hl : l.1 ∈ Wdeg then A j ⟨l.1, hl⟩ m l.2 else 0
    let vX₀ (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HX :=
      if hl : l.1 ∈ Wdeg then B j ⟨l.1, hl⟩ m l.2 else 0
    let vZ₀ (t : Fin (r - 1)) (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HZ :=
      if hl : l.1 ∈ Wdeg then C t j ⟨l.1, hl⟩ m l.2 else 0
    ∀ (nY : ℕ) (cY : Module.Basis (Fin nY) ℂ HY) (dY : Fin nY → ℕ)
      (BY : HY ≃ₗ[ℂ] Module.Dual ℂ HY)
      (corY : effectiveNumericalCurveClasses Xt.structureMap → ℕ → List HY → Module.Dual ℂ HY),
      (∀ i, ∃ x, cY i = DirectSum.of _ (dY i) x) → OrdinaryFundamentalSolutionInputs Xt BY corY →
    ∀ (nX nZ : ℕ) (cX : Module.Basis (Fin nX) ℂ HX) (cZ : Module.Basis (Fin nZ) ℂ HZ)
      (dX : Fin nX → ℕ) (dZ : Fin nZ → ℕ)
      (BX : HX ≃ₗ[ℂ] Module.Dual ℂ HX) (BZ : HZ ≃ₗ[ℂ] Module.Dual ℂ HZ)
      (corX : effectiveNumericalCurveClasses X.structureMap → ℕ → List HX → Module.Dual ℂ HX)
      (corZ : effectiveNumericalCurveClasses cn.1.structureMap → ℕ → List HZ → Module.Dual ℂ HZ),
      (∀ i, ∃ x, cX i = DirectSum.of _ (dX i) x) → (∀ i, ∃ x, cZ i = DirectSum.of _ (dZ i) x) →
      OrdinaryFundamentalSolutionInputs X BX corX → OrdinaryFundamentalSolutionInputs cn.1 BZ corZ →
    ∀ (ξ : Hℂ (TopCat.of (ComplexPoint X.over)) 2) (χ : N₁[X.over] →+ ℂ),
    (∀ β, χ (mk β) = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl β)) →
    ∀ wt : L →+ ℂ, (∀ l, wt ((l, 0), 0) = χ l) → (∀ k, wt (0, k) = 0) →
      (∀ k, wt ((0, Pi.single 2 k), 0) = 0) →
    let ξX : HX := DirectSum.of _ 2 ξ
    let ξY : HY := ordinaryCohomologyPullback ℂ (Point.continuousMap
      (Over.homMk I.blowUpπ rfl : Xt.over ⟶ X.over)) ξX
    let ξZ : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (ordinaryCohomologyPullback ℂ (Point.continuousMap
        (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over)) ξX)
    ∀ j : K, ∃ (w : ℤ) (y : G.1 w),
      (∀ (d : Wdeg) m k,
        let chamberIndex : Λ := (d.val.1, ![d.val.2 0, d.val.2 1 - k / s, k / s])
        divisorVPrime Xt deg exY (fun _ => 1) cY dY BY corY wt ξY τY_slice (vY₀ j) (d.val, k) m =
          if s ∣ k then finiteSliceRestrictionCoefficient p coordinates
            (maps.blowupValue w y (chamberIndex, 0)) m else 0) ∧
      (∀ (d : Wdeg) m k,
        divisorVPrime X deg exX (fun _ => 1) cX dX BX corX wt ξX τX_slice (vX₀ j) (d.val, k) m =
          finiteSliceRestrictionCoefficient p coordinates (maps.baseValue w y (d.val, k)) m) ∧
      (∀ t (d : Wdeg) m k,
        divisorVPrime cn.1 deg exZ (chZ t) cZ dZ BZ corZ wt ξZ (τZ_slice t) (vZ₀ t j) (d.val, k) m =
          finiteSliceRestrictionCoefficient p coordinates (maps.centerValue t w y (d.val, k)) m) := by
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  let : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
  let : Smooth X.over.hom := X.smooth
  let : IsProjective X.over.hom := X.projective
  let : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.structureMap)
  let : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro F H K IX IZ p deg uX uZ Xt cn Λ lat Wdeg stride ex L HX HY HZ J θ chamber laurent
    chamberDegree laurentDegree G coordinates s c cX cZ hXt A B C maps word hmaps hword hABC
    chow rationalize cl mk exY exX exZ chZ sRam aExp τY_slice τX_slice τZ_slice vY₀ vX₀ vZ₀
    nY cY dY BY corY hcY hiY nX nZ cX' cZ' dX dZ BX BZ corX corZ hcX hcZ hiX hiZ
    ξ χ hχ wt hwt_base hwt_laurent _ ξX ξY ξZ j
  obtain ⟨_, _, _, _, _, _, _, hd_last_zero, _, _⟩ :=
    comparison_column_transport_coordinates X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame
  have hchamber_eq : ∀ (d : Wdeg) (k : ℤ),
      d.val + (k / sRam) • aExp = (d.val.1, ![d.val.2 0, d.val.2 1 - k / sRam, k / sRam]) := by
    intro d k
    have hz : d.val.2 2 = 0 := hd_last_zero d
    refine Prod.ext (by show d.val.1 + (k / sRam) • (0 : N₁[X.over]) = d.val.1; rw [smul_zero, add_zero])
      (funext fun idx => ?_)
    fin_cases idx
    · show d.val.2 0 + (k / sRam) * 0 = d.val.2 0; ring
    · show d.val.2 1 + (k / sRam) * (-1) = d.val.2 1 - k / sRam; ring
    · show d.val.2 2 + (k / sRam) * 1 = k / sRam; rw [hz]; ring
  let q₀ : ℕ := Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2) j
  have hvj_supp : (Sum.elim cX cZ j).support = {q₀} := by
    rcases j with i | i
    · refine DirectSum.support_of
        (β := fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) F q)) i.1 (c.1 i.1 i.2) ?_
      intro h0
      have hk := finiteSliceKirwanClasses_inl X I r hr codimension g h bX bZ uX uZ i
      dsimp only at hk
      refine bXt.ne_zero (.inl i) ((hXt (.inl i)).trans (hk.trans ?_))
      rw [h0, map_zero]
      exact (DirectSum.of (fun q => ↥(Hℂ (TopCat.of (ComplexPoint Xt.over)) q)) i.1).map_zero
    · refine DirectSum.support_of
        (β := fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) F q))
        (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2) ?_
      intro h0
      have hk := finiteSliceKirwanClasses_inr X I r hr codimension g h bX bZ uX uZ i
      dsimp only at hk
      refine bXt.ne_zero (.inr i) ((hXt (.inr i)).trans (hk.trans ?_))
      rw [h0, map_zero]
      exact (DirectSum.of (fun q => ↥(Hℂ (TopCat.of (ComplexPoint Xt.over)) q))
        (2 * i.2.1.val + i.1 + 2)).map_zero
  let t₀ : G.1 q₀ := word q₀ (Sum.elim cX cZ j q₀)
  obtain ⟨R₀, hR₀, ht₀⟩ := hword q₀ (Sum.elim cX cZ j q₀)
  let p₀ (β : effectiveNumericalCurveClasses (W[X.over,I]).hom) (ν : J →₀ ℕ) :=
    if β = 0 ∧ ν = 0 then
      Finsupp.mapDomain (fun i => (i, (0 : ℕ)))
        (frame.basis.repr (DirectSum.of _ q₀ (Sum.elim cX cZ j q₀)))
    else 0
  have hvY_in : ∀ (d : Wdeg) n k, vY₀ j (d.val, k) n =
      if sRam ∣ k then finiteSliceRestrictionCoefficient p coordinates
        (maps.blowupValue q₀ t₀ (d.val + (k / sRam) • aExp, 0)) n else 0 := by
    intro d n k
    have h1 := (hABC j d n k).1
    dsimp only at h1
    simp only [hvj_supp, Finset.sum_singleton] at h1
    dsimp only [vY₀]
    rw [dite_eq_left d.property, h1, hchamber_eq d k]
  have hvY_out : ∀ l n, l.1 ∉ Wdeg → vY₀ j l n = 0 := fun l n hl => by
    dsimp only [vY₀]; exact dite_eq_right hl
  have hvX_in : ∀ (d : Wdeg) n k, vX₀ j (d.val, k) n =
      finiteSliceRestrictionCoefficient p coordinates (maps.baseValue q₀ t₀ (d.val, k)) n := by
    intro d n k
    have h1 := (hABC j d n k).2.1
    dsimp only at h1
    simp only [hvj_supp, Finset.sum_singleton] at h1
    dsimp only [vX₀]
    rw [dite_eq_left d.property, h1]
  have hvX_out : ∀ l n, l.1 ∉ Wdeg → vX₀ j l n = 0 := fun l n hl => by
    dsimp only [vX₀]; exact dite_eq_right hl
  have hvZ_in : ∀ t (d : Wdeg) n k, vZ₀ t j (d.val, k) n =
      finiteSliceRestrictionCoefficient p coordinates (maps.centerValue t q₀ t₀ (d.val, k)) n := by
    intro t d n k
    have h1 := (hABC j d n k).2.2 t
    dsimp only at h1
    simp only [hvj_supp, Finset.sum_singleton] at h1
    dsimp only [vZ₀]
    rw [dite_eq_left d.property, h1]
  have hvZ_out : ∀ t l n, l.1 ∉ Wdeg → vZ₀ t j l n = 0 := fun t l n hl => by
    dsimp only [vZ₀]; exact dite_eq_right hl
  obtain ⟨dη, p', R', t', hdη_eq_wt, hdη_s, hR', ht', hdivX, hdivT, hdivZ⟩ :=
    comparison_divisor_derivative_word X I r hr codimension g ampleW h N
      frame.basis one frame.degree hOne frame.homogeneous P hP maps hmaps
      ξ χ hχ wt hwt_base hwt_laurent (q₀ : ℤ) p₀ R₀ hR₀ t₀ ht₀
  refine ⟨(q₀ : ℤ) + 2, t', ?_, ?_, ?_⟩
  · exact comparison_divisor_restrict_blowup X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ
      frame P one hP maps hmaps (q₀ : ℤ) p₀ p' R₀ R' t₀ t' hR₀ hR' ht₀ ht' (vY₀ j) hvY_in hvY_out
      nY cY dY BY corY hiY dη wt ξY hdη_eq_wt hdη_s (hdivT cY dY hcY BY corY hiY)
  · exact comparison_divisor_restrict_base X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ
      frame P one hP maps hmaps (q₀ : ℤ) p₀ R₀ t₀ t' hR₀ ht₀ (vX₀ j) hvX_in hvX_out
      nX cX' dX BX corX hiX dη wt ξX hdη_eq_wt (hdivX cX' dX hcX BX corX hiX)
  · intro t
    exact comparison_divisor_restrict_center X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ
      frame P one hP maps (q₀ : ℤ) t₀ t' t (vZ₀ t j) (hvZ_in t) (hvZ_out t)
      nZ cZ' dZ BZ corZ hiZ dη wt ξZ hdη_eq_wt (hdivZ t cZ' dZ hcZ BZ corZ hiZ)

end HodgeAtoms
