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
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.comparison_bulk_derivative_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_column_transport_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.restricted_bulk_chart_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.restricted_bulk_chart_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.restricted_bulk_chart_center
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
local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)

/-- The differentiated restricted projections are readings of a common source element. -/
@[blueprint "HodgeAtoms.restricted_bulk_derivative_columns"]
theorem restricted_bulk_derivative_columns
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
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
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Wdeg := lat.2.1.1
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let stride : ℕ := if Even r then 1 else 2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HY := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let J := Fin N ×ₗ ℕ
    let θ (a : J) : ℤ := 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let chamber (l : Λ × ℤ) := l.1 ∈ lat.2.1.2.2 ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ Wdeg
    let chamberDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1
    let laurentDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    let G := masterFourierSourceFiltration X I r hr codimension g ampleW N frame.basis frame.degree
    let coordinates := finiteSliceMasterCoordinates X I r hr codimension g h bX bZ uX uZ N frame.basis
    let s : ℤ := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ hUnitX hUnitZ
    let cX (i : IX) : H := DirectSum.of _ i.1 (c.1 i.1 i.2)
    let cZ (i : Σ d, Fin (r - 1) × ιZ d) : H :=
      DirectSum.of _ (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2)
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ uX uZ i) →
    ∀ (A : K → Wdeg → (K →₀ ℕ) → ℤ →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
      (B : K → Wdeg → (K →₀ ℕ) → ℤ →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
      (C : Fin (r - 1) → K → Wdeg → (K →₀ ℕ) → ℤ →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ)),
    ∀ (maps : FourierProjectionMaps G
        (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree θ)
        (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree θ)
        (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree θ) r)
      (word : ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → G.1 d),
    CompletedFourierProjections X I r hr codimension g ampleW h N frame.basis frame.degree P maps →
    (∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)),
      ∃ R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ampleW,
        let p_in (δ : effectiveNumericalCurveClasses (W[X.over,I]).hom) (m : J →₀ ℕ) :=
          if δ = 0 ∧ m = 0 then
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
      ∀ j, C j i d n k = finiteSliceRestrictionCoefficient p coordinates
        (fun m => ∑ q ∈ v.support,
          maps.centerValue j q (word q (v q)) (d.val, k) m) n) →
    let exY (d : effectiveNumericalCurveClasses Xt.structureMap) : L :=
      (((ex.2.1 d).1, 0), (stride : ℤ) * ((r : ℤ) - 1) * (ex.2.1 d).2 2)
    let exX (d : effectiveNumericalCurveClasses X.structureMap) : L := ((d.val, 0), 0)
    let exZ (d : effectiveNumericalCurveClasses cn.1.structureMap) : L :=
      (((ex.2.2 d).1.1, 0), (stride : ℤ) * (ex.2.2 d).2)
    let chZ (t : Fin (r - 1)) (d : effectiveNumericalCurveClasses cn.1.structureMap) : ℂ :=
      Complex.exp (hScalar r t.val * ((ex.2.2 d).2 : ℂ));
    let sRam : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ)
    let aExp : N₁[X.over] × (Fin 3 → ℤ) := (0, ![0, -1, 1])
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
    let τZ_slice (j : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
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
          ((P.center j).primary (l.1, l.2 / (stride : ℤ))) m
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
    ∀ a j, ∃ (w : ℤ) (y : G.1 w),
      (∀ (d : Wdeg) m k,
        let chamberIndex : Λ := (d.val.1, ![d.val.2 0, d.val.2 1 - k / s, k / s])
        bulkVPrime Xt deg exY (fun _ => 1) cY dY BY corY τY_slice (vY₀ j) a (d.val,k) m =
          if s ∣ k then finiteSliceRestrictionCoefficient p coordinates
            (maps.blowupValue w y (chamberIndex, 0)) m else 0) ∧
      (∀ (d : Wdeg) m k,
        bulkVPrime X deg exX (fun _ => 1) cX dX BX corX τX_slice (vX₀ j) a (d.val,k) m =
          finiteSliceRestrictionCoefficient p coordinates (maps.baseValue w y (d.val,k)) m) ∧
      (∀ t (d : Wdeg) m k,
        bulkVPrime cn.1 deg exZ (chZ t) cZ dZ BZ corZ (τZ_slice t) (vZ₀ t j) a (d.val,k) m =
          finiteSliceRestrictionCoefficient p coordinates (maps.centerValue t w y (d.val,k)) m) := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : ConnectedSpace X.over.left := inferInstance
  letI : Smooth X.over.hom := X.smooth
  letI : IsProjective X.over.hom := X.projective
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro F H K IX IZ p uX uZ Xt cn Λ lat Wdeg deg stride ex L HX HY HZ J θ chamber laurent
    chamberDegree laurentDegree G coordinates s c cX cZ hXt A B C maps word hmaps hword hABC
    exY exX exZ chZ sRam aExp τY_slice τX_slice τZ_slice vY₀ vX₀ vZ₀
    nY cY dY BY corY hcY hiY nX nZ cX' cZ' dX dZ BX BZ corX corZ hcX hcZ hiX hiZ a j
  let sliceDeg : K → ℕ := Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2)
  have hcol_supp : ∀ j : K, (Sum.elim cX cZ j).support ⊆ {sliceDeg j} := fun j q hq => by
    rw [Finset.mem_singleton]
    by_contra hne
    have h0 : (Sum.elim cX cZ j) q = 0 := by
      cases j with
      | inl iX =>
        dsimp only [sliceDeg, Sum.elim] at hne ⊢
        exact DirectSum.of_eq_of_ne _ _ _ hne
      | inr iZ =>
        dsimp only [sliceDeg, Sum.elim] at hne ⊢
        exact DirectSum.of_eq_of_ne _ _ _ hne
    exact DFinsupp.mem_support_iff.mp hq h0
  have hcol_kirwan : ∀ j : K,
      ConcreteCategory.hom (kirwanMapXTilde h (sliceDeg j)) ((Sum.elim cX cZ j) (sliceDeg j)) =
        (bXt j) (sliceDeg j) := by
    intro j
    have hs := finiteSliceBasis_val X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ hUnitX hUnitZ j
    rw [hXt j, finiteSliceKirwanClasses_def]
    dsimp only
    rw [hs]
    cases j with
    | inl iX =>
      dsimp only [sliceDeg, cX, Sum.elim]
      have h1 := congrArg (fun x : OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ => x iX.1)
        (masterKirwanMapTotal_apply_of X.over I g h iX.1 (c.1 iX.1 iX.2))
      rw [h1, DirectSum.of_eq_same]
      symm
      apply DirectSum.of_eq_same
    | inr iZ =>
      dsimp only [sliceDeg, cZ, Sum.elim]
      have h1 := congrArg (fun x : OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ =>
          x (2 * iZ.2.1.val + iZ.1 + 2))
        (masterKirwanMapTotal_apply_of X.over I g h (2 * iZ.2.1.val + iZ.1 + 2)
          (c.2.1 iZ.1 iZ.2.1 iZ.2.2))
      rw [h1, DirectSum.of_eq_same]
      symm
      apply DirectSum.of_eq_same
  have hcol_mem : ∀ j : K, sliceDeg j ∈ (Sum.elim cX cZ j).support := by
    intro j
    rw [DFinsupp.mem_support_iff]
    intro h0
    have hkir0 : (bXt j) (sliceDeg j) = 0 := by
      rw [← hcol_kirwan j, h0, map_zero]; rfl
    apply bXt.ne_zero j
    ext q
    by_cases hq : q = sliceDeg j
    · subst hq; exact hkir0
    · rw [hXt j]
      exact finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ uX uZ j q hq
  have hcol_supp_eq : ∀ j : K, (Sum.elim cX cZ j).support = {sliceDeg j} := fun j =>
    Finset.Subset.antisymm (hcol_supp j) (Finset.singleton_subset_iff.mpr (hcol_mem j))
  let wCol (j : K) : G.1 (sliceDeg j) := word (sliceDeg j) ((Sum.elim cX cZ j) (sliceDeg j))

  have habc (d : Wdeg) (m : K →₀ ℕ) (k : ℤ) := hABC j d m k
  simp only [hcol_supp_eq, Finset.sum_singleton] at habc
  obtain ⟨R,hR,ht⟩ := hword (sliceDeg j) ((Sum.elim cX cZ j) (sliceDeg j))
  have lift (α : J) := comparison_bulk_derivative_word X I r hr codimension g ampleW h N
    frame.basis one frame.degree hOne frame.homogeneous P hP maps hmaps
    (sliceDeg j) _ R α hR (wCol j) ht
  let w : ℤ := (sliceDeg j : ℤ) + sliceDeg a
  have wt (α : J) (hα : α ∈ (coordinates a).support) : w = (sliceDeg j : ℤ) + 2 - θ α := by
    have hw : θ α = 2 - (sliceDeg a : ℤ) :=
      (comparison_column_transport_coordinates X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame).1
        a α (Finsupp.mem_support_iff.mp hα)
    rw [hw]
    unfold w
    ring
  let v (α : J) : G.1 w := if hα : α ∈ (coordinates a).support then
    ⟨(lift α).choose.val, by rw [wt α hα]; exact (lift α).choose.property⟩ else 0
  have hv (α : J) (hα : α ∈ (coordinates a).support) : (v α).val = (lift α).choose.val := by
    simp only [v, dite_eq_left hα]
  let y : G.1 w := ∑ α ∈ (coordinates a).support, coordinates a α • v α
  refine ⟨w, y, ?_, ?_, ?_⟩
  · refine restricted_bulk_chart_blowup X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame
      P one hOne hP bXt hXt A B C maps hmaps nY cY dY BY corY hcY hiY
      nX nZ cX' cZ' dX dZ BX BZ corX corZ hcX hcZ hiX hiZ a j (sliceDeg j) w (wCol j) y
      (fun d m k => (habc d m k).1) ?_
    intro τ hτ
    rw [← maps.blowup_eq_blowupValue]
    change ((maps.blowup w).toLinearMap
      (TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) y)).val = _
    simp only [y, map_sum, map_smul, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
    apply Finset.sum_congr rfl
    intro α hα
    apply congrArg (fun z => coordinates a α • z)
    rw [LinearEquiv.coe_coe]
    rw [maps.blowup_eq_blowupValue]
    exact (maps.blowupValue_congr (wt α hα) (v α) (lift α).choose (hv α hα)).trans
      ((lift α).choose_spec.2.1 cY dY hcY BY corY hiY τ hτ)
  · refine restricted_bulk_chart_base X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame
      P one hOne hP bXt hXt A B C maps hmaps nY cY dY BY corY hcY hiY
      nX nZ cX' cZ' dX dZ BX BZ corX corZ hcX hcZ hiX hiZ a j (sliceDeg j) w (wCol j) y
      (fun d m k => (habc d m k).2.1) ?_
    intro τ hτ
    rw [← maps.base_eq_baseValue]
    simp only [y, map_sum, map_smul, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
    apply Finset.sum_congr rfl
    intro α hα
    apply congrArg (fun z => coordinates a α • z)
    rw [maps.base_eq_baseValue]
    exact (maps.baseValue_congr (wt α hα) (v α) (lift α).choose (hv α hα)).trans
      ((lift α).choose_spec.1 cX' dX hcX BX corX hiX τ hτ)
  · refine restricted_bulk_chart_center X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame
      P one hOne hP bXt hXt A B C maps hmaps nY cY dY BY corY hcY hiY
      nX nZ cX' cZ' dX dZ BX BZ corX corZ hcX hcZ hiX hiZ a j (sliceDeg j) w (wCol j) y
      (fun t d m k => (habc d m k).2.2 t) ?_
    intro t τ hτ
    rw [← maps.center_eq_centerValue]
    simp only [y, map_sum, map_smul, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
    apply Finset.sum_congr rfl
    intro α hα
    apply congrArg (fun z => coordinates a α • z)
    rw [maps.center_eq_centerValue]
    exact (maps.centerValue_congr t (wt α hα) (v α) (lift α).choose (hv α hα)).trans
      ((lift α).choose_spec.2.2 t cZ' dZ hcZ BZ corZ hiZ τ hτ)

end HodgeAtoms
