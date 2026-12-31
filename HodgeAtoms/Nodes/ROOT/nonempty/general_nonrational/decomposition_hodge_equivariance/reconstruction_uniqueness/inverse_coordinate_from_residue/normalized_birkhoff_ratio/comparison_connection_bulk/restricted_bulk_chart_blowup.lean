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
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.bulk_derivative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_column_transport_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_pole_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.restricted_bulk_projected_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.exists_bulk_pole_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.single_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.reindex_mul
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.primary_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.exponent_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.exists_bulk_chamber_energy
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.bulk_derivative.images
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
open BlowupCoefficientRings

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

/-- Restriction of the weighted master derivative in the blowup chart. -/
@[blueprint "HodgeAtoms.restricted_bulk_chart_blowup"]
theorem restricted_bulk_chart_blowup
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
        (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree θ) r),
    CompletedFourierProjections X I r hr codimension g ampleW h N frame.basis frame.degree P maps →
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
    let sub := BlowupCoefficientRings.blowupSubstitutionCoordinates N₁[X.over] (ramificationIndex (r : ℤ) (by exact_mod_cast hr))
    let la (l : Λ) : L := (sub.1 l, sub.2 l)
    let incl (l : Λ) : L := (l, 0)
    let scale (l : L) : L := (l.1, (s / ((r : ℤ) - 1)) * l.2)
    ∀ (a j : K) (u w : ℤ) (x : G.1 u) (y : G.1 w),
    (∀ (d : Wdeg) m k, A j d m k = if s ∣ k then finiteSliceRestrictionCoefficient p coordinates
        (maps.blowupValue u x ((d.val.1, ![d.val.2 0, d.val.2 1 - k / s, k / s]), 0)) m else 0) →
    (∀ τ, FourierCoefficientReindex incl P.blowup.primary τ →
      maps.blowupValue w y = ∑ α ∈ (coordinates a).support, coordinates a α •
        bulkVPrime Xt θ (fun d => incl (ex.2.1 d)) (fun _ => 1) cY dY BY corY τ (maps.blowupValue u x) α) →
      (∀ (d : Wdeg) m k,
        let chamberIndex : Λ := (d.val.1, ![d.val.2 0, d.val.2 1 - k / s, k / s])
        bulkVPrime Xt deg exY (fun _ => 1) cY dY BY corY τY_slice (vY₀ j) a (d.val,k) m =
          if s ∣ k then finiteSliceRestrictionCoefficient p coordinates
            (maps.blowupValue w y (chamberIndex, 0)) m else 0) := by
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
    chamberDegree laurentDegree G coordinates s c cX₀ cZ₀ hXt A B C maps hmaps
    exY exX exZ chZ sRam aExp τY_slice τX_slice τZ_slice vY₀ vX₀ vZ₀
    nY cY dY BY corY hcY hiY nX nZ cX cZ dX dZ BX BZ corX corZ hcX hcZ hiX hiZ sub la incl scale a j u w x y hA hder
  obtain ⟨_,hcoord,hinj,_,hinv,hiff,_,hlast,heven,_⟩ :=
    comparison_column_transport_coordinates X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame
  let Ct := lat.2.1.2.2
  let sN := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  obtain ⟨hproj,E,hpos,hfin⟩ := exists_bulk_chamber_energy X I r hr codimension g ampleW sN
  obtain ⟨ρ,hρ,hρfin⟩ := exists_bulk_pole_weight (I := Fin N) Ct E hpos hfin
  have hi : Function.Injective incl := fun _ _ he => congrArg (fun l : L => l.1) he
  obtain ⟨τ,hτ⟩ := fourierCoefficientReindex_exists_of_injective hi P.blowup.primary
  have hv := mem_fourierTargetPositivePiece_iff.mp (maps.blowupValue_mem u x)
  let v := maps.blowupValue u x
  have hτe (b : Λ) : τ (incl b) = P.blowup.primary b :=
    funext fun n => fourierCoefficientReindex_apply_of_injective hτ hi b n
  have hsupp (l : L) (m : J →₀ ℕ) (hne : τ l m ≠ 0) : l.1 ∈ Ct ∧ l.2 = 0 := by
    obtain ⟨b,rfl,hn⟩ := fourierCoefficientReindex_apply_ne_zero hτ hne
    exact ⟨of_not_not fun h => hn (P.blowup.support b m (Or.inl h)).1, rfl⟩
  have hpar (l : L) (m : J →₀ ℕ) (q : ℕ) (hne : (τ l m) q ≠ 0) :
      Odd q ↔ Odd (m.sum fun j e => (e : ℤ) * θ j) := by
    obtain ⟨b,rfl,_⟩ := fourierCoefficientReindex_apply_ne_zero hτ
      (show τ l m ≠ 0 by intro he; rw [he] at hne; exact hne rfl)
    rw [hτe] at hne
    have he : (q : ℤ) + lat.1.2.2.2 b + m.sum (fun j e => (e : ℤ) * θ j) = 2 :=
      P.blowup.primary_degree b m q hne
    obtain ⟨e,he'⟩ := heven b
    change lat.1.2.2.2 b = e + e at he'
    rw [Nat.odd_iff, Int.odd_iff]
    omega
  have hzero : τ (0,0) 0 = 0 := by
    change τ (incl 0) 0 = 0
    rw [hτe]
    exact (geometricFourierUnitFactorization_primary_zero X I r hr codimension g ampleW N
      frame.basis one frame.degree frame.homogeneous P hP).2.1
  have hs : s = (stride : ℤ) * ((r : ℤ) - 1) := by
    dsimp only [stride,s]
    rw [ramificationIndex_natCast]
    simp only [Int.even_natCast]
    split_ifs <;> simp
  have hex : (fun d => la (ex.2.1 d)) = exY := by
    funext d
    dsimp only [la,exY,sub]
    rw [(blowupSubstitutionCoordinates_apply _ _ _).1,(blowupSubstitutionCoordinates_apply _ _ _).2]
    refine Prod.ext (Prod.ext rfl ?_) (congrArg (fun z => z * (ex.2.1 d).2 2) hs)
    dsimp only [ex]
    rw [masterFourierNovikovExponents_blowup_apply]
    funext i
    fin_cases i <;> simp
  have hmem := (masterFourierNovikovExponents_mem_cones X I r hr codimension g).2.1
  have hfib (b : L) : {d | incl (ex.2.1 d) = b}.Finite := by
    refine ((slice_bulk_exponent_fibers X I r hr codimension g).2.2.2.2.2 (la b.1)).subset ?_
    intro d hd
    change exY d = _
    rw [← hex]
    exact congrArg la (congrArg (fun l : L => l.1) hd)
  have hp (i : K) : Odd (deg i) ↔ p i = 1 := by
    cases i <;> simp only [deg,p,Sum.elim,Int.odd_iff]
    all_goals rw [← ZMod.val_injective 2 |>.eq_iff, ZMod.val_natCast, ZMod.val_one]; omega
  let T₀ (b : Λ) (m : K →₀ ℕ) := finiteSliceRestrictionCoefficient p coordinates (P.blowup.primary b) m
  let V₀ (b : Λ) (m : K →₀ ℕ) := finiteSliceRestrictionCoefficient p coordinates (v (incl b)) m
  let Ti (l : L) (m : K →₀ ℕ) := finiteSliceRestrictionCoefficient p coordinates (τ l) m
  let Vi (l : L) (m : K →₀ ℕ) := finiteSliceRestrictionCoefficient p coordinates (v l) m
  let D₀ := bulkVPrime Xt deg ex.2.1 (fun _ => 1) cY dY BY corY T₀ V₀ a
  have hre {M : Type} [AddCommMonoid M] (φ : Λ → L) (hi : Function.Injective φ)
      (F : Λ → (K →₀ ℕ) → M) (F' : L → (K →₀ ℕ) → M)
      (he : ∀ b m, F' (φ b) m = F b m)
      (hz : ∀ l m, F' l m ≠ 0 → ∃ b, φ b = l) :
      FourierCoefficientReindex φ F F' := by
    obtain ⟨f,hf⟩ := fourierCoefficientReindex_exists_of_injective hi F
    have heq : F' = f := by
      funext l m
      by_cases hl : ∃ b, φ b = l
      · obtain ⟨b,rfl⟩ := hl
        exact (he b m).trans (fourierCoefficientReindex_apply_of_injective hf hi b m).symm
      · have h0 : F' l m = 0 := Classical.byContradiction fun hn => hl (hz l m hn)
        have h1 : f l m = 0 := by
          by_contra hn
          obtain ⟨b,hb,_⟩ := fourierCoefficientReindex_apply_ne_zero hf hn
          exact hl ⟨b,hb⟩
        exact h0.trans h1.symm
    exact heq.symm ▸ hf
  have hti : FourierCoefficientReindex incl T₀ Ti := by
    apply hre incl hi
    · intro b m
      dsimp only [Ti,T₀]
      rw [hτe]
    intro l m hn
    refine ⟨l.1, Prod.ext rfl ?_⟩
    by_contra he
    have hz : τ l = fun _ => 0 := by
      funext n
      by_contra h
      exact he (hsupp l n h).2.symm
    apply hn
    dsimp only [Ti]
    rw [hz,finiteSliceRestrictionCoefficient_zero_family]
  have hvi : FourierCoefficientReindex incl V₀ Vi := by
    apply hre incl hi V₀ Vi (fun _ _ => rfl)
    intro l m hn
    refine ⟨l.1, Prod.ext rfl ?_⟩
    by_contra he
    have hz : v l = fun _ => 0 := funext fun n => hv.1 l n (Or.inl (fun h => he h.2.symm))
    apply hn
    dsimp only [Vi]
    rw [hz,finiteSliceRestrictionCoefficient_zero_family]
  let ch (d : Wdeg) (k : ℤ) : Λ := (d.val.1, ![d.val.2 0,d.val.2 1 - k / s,k / s])
  have hinv' (d : Wdeg) (k : ℤ) (hk : s ∣ k) : la (d.val + (k / s) • aExp) = (d.val,k) := by
    refine Eq.trans (congrArg la ?_) (hinv d k hk)
    refine Prod.ext ?_ ?_
    · change d.val.1 + (k / s) • (0 : N₁[X.over]) = d.val.1
      rw [smul_zero,add_zero]
    funext i
    have he : d.val.2 2 = 0 := hlast d
    fin_cases i <;> simp [aExp,he,sub_eq_add_neg,s]
  have hdv (b : Λ) : s ∣ (la b).2 := ⟨b.2 2,(blowupSubstitutionCoordinates_apply _ sN b).2⟩
  have htl : FourierCoefficientReindex la T₀ τY_slice := by
    apply hre la hinj
    · intro b m
      dsimp only [τY_slice]
      split_ifs with hl
      · have he : (la b).1 + ((la b).2 / s) • aExp = b :=
          hinj (hinv' ⟨_,hl.1⟩ _ hl.2)
        rw [finiteSliceBlowupMap_def,he]
      have hb : b ∉ Ct := fun h => hl ⟨hproj b h,hdv b⟩
      have hz : P.blowup.primary b = fun _ => 0 :=
        funext fun n => (P.blowup.support b n (Or.inl hb)).1
      dsimp only [T₀]
      rw [hz,finiteSliceRestrictionCoefficient_zero_family]
    intro l m hn
    dsimp only [τY_slice] at hn
    split_ifs at hn with h
    · exact ⟨_,hinv ⟨_,h.1⟩ _ h.2⟩
    exact False.elim (hn rfl)
  have hvl : FourierCoefficientReindex la V₀ (vY₀ j) := by
    apply hre la hinj
    · intro b m
      dsimp only [vY₀]
      split_ifs with hl
      · have he := hA ⟨_,hl⟩ m (la b).2
        have hch : ch ⟨_,hl⟩ (la b).2 = b := hinj (hinv ⟨_,hl⟩ _ (hdv b))
        refine he.trans ((ite_eq_left (hdv b)).trans ?_)
        change V₀ (ch ⟨_,hl⟩ (la b).2) m = _
        rw [hch]
      have hb : b ∉ Ct := fun h => hl (hproj b h)
      have hz : v (incl b) = fun _ => 0 :=
        funext fun n => hv.1 _ n (Or.inl fun h => hb h.1)
      dsimp only [V₀]
      rw [hz,finiteSliceRestrictionCoefficient_zero_family]
    intro l m hn
    dsimp only [vY₀] at hn
    split_ifs at hn with h
    · rw [hA] at hn
      split_ifs at hn with hk
      · exact ⟨_,hinv ⟨_,h⟩ _ hk⟩
      exact False.elim (hn rfl)
    exact False.elim (hn rfl)
  let φ : Λ →+ L := sub.1.prod sub.2
  let ψ := AddMonoidHom.inl Λ ℤ
  obtain ⟨Di,hdi⟩ := fourierCoefficientReindex_exists_of_injective hi D₀
  obtain ⟨Dl,hdl⟩ := fourierCoefficientReindex_exists_of_injective (e := la) hinj D₀
  have hei := eq_bulkVPrime_of_reindex Xt deg ex.2.1 (fun _ => 1) cY dY BY corY hiY
    T₀ V₀ D₀ a rfl ψ hi Ti Vi Di hti hvi hdi
  have hel := eq_bulkVPrime_of_reindex Xt deg ex.2.1 (fun _ => 1) cY dY BY corY hiY
    T₀ V₀ D₀ a rfl φ hinj τY_slice (vY₀ j) Dl htl hvl hdl
  change Dl = bulkVPrime Xt deg (fun d => la (ex.2.1 d)) (fun _ => 1)
    cY dY BY corY τY_slice (vY₀ j) a at hel
  rw [hex] at hel
  intro d m k
  dsimp only
  rw [← hel]
  by_cases hk : s ∣ k
  · rw [ite_eq_left hk]
    have hE : Dl (d.val,k) m = Di (incl (ch d k)) m :=
      (congrArg (fun z => Dl z m) (hinv d k hk).symm).trans
        ((fourierCoefficientReindex_apply_of_injective hdl hinj (ch d k) m).trans
          (fourierCoefficientReindex_apply_of_injective hdi hi (ch d k) m).symm)
    rw [hE,hei,hder τ hτ]
    refine restricted_bulk_projected_sum Xt p deg θ hp coordinates hcoord (fun d => incl (ex.2.1 d))
      (fun _ => 1) cY dY hcY BY corY hiY τ hpar v a (incl (ch d k)) m ?_
    exact finite_admissible_of_pole_cone Xt (fun d => incl (ex.2.1 d)) Ct ρ hρ hρfin
      (fun _ _ => 0) rfl hfib hmem (fun _ => by simp [incl]) τ
      (fun l m hl => Classical.byContradiction fun h => hl (hsupp l m h).1)
      (fun l m k hk => Classical.byContradiction fun h => by
        have he : k = 0 := (hsupp (l,k) m h).2
        simp [he] at hk)
      hzero v (fun l m hl => hv.1 l m (Or.inl fun h => hl h.1)) hv.2.1 (incl (ch d k))
  rw [ite_eq_right hk]
  by_contra hn
  obtain ⟨b,hb,_⟩ := fourierCoefficientReindex_apply_ne_zero hdl hn
  exact hk ((hiff b d k).mp hb).1


end HodgeAtoms
