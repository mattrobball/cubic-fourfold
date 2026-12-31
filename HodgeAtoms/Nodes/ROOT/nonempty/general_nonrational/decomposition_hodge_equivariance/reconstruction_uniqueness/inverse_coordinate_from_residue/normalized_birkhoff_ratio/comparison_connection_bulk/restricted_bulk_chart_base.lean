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
import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.reindex_mul
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.primary_zero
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

/-- Restriction of the weighted master derivative in the base chart. -/
@[blueprint "HodgeAtoms.restricted_bulk_chart_base"]
theorem restricted_bulk_chart_base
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
    (∀ (d : Wdeg) m k, B j d m k = finiteSliceRestrictionCoefficient p coordinates (maps.baseValue u x (d.val,k)) m) →
    (∀ τ, FourierCoefficientReindex la P.source.primary τ →
      maps.baseValue w y = ∑ α ∈ (coordinates a).support, coordinates a α •
        bulkVPrime X θ (fun d => la (ex.1 d)) (fun _ => 1) cX dX BX corX τ (maps.baseValue u x) α) →
      (∀ (d : Wdeg) m k,
        bulkVPrime X deg exX (fun _ => 1) cX dX BX corX τX_slice (vX₀ j) a (d.val,k) m =
          finiteSliceRestrictionCoefficient p coordinates (maps.baseValue w y (d.val,k)) m) := by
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
    nY cY dY BY corY hcY hiY nX nZ cX cZ dX dZ BX BZ corX corZ hcX hcZ hiX hiZ sub la incl scale a j u w x y hB hder
  obtain ⟨_,hcoord,hinj,_,hinv,hiff,_,hlast,heven,_⟩ :=
    comparison_column_transport_coordinates X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame
  obtain ⟨τ,hτ⟩ := fourierCoefficientReindex_exists_of_injective (e := la) hinj P.source.primary
  let v := maps.baseValue u x
  have hv := mem_fourierTargetPositivePiece_iff.mp (maps.baseValue_mem u x)
  let sN := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  let wt := lat.1.2.2.2
  have hsupp (l : L) (m : J →₀ ℕ) (hne : τ l m ≠ 0) :
      ∃ b, la b = l ∧ b ∈ lat.2.1.2.1 ∧ τ l m = P.source.primary b m := by
    obtain ⟨b,hb,hne'⟩ := fourierCoefficientReindex_apply_ne_zero hτ hne
    refine ⟨b,hb,?_,hb ▸ fourierCoefficientReindex_apply_of_injective hτ hinj b m⟩
    exact of_not_not fun h => hne' (P.source.support b m (Or.inl h)).1
  have hsuppQ (l : L) (m : J →₀ ℕ) (hl : l.1 ∉ Wdeg) : τ l m = 0 := by
    by_contra hn
    obtain ⟨b,rfl,hb,_⟩ := hsupp l m hn
    exact hl (blowupSubstitution_fst_mem_qw_of_mem_cx X I r hr codimension g sN b hb)
  have hdeg (l : L) (m : J →₀ ℕ) (q : ℕ) (hne : (τ l m) q ≠ 0) :
      (q : ℤ) + (wt l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)) +
        m.sum (fun j e => (e : ℤ) * θ j) = 2 ∧
      (Odd q ↔ Odd (m.sum fun j e => (e : ℤ) * θ j)) := by
    obtain ⟨b,rfl,hb,hh⟩ := hsupp l m (by intro he; rw [he] at hne; exact hne rfl)
    rw [hh] at hne
    have he : (q : ℤ) + wt b + m.sum (fun j e => (e : ℤ) * θ j) = 2 :=
      P.source.primary_degree b m q hne
    have hw : wt (la b).1 + (la b).2 * (if Even (r : ℤ) then -2 else -1) = wt b :=
      weight_blowupSubstitution X I r hr codimension g b
    rw [hw]
    refine ⟨he, ?_⟩
    obtain ⟨e,he'⟩ := heven b
    change wt b = e + e at he'
    rw [Nat.odd_iff, Int.odd_iff]
    omega
  obtain ⟨E,hE,hNN,hfin,_⟩ := masterEffectiveEnergy_exists_extension X.over I r hr codimension _ g ampleW
  have hpos (l : Λ) (hl : l ∈ Wdeg) (hn : l ≠ 0) : 0 < E l := by
    change 0 < E (⟨l,hl⟩ : Wdeg).val
    rw [hE ⟨l,hl⟩]
    exact (masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW).1 _ (fun h =>
      hn (by simpa using congrArg Subtype.val h))
  obtain ⟨ρ,hρ,hρfin⟩ := exists_bulk_pole_weight (I := Fin N) Wdeg E hpos
    (fun B => (hfin (B+1)).subset (fun l hl => ⟨hl.1, lt_of_le_of_lt hl.2 (by linarith)⟩))
  have hneg (k : ℤ) (hk : k < 0) : τ (0,k) 0 = 0 := by
    by_contra hn
    obtain ⟨l,hl,hl',_⟩ := hsupp (0,k) 0 hn
    have hfst : sub.1 l = 0 := congrArg Prod.fst hl
    have hsnd : s * l.2 2 = k :=
      (blowupSubstitutionCoordinates_apply _ sN l).2.symm.trans (congrArg Prod.snd hl)
    have hlt : l.2 2 < 0 := by
      by_contra! h
      exact hk.not_ge (hsnd ▸ mul_nonneg (show 0 ≤ s by exact Nat.cast_nonneg _) h)
    have hcone : l ∈ Wdeg ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, -1, 1])} := hl'
    obtain ⟨z,hz,t,ht,rfl⟩ := AddSubmonoid.mem_sup.mp hcone
    obtain ⟨q,hq,b,hb,rfl⟩ := AddSubmonoid.mem_sup.mp hz
    obtain ⟨i,rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hb
    obtain ⟨j,rfl⟩ := AddSubmonoid.mem_closure_singleton.mp ht
    have hq0 : q.2 2 = 0 := hlast ⟨q,hq⟩
    have hi : i ≠ 0 := by
      intro hi
      subst i
      simp at hlt
      change q.2 2 + j • (1 : ℤ) < 0 at hlt
      simp [hq0] at hlt
      exact (Int.natCast_nonneg j).not_gt hlt
    have hlead : sub.1 (0, ![1,0,-1]) = (0, ![1,-1,0]) := by
      rw [show sub = blowupSubstitutionCoordinates N₁[X.over] sN from rfl,
        (blowupSubstitutionCoordinates_apply _ _ _).1]
      rfl
    have hqvar : sub.1 (0, ![0,-1,1]) = 0 := by
      rw [show sub = blowupSubstitutionCoordinates N₁[X.over] sN from rfl,
        (blowupSubstitutionCoordinates_apply _ _ _).1]
      refine Prod.ext rfl ?_
      funext idx
      fin_cases idx <;> rfl
    have hsubq : sub.1 q = q := by
      rw [show sub = blowupSubstitutionCoordinates N₁[X.over] sN from rfl,
        (blowupSubstitutionCoordinates_apply _ _ _).1]
      refine Prod.ext rfl ?_
      funext idx
      fin_cases idx <;> simp [hq0]
    rw [map_add, map_add, map_nsmul, map_nsmul, hsubq, hlead, hqvar, smul_zero, add_zero] at hfst
    have hleadpos : 0 < E (0, ![1,-1,0]) :=
      hpos _ (blowupFiberClasses_mem_qW (K := ℂ) ℂ X.over I r hr codimension _ g).1
        (fun h => one_ne_zero (α := ℤ) (congrArg (fun x : Λ => x.2 0) h))
    have he := congrArg E hfst
    rw [map_add, map_nsmul, map_zero, nsmul_eq_mul] at he
    exact (add_pos_of_nonneg_of_pos (hNN q hq) (mul_pos (show (0 : ℝ) < (i : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hi) hleadpos)).ne' he
  let bound (l : Λ) (m : J →₀ ℕ) : ℕ := if l = 0 ∧ m = 0 then 0 else
    (2 - wt l - m.sum (fun j e => (e : ℤ) * θ j)).toNat
  have hlow (l : Λ) (m : J →₀ ℕ) (k : ℤ) (hk : k < -(bound l m : ℤ)) : τ (l,k) m = 0 := by
    by_cases h : l = 0 ∧ m = 0
    · obtain ⟨rfl,rfl⟩ := h
      exact hneg k (by omega)
    ext q
    by_contra hn
    have he := (hdeg (l,k) m q hn).1
    dsimp only at he
    simp only [bound, ite_eq_right h] at hk
    split_ifs at he <;> omega
  have hzero : τ (0,0) 0 = 0 := by
    have hl : la 0 = (0,0) := Prod.ext (map_zero _) (map_zero _)
    rw [← hl, fourierCoefficientReindex_apply_of_injective hτ hinj]
    exact (geometricFourierUnitFactorization_primary_zero X I r hr codimension g ampleW N
      frame.basis one frame.degree frame.homogeneous P hP).1
  have hex : (fun d => la (ex.1 d)) = exX := by
    funext d
    dsimp only [la, sub, ex, exX]
    rw [masterFourierNovikovExponents_fst_apply, (blowupSubstitutionCoordinates_apply _ _ _).1,
      (blowupSubstitutionCoordinates_apply _ _ _).2]
    refine Prod.ext (Prod.ext rfl ?_) (mul_zero _)
    funext i
    fin_cases i <;> rfl
  have hmem (d) : (exX d).1 ∈ Wdeg := by
    rw [← hex]
    exact blowupSubstitution_fst_mem_qw_of_mem_cx X I r hr codimension g sN _
      ((masterFourierNovikovExponents_mem_cones X I r hr codimension g).1 d)
  have hinjx : Function.Injective exX := fun d e he =>
    Subtype.ext (congrArg (fun l : L => l.1.1) he)
  have hp (i : K) : Odd (deg i) ↔ p i = 1 := by
    cases i <;> simp only [deg,p,Sum.elim,Int.odd_iff]
    all_goals rw [← ZMod.val_injective 2 |>.eq_iff, ZMod.val_natCast, ZMod.val_one]; omega
  have ht : τX_slice = fun l m => finiteSliceRestrictionCoefficient p coordinates (τ l) m := by
    funext l m
    dsimp only [τX_slice]
    split_ifs with hl
    · rw [finiteSliceBaseMap_def]
      have h1 : la (l.1 + (l.2 / s) • aExp) = l := by
        refine Eq.trans (congrArg la ?_) (hinv ⟨l.1,hl.1⟩ l.2 hl.2)
        refine Prod.ext ?_ ?_
        · change l.1.1 + (l.2 / s) • (0 : N₁[X.over]) = l.1.1
          rw [smul_zero, add_zero]
        funext idx
        have he : l.1.2 2 = 0 := hlast ⟨l.1,hl.1⟩
        fin_cases idx <;> simp [aExp,he,sub_eq_add_neg,s]
      have he : τ l = P.source.primary (l.1 + (l.2 / s) • aExp) := by
        funext n
        exact (congrArg (fun z => τ z n) h1.symm).trans
          (fourierCoefficientReindex_apply_of_injective hτ hinj _ n)
      rw [he]
    · have hz : τ l = fun _ => 0 := by
        funext n
        by_contra hn
        obtain ⟨b,rfl,hb,_⟩ := hsupp l n hn
        exact hl ⟨blowupSubstitution_fst_mem_qw_of_mem_cx X I r hr codimension g sN b hb,
          ⟨b.2 2, (blowupSubstitutionCoordinates_apply _ sN b).2⟩⟩
      rw [hz, finiteSliceRestrictionCoefficient_zero_family]
  have hvx : vX₀ j = fun l m => finiteSliceRestrictionCoefficient p coordinates (v l) m := by
    funext l m
    dsimp only [vX₀]
    split_ifs with hl
    · exact hB ⟨l.1,hl⟩ m l.2
    · have hz : v l = fun _ => 0 := funext fun n => hv.1 l n (Or.inl hl)
      rw [hz, finiteSliceRestrictionCoefficient_zero_family]
  intro d m k
  have hy := hder τ hτ
  rw [hex] at hy
  rw [ht,hvx,hy]
  refine restricted_bulk_projected_sum X p deg θ hp coordinates hcoord exX (fun _ => 1)
    cX dX hcX BX corX hiX τ (fun l n q hn => (hdeg l n q hn).2) v a (d.val,k) m ?_
  exact finite_admissible_of_pole_cone X exX Wdeg ρ hρ hρfin bound (by simp [bound])
    (fun z => (Set.finite_singleton z).preimage hinjx.injOn) hmem
    (fun z => neg_nonpos.mpr (Nat.cast_nonneg _)) τ hsuppQ hlow hzero v
    (fun l m hl => hv.1 l m (Or.inl hl)) hv.2.1 (d.val,k)


end HodgeAtoms
