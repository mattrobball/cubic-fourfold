module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.normalized_fourier_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.cone_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.homogeneous_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.slice_restrictions
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.LinearAlgebra.Basis.Basic
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.kirwan_kernel
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import Mathlib.Algebra.CharP.Synonym
public import Mathlib.Data.DFinsupp.FiniteInfinite
public import Mathlib.Data.DFinsupp.Interval
public import Mathlib.Order.CompleteLattice.PiLex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.projected_columns

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false

local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

attribute [local irreducible] masterFourierSourceFiltration CompletedFourierProjections

/-- The base and center columns of the slice classes at curve class zero, for columns that are not
zero: below the first remainder term, the coefficients of the base and center Fourier images of a
slice class at the zero bulk monomial and the zero curve class are its leading values. -/
theorem base_center_initial_columns (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type} [Fintype (Σ d, ιX d)] [Fintype (Σ d, ιZ d)]
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N)
    (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one
      frame.degree P) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let weight (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let q := qExponent N₁[X.over]
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let Z := Z[X.over,I]
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HCenter := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint Z) ℂ
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z) := trivialTorusAction_continuousSMul (ComplexPoint Z)
    let chamber (l : Λ × ℤ) := l.1 ∈ lat.2.1.2.2 ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ lat.2.1.1
    let chamberDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1
    let laurentDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    ∀ (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp),
    let G := masterFourierSourceFiltration X I r hr codimension g ampleW N frame.basis frame.degree
    ∀ (maps : FourierProjectionMaps G
        (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (weight frame.degree))
        (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree (weight frame.degree))
        (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree (weight frame.degree)) r),
      CompletedFourierProjections X I r hr codimension g ampleW h N frame.basis frame.degree P maps →
      ∀ (word : ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → G.1 d),
        (∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)),
          ∃ R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ampleW,
            let p (δ : D) (m : J →₀ ℕ) :=
              if δ = 0 ∧ m = 0 then
                Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (frame.basis.repr (DirectSum.of _ d v))
              else 0
            MasterFourierHomogeneousInput X I r hr codimension g ampleW N frame.basis frame.degree d p R ∧
              (word d v).val = masterShiftedFourierWord X I r hr codimension g ampleW 0 0 R) →
          let tower (w : ℤ) : TauCeti.ModuleTower ℂ :=
            TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
          ∀ embed : (∀ w : ℤ, (G.1 w) →ₗ[ℂ] (tower w).lim), (∀ w, embed w =
            TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)) →
          let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
            g h bX bZ hUnitX hUnitZ
          let φX (i : Σ d, ιX d) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
          let φZ (i : Σ d, ιZ d) : HZ := DirectSum.of _ i.1 (bZ i.1 i.2)
          let inclZ : Z ⟶ X.over := Over.homMk I.subschemeι rfl
          let restrictZ : HX →ₐ[ℂ] HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap inclZ)
          let toCenter : HZ →ₐ[ℂ] HCenter :=
            ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          let stride : ℤ := if Even (r : ℤ) then 1 else 2
          let amp := centerAmplitudePower r hr
          ∀ (columnDegree : (Σ d, ιX d) ⊕ (Fin (r - 1) × Σ d, ιZ d) → ℕ)
            (column : (Σ d, ιX d) ⊕ (Fin (r - 1) × Σ d, ιZ d) → H),
          (∀ i, columnDegree (.inl i) = i.1) →
          (∀ l i, columnDegree (.inr (l, i)) = 2 * l.val + i.1 + 2) →
          (∀ i, column (.inl i) = DirectSum.of _ i.1 (c.1 i.1 i.2)) →
          (∀ l i, column (.inr (l, i)) = DirectSum.of _ (2 * l.val + i.1 + 2) (c.2.1 i.1 l i.2)) →
          (∀ j, (column j) (columnDegree j) ≠ 0) →
          (∀ (i : Σ d, ιX d) (k : ℤ), k < stride * ((r : ℤ) - 1) →
            baseColumn maps embed (columnDegree (.inl i) : ℤ) (word (columnDegree (.inl i)) ((column (.inl i)) (columnDegree (.inl i)))) (0, k) 0 =
              if k = 0 then Polynomial.C (φX i) else 0) ∧
          (∀ (l : Fin (r - 1)) (i : Σ d, ιZ d) (k : ℤ), k < stride * ((r : ℤ) - 1) →
            baseColumn maps embed (columnDegree (.inr (l, i)) : ℤ) (word (columnDegree (.inr (l, i))) ((column (.inr (l, i))) (columnDegree (.inr (l, i))))) (0, k) 0 = 0) ∧
          (∀ (j : Fin (r - 1)) (i : Σ d, ιX d) (k : ℤ), k < amp + stride →
            centerColumn maps embed j (columnDegree (.inl i) : ℤ) (word (columnDegree (.inl i)) ((column (.inl i)) (columnDegree (.inl i)))) (0, k) 0 =
              if k = amp then Polynomial.C (((qAmplitude r : ℂ) * qPhase r j.val) •
                toCenter (restrictZ (φX i))) else 0) ∧
          (∀ (j l : Fin (r - 1)) (i : Σ d, ιZ d) (k : ℤ),
            k < amp - stride * ((l.val : ℤ) + 1) + stride →
            centerColumn maps embed j (columnDegree (.inr (l, i)) : ℤ) (word (columnDegree (.inr (l, i))) ((column (.inr (l, i))) (columnDegree (.inr (l, i))))) (0, k) 0 =
              if k = amp - stride * ((l.val : ℤ) + 1) then
                Polynomial.C (((qAmplitude r : ℂ) * qPhase r j.val *
                  ((-1 : ℂ) ^ l.val * lambdaPhase r j.val ^ (l.val + 1))) • toCenter (φZ i))
              else 0) := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : ConnectedSpace X.over.left := inferInstance
  letI : Smooth X.over.hom := X.smooth
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  intro F H J weight D Λ lat q Xt cn Z HX HCenter HT HZ chamber laurent chamberDegree
    laurentDegree ampleW G maps hmaps word hword tower embed hembed c φX φZ inclZ restrictZ
    toCenter stride amp columnDegree column hcX hcZ hX hZ hne
  classical
  obtain ⟨h1, h2, h3, h4⟩ := fourierBCInitialColumns X I r hr codimension g ampleW h bX bZ
    hUnitX hUnitZ frame one hOne P hP maps word hmaps hword
  have hr1 : (r : ℤ) - 1 ≠ 0 := by omega
  have hs : ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℤ) =
      stride * ((r : ℤ) - 1) := by
    rw [ramificationIndex_natCast]
    change _ = (if Even (r : ℤ) then (1 : ℤ) else 2) * ((r : ℤ) - 1)
    split_ifs
    · rw [one_mul]
    · rfl
  have hst : ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℤ) / ((r : ℤ) - 1) =
      stride := by
    rw [hs, Int.mul_ediv_cancel _ hr1]
  have hcolumn : ∀ j, DirectSum.of (fun k => ↥(borelCohomology (ModuleCat.of ℂ ℂ) F k))
      (columnDegree j) ((column j) (columnDegree j)) = column j := by
    rintro (i | ⟨l, i⟩)
    · rw [hcX, hX, DirectSum.of_eq_same]
    · rw [hcZ, hZ, DirectSum.of_eq_same]
  have hs1 : ∀ j, DFinsupp.support (column j) = {columnDegree j} := fun j => by
    rw [← hcolumn j]
    exact DirectSum.support_of (β := fun k => ↥(borelCohomology (ModuleCat.of ℂ ℂ) F k))
      (columnDegree j) _ (hne j)
  refine ⟨fun i k hk => ?_, fun l i k hk => ?_, fun j i k hk => ?_, fun j l i k hk => ?_⟩
  · have e := h1 i k (by rw [hs]; exact hk)
    beta_reduce at e
    rw [← hX i, hs1, Finset.sum_singleton] at e
    rw [baseColumn_def, hembed]
    exact e
  · have e := h2 ⟨i.1, l, i.2⟩ k (by rw [hs]; exact hk)
    beta_reduce at e
    rw [← hZ l i, hs1, Finset.sum_singleton] at e
    rw [baseColumn_def, hembed]
    exact e
  · have e := h3 j i k (by rw [hst]; exact hk)
    beta_reduce at e
    rw [← hX i, hs1, Finset.sum_singleton] at e
    rw [centerColumn_def, hembed]
    exact e
  · have e := h4 j ⟨i.1, l, i.2⟩ k (by rw [hst]; exact hk)
    beta_reduce at e
    rw [hst, ← hZ l i, hs1, Finset.sum_singleton] at e
    rw [centerColumn_def, hembed]
    exact e

end HodgeAtoms
