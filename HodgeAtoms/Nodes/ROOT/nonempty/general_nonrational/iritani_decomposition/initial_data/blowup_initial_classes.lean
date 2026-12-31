module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_stable_map_target
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import Hironaka.AnalyticSpace.KSpace
public import Hironaka.Manifold.DisjointUnion.Defs
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.Group.Pointwise.Set.Small
public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Module.Submodule.Order
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Archimedean.Submonoid
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.SuccPred.TypeTags
public import Mathlib.Algebra.Ring.Subring.Order
public import Mathlib.Algebra.Ring.Subsemiring.Order
public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Data.DFinsupp.FiniteInfinite
public import Mathlib.Data.DFinsupp.Interval
public import Mathlib.Data.DFinsupp.Multiset
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Nat.Upto
public import Mathlib.Data.Sigma.Interval
public import Mathlib.Data.Sum.Interval
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.RingTheory.GradedAlgebra.Noetherian
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Order.Separable
public import Mathlib.Topology.Separation.CompletelyRegular
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Models
public import TauCeti.Geometry.Manifold.ContMDiff.Defs
public import TauCeti.Topology.Separation.Sigma
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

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
local notation "E[" X "," I "]" => Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- The actual blowup Kirwan basis and the class of the smooth center. -/
structure IritaniBlowupInitialClasses
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    (zClass : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) : Prop where
  /-- The actual blowup Kirwan basis and the class of the smooth center. -/
  classes :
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
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let Z := Z[X.over,I]
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint Z) ℂ
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ hUnitX hUnitZ
    let cX (i : Σ d, ιX d) : H := DirectSum.of _ i.1 (c.1 i.1 i.2)
    let cZ (i : Σ d, Fin (r - 1) × ιZ d) : H :=
      DirectSum.of _ (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2)
    let φX (i : Σ d, ιX d) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : Σ d, ιZ d) : HZ := DirectSum.of _ i.1 (bZ i.1 i.2)
    let inclZ : Z ⟶ X.over := Over.homMk I.subschemeι rfl
    let κT : H →ₗ[ℂ] HT := masterKirwanMapTotal X.over I g h
    let Index := (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)
    let cSlice : Index → H := Sum.elim cX cZ
    let slice := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ hUnitX hUnitZ
    let Xtilde := Bl[X.over,I]
    let E := E[X.over,I]
    let φ : Xtilde ⟶ X.over := Over.homMk I.blowUpπ rfl
    let inclE : E ⟶ Xtilde := Over.homMk I.exceptionalDivisor.subschemeι rfl
    let πSch : I.exceptionalDivisor.subscheme ⟶ I.subscheme :=
      (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι
    let π : E ⟶ Z := Over.homMk πSch (by
      change πSch ≫ (I.subschemeι ≫ X.over.hom) =
        I.exceptionalDivisor.subschemeι ≫ (I.blowUpπ ≫ X.over.hom)
      have hπ : πSch ≫ I.subschemeι = I.exceptionalDivisor.subschemeι ≫ I.blowUpπ := by
        change ((I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι) ≫ I.subschemeι = _
        rw [Category.assoc, ← pullback.condition, ← Category.assoc,
          Scheme.IdealSheafData.comapIso_hom_fst]
        rfl
      rw [← Category.assoc, hπ, Category.assoc])
    let nE := h.ordinaryDivisorDimension
    let nT := h.ordinaryAmbientDimension
    let nZ := cn.2.2.1
    let nX := nZ + r
    letI : SmoothOfRelativeDimension nE E.hom := h.ordinaryDivisorSmooth
    letI : SmoothOfRelativeDimension nT Xtilde.hom := h.ordinaryAmbientSmooth
    letI : SmoothOfRelativeDimension nZ Z.hom := cn.2.2.2.1
    letI : T2Space (ComplexPoint E) := h.ordinaryDivisorHausdorff
    letI : T2Space (ComplexPoint Xtilde) := h.ordinaryAmbientHausdorff
    letI : T2Space (ComplexPoint Z) := cn.2.2.2.2.2.2.2.2.1
    letI : SecondCountableTopology (ComplexPoint E) := h.ordinaryDivisorSecondCountable
    letI : SecondCountableTopology (ComplexPoint Xtilde) := h.ordinaryAmbientSecondCountable
    letI : SecondCountableTopology (ComplexPoint Z) := cn.2.2.2.2.2.2.2.2.2.1
    letI : IsProjective X.over.hom := X.projective
    letI : IsProjective Xtilde.hom := cn.2.2.2.2.2.2.2.2.2.2.2.1
    letI : T2Space (ComplexPoint X.over) := IsProjective.complexPoint_t2Space (X := X.over)
    letI : CompactSpace (ComplexPoint X.over) := IsProjective.complexPoint_compactSpace (X := X.over)
    letI : CompactSpace (ComplexPoint Xtilde) := IsProjective.complexPoint_compactSpace (X := Xtilde)
    letI : IsClosedImmersion inclZ.left := by
      change IsClosedImmersion I.subschemeι
      infer_instance
    letI : IsClosedImmersion inclE.left := by
      change IsClosedImmersion I.exceptionalDivisor.subschemeι
      infer_instance
    letI : CompactSpace (ComplexPoint Z) :=
      (ComplexPoint.isClosedEmbedding_map_of_closedImmersion inclZ).compactSpace
    letI : CompactSpace (ComplexPoint E) :=
      (ComplexPoint.isClosedEmbedding_map_of_closedImmersion inclE).compactSpace
    let complexOriented (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
        [CompactSpace Y] [ChartedSpace (Fin n → ℂ) Y]
        [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] [ChartedSpace (Fin (2 * n) → ℝ) Y]
        (o : TauCeti.HomologicalOrientation Y (Fin (2 * n) → ℝ) (2 * n)) : Prop :=
      ∀ (y : Y) (chart : OpenPartialHomeomorph Y (Fin n → ℂ)),
        chart ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω Y →
        ∀ hy : y ∈ chart.source,
          (relativeHomologyProjection ℤ (pointComplementPair y) (2 * n)).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of Y) (2 * n)).hom
              (o.fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass n chart y hy
    ∃ (hDivisor : nT = nE + 1) (hSmoothX : SmoothOfRelativeDimension nX X.over.hom),
      letI := hSmoothX
      ∃ (chartsX : ChartedSpace (Fin (2 * nX) → ℝ) (ComplexPoint X.over))
        (chartsZ : ChartedSpace (Fin (2 * nZ) → ℝ) (ComplexPoint Z))
        (chartsE : ChartedSpace (Fin (2 * nE) → ℝ) (ComplexPoint E))
        (chartsT : ChartedSpace (Fin (2 * nT) → ℝ) (ComplexPoint Xtilde)),
        letI := chartsX
        letI := chartsZ
        letI := chartsE
        letI := chartsT
        ∃ (oX : TauCeti.HomologicalOrientation (ComplexPoint X.over) (Fin (2 * nX) → ℝ) (2 * nX))
          (oZ : TauCeti.HomologicalOrientation (ComplexPoint Z) (Fin (2 * nZ) → ℝ) (2 * nZ))
          (oE : TauCeti.HomologicalOrientation (ComplexPoint E) (Fin (2 * nE) → ℝ) (2 * nE))
          (oT : TauCeti.HomologicalOrientation (ComplexPoint Xtilde) (Fin (2 * nT) → ℝ) (2 * nT)),
          complexOriented nX _ oX ∧ complexOriented nZ _ oZ ∧
          complexOriented nE _ oE ∧ complexOriented nT _ oT ∧
          zClass = DirectSum.of _ (2 * r)
            (bettiOrientedGysinPushforward ℂ (2 * nZ) (2 * nX) (ComplexPoint Z)
              (ComplexPoint X.over) oZ oX (TopCat.ofHom (Point.continuousMap inclZ))
              0 (2 * r) (by dsimp [nX]; omega) (unitClass (TopCat.of (ComplexPoint Z)))) ∧
          let pullφ := ordinaryCohomologyPullback ℂ (Point.continuousMap φ)
          let pullπ := ordinaryCohomologyPullback ℂ (Point.continuousMap π)
          let pClass : OrdinaryCohomologyRing (ComplexPoint E) ℂ := DirectSum.of _ 2 h.p
          (∀ i, κT (cX i) = pullφ (φX i)) ∧
          (∀ i,
            let l := i.2.1.val
            let d := 2 * l + i.1
            κT (cZ i) = DirectSum.of _ (d + 2)
              (bettiOrientedGysinPushforward ℂ (2 * nE) (2 * nT) (ComplexPoint E)
                (ComplexPoint Xtilde) oE oT (TopCat.ofHom (Point.continuousMap inclE))
                d (d + 2) (by omega) ((pClass ^ l * pullπ (φZ ⟨i.1, i.2.2⟩)) d))) ∧
          (∃ β : Module.Basis Index ℂ HT, ∀ a,
            β a = κT (cSlice a) ∧ ∀ d, d ≠ slice.2.2.1 a → (β a) d = 0)

end HodgeAtoms
