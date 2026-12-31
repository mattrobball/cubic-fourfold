module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_initial_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.normalized_fourier_columns
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import TauCeti.AlgebraicGeometry.Stack.Basic
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization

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
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- The actual initial columns and finite-slice Taylor bounds for one normalized Fourier
parameter space. The completed projections and all three primary factors use that same space. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data"]
theorem iritaniFourierInitialData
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
    (hUnitX : ∃ i, bX 0 i = (TopCat.of (ComplexPoint X.over)).singularCohomologyZeroOne (k := ℂ))
    (hUnitZ : ∃ i, bZ 0 i = (TopCat.of (ComplexPoint Z[X.over,I])).singularCohomologyZeroOne (k := ℂ))
    {N : ℕ} :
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
    let J := Fin N ×ₗ ℕ
    let weight (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let hUnitX' := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)
    let hUnitZ' := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)
    ∃ zClass : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ,
      IritaniBlowupInitialClasses X I r hr codimension g h bX bZ hUnitX' hUnitZ' zClass ∧
      ∀ (frame : MasterEquivariantFrame X I g N) (one : Fin N),
        frame.basis one = 1 →
        ∃ P : MasterFourierParameterSpace X I r hr codimension g (weight frame.degree),
          GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P ∧
          IritaniNormalizedFourierColumns X I r hr codimension g h bX bZ hUnitX' hUnitZ' frame P ∧
          let q := qExponent N₁[X.over]
          let Xt := smoothCenterBlowupVariety X I r hr codimension
          let cn := masterCenterNormalData X I r hr codimension
          let Z := Z[X.over,I]
          let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
          let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
          let HZ := OrdinaryCohomologyRing (ComplexPoint Z) ℂ
          let HCenter := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
          letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
          letI : ConnectedSpace X.over.left := inferInstance
          letI : Smooth X.over.hom := X.smooth
          letI : MulAction ℂˣ (ComplexPoint Z) :=
            Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
          letI : ContinuousSMul ℂˣ (ComplexPoint Z) := trivialTorusAction_continuousSMul (ComplexPoint Z)
          let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
            g h bX bZ hUnitX' hUnitZ'
          let cX (i : Σ d, ιX d) : H := DirectSum.of _ i.1 (c.1 i.1 i.2)
          let cZ (i : Σ d, Fin (r - 1) × ιZ d) : H :=
            DirectSum.of _ (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2)
          let φX (i : Σ d, ιX d) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
          let φZ (i : Σ d, ιZ d) : HZ := DirectSum.of _ i.1 (bZ i.1 i.2)
          let inclZ : Z ⟶ X.over := Over.homMk I.subschemeι rfl
          let restrictZ : HX →ₐ[ℂ] HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap inclZ)
          let toCenter : HZ →ₐ[ℂ] HCenter :=
            ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          let κT : H →ₗ[ℂ] HT := masterKirwanMapTotal X.over I g h
          let κX : H →ₗ[ℂ] HX := DirectSum.toModule ℂ ℕ _ fun d =>
            (DirectSum.lof ℂ ℕ _ d).comp (kirwanMapX g d).hom
          let Index := (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)
          let cSlice : Index → H := Sum.elim cX cZ
          let slice := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
            g h bX bZ hUnitX' hUnitZ'
          let sliceWeight (a : Index) := (slice.2.2.2 a).1
          let EvenIdx := {a : Index // Even (sliceWeight a)}
          let OddIdx := {a : Index // Odd (sliceWeight a)}
          let Monomial := (EvenIdx →₀ ℕ) × Finset OddIdx
          letI : LinearOrder Index := linearOrderOfSTO WellOrderingRel
          let bulkBasis := (MvPolynomial.basisMonomials EvenIdx ℂ).tensorProduct
            (Finsupp.basisSingleOne (R := ℂ) («ι» := OddIdx)).ExteriorAlgebra
          let linearCoeff {V : Type} [AddCommGroup V] [Module ℂ V]
              (κ : H →ₗ[ℂ] V) (ν : Monomial) : V :=
            ∑ᶠ a : Index, bulkBasis.repr (bulkGenerator ℂ sliceWeight a) ν • κ (cSlice a)
          let bulkOrder (ν : Monomial) : ℕ := ν.1.sum (fun _ n => n) + ν.2.card
          let finitePowers {V : Type} [Zero V] (f : ℤ → Monomial → V) : Prop :=
            ∀ ν, (Function.support (fun k => f k ν)).Finite
          let b := frame.basis
          let substituted (a : J) : BulkSuperPolynomialAlgebra ℂ sliceWeight :=
            ∑ᶠ α : Index, ((b.repr (cSlice α) a.1).coeff a.2) • bulkGenerator ℂ sliceWeight α
          let scalarCoeff (m : J →₀ ℕ) (ν : Monomial) : ℂ :=
            bulkBasis.repr (((m.toMultiset.sort (· ≤ ·)).map substituted).prod) ν
          let specialize {V : Type} [AddCommGroup V] [Module ℂ V]
              {L : Type} (f : L → (J →₀ ℕ) → V) (l : L) (ν : Monomial) : V :=
            ∑ᶠ m, scalarCoeff m ν • f l m
          let T₀ (k : ℤ) := specialize P.blowup.primary (k • q)
          let t₀ (k : ℤ) := specialize P.source.primary ((-k) • q)
          (∀ ν, (Function.support (fun m => scalarCoeff m ν)).Finite) ∧
          finitePowers T₀ ∧ finitePowers t₀ ∧
          (∀ k ν, k < 0 → T₀ k ν = 0 ∧ t₀ k ν = 0) ∧
          (∀ k ν, bulkOrder ν < 2 →
            T₀ k ν = if k = 0 then linearCoeff κT ν else 0) ∧
          (∀ ν, t₀ 0 ν = linearCoeff κX ν) ∧ t₀ 1 (0, ∅) = zClass ∧
          let hBranch (j : Fin (r - 1)) :=
            toCenter (masterCenterBranchShift X I r hr codimension j)
          let lambda (j : Fin (r - 1)) := lambdaPhase r j.val
          let etaOrigin (j : Fin (r - 1)) (k : ℤ) :=
            (P.center j).primary (0, k) 0 +
              (if k = 0 then hBranch j else 0) -
              (if k = -1 then (((r : ℂ) - 1) * lambda j) • (1 : HCenter) else 0)
          let dEta (j : Fin (r - 1)) (v : H) (k : ℤ) :=
            (b.repr v).sum fun i f =>
              f.sum fun a x =>
                x • (P.center j).primary (0, k) (Finsupp.single (toLex (i, a)) 1)
          (∀ j k, k ≤ 0 →
            etaOrigin j k =
              (if k = 0 then hBranch j else 0) -
              (if k = -1 then (((r : ℂ) - 1) * lambda j) • (1 : HCenter) else 0)) ∧
          (∀ j i k, k ≤ 0 →
            dEta j (cX i) k = if k = 0 then toCenter (restrictZ (φX i)) else 0) ∧
          (∀ j i k,
            let l := i.2.1.val
            k ≤ -((l + 1 : ℕ) : ℤ) →
            dEta j (cZ i) k = if k = -((l + 1 : ℕ) : ℤ) then
              ((-1 : ℂ) ^ l * lambda j ^ (l + 1)) • toCenter (φZ ⟨i.1, i.2.2⟩)
            else 0) := by
  let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)
  let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)
  obtain ⟨z, hz, ht⟩ := mirrorMapTaylorAsymptotics X I r hr codimension g h bX bZ ux uz (N := N)
  refine ⟨z, hz, ?_⟩
  intro frame one hone
  obtain ⟨P, hf, hp⟩ := geometricFourierConstruction X I r hr codimension g h N
    frame.basis one frame.degree hone frame.homogeneous
  refine ⟨P, hf, ?_, ?_⟩
  · exact iritaniColumnsOfCompletedProjections X I r hr codimension g h bX bZ
      hUnitX hUnitZ frame one hone P hf hp
  · exact (ht frame one hone P hf).1

end HodgeAtoms
