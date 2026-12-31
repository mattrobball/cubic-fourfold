module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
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

attribute [local irreducible] masterFourierSourceFiltration CompletedFourierProjections

/-- Initial regular columns of the completed projections for the specified Fourier factors. -/
def IritaniNormalizedFourierColumns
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
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))) : Prop :=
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
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let q := qExponent N₁[X.over]
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let stride : ℤ := (s : ℤ) / ((r : ℤ) - 1)
    let amp := centerAmplitudePower r hr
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
      g h bX bZ hUnitX hUnitZ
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
    let ρZ (v : H) : BorelCohomologyRing (ComplexPoint Z) ℂ :=
      (masterBorelRestriction (R := ℂ) X.over I g v).2.1
    let b := frame.basis
    let degree := frame.degree
    let chamber (l : Λ × ℤ) := l.1 ∈ lat.2.1.2.2 ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ lat.2.1.1
    let chamberDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1
    let laurentDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    let V := masterOrdinaryCoordinateSubgroup N₁[X.over] →
      (J →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ
    let Filtration := Σ' (carrier : ℤ → Submodule ℂ V)
      (levels : ∀ w, ℕ → Submodule ℂ (carrier w)), ∀ w, Antitone (levels w)
    let ProjectionMaps (G : Filtration) := FourierProjectionMaps G
      (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (weight degree))
      (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree (weight degree))
      (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree (weight degree)) r
    let AmbientIndex := Σ d, ιX d
    let ExceptionalIndex := Σ d, Fin (r - 1) × ιZ d
    ∀ (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp),
    let columnSpec (G : Filtration) (maps : ProjectionMaps G) : Prop :=
      ∃ word : ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → G.1 d,
        (∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)), ∃ R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ampleW,
          let p (δ : D) (m : J →₀ ℕ) :=
            if δ = 0 ∧ m = 0 then
              Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (b.repr (DirectSum.of _ d v))
            else 0
          MasterFourierHomogeneousInput X I r hr codimension g ampleW N b degree d p R ∧
            (word d v).val = masterShiftedFourierWord X I r hr codimension g ampleW 0 0 R) ∧
        let tower (w : ℤ) : TauCeti.ModuleTower ℂ :=
          TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
        let embed (w : ℤ) : (G.1 w) →ₗ[ℂ] (tower w).lim :=
          TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
        let A₀ (v : H) (k : ℤ) : Polynomial HT :=
          ∑ d ∈ v.support, (maps.blowup d (embed d (word d (v d)))).val (k • q, 0) 0
        let B₀ (v : H) (k : ℤ) : Polynomial HX :=
          ∑ d ∈ v.support, (maps.base d (embed d (word d (v d)))).val (0, k) 0
        let C₀ (j : Fin (r - 1)) (v : H) (k : ℤ) : Polynomial HCenter :=
          ∑ d ∈ v.support, (maps.center j d (embed d (word d (v d)))).val (0, k) 0
        ∃ eZ : Polynomial HZ ≃+* BorelCohomologyRing (ComplexPoint Z) ℂ,
          eZ Polynomial.X = borelLambda (ComplexPoint Z) ℂ ∧
          (∀ a, eZ (Polynomial.C a) = ordinaryToBorelCohomology (ComplexPoint Z) (fun _ _ => rfl) a) ∧
          (∀ i : AmbientIndex, κX (cX i) = φX i ∧ ρZ (cX i) = eZ (Polynomial.C (restrictZ (φX i)))) ∧
          (∀ i : ExceptionalIndex, κX (cZ i) = 0 ∧ ρZ (cZ i) =
            eZ (((-1 : ℂ) ^ i.2.1.val) •
              (Polynomial.C (φZ ⟨i.1, i.2.2⟩) * Polynomial.X ^ (i.2.1.val + 1)))) ∧
          (∀ v : H, (eZ.symm (ρZ v)).natDegree ≤ r - 1 →
            ∀ k, A₀ v k = if k = 0 then Polynomial.C (κT v) else 0) ∧
          (∀ k, A₀ 1 k = if k = 0 then 1 else 0) ∧
          (∀ (i : AmbientIndex) (k : ℤ), k < (s : ℤ) →
            B₀ (cX i) k = if k = 0 then Polynomial.C (φX i) else 0) ∧
          (∀ (i : ExceptionalIndex) (k : ℤ), k < (s : ℤ) → B₀ (cZ i) k = 0) ∧
          (∀ (j : Fin (r - 1)) (i : AmbientIndex) (k : ℤ), k < amp + stride →
            C₀ j (cX i) k = if k = amp then
              Polynomial.C (((qAmplitude r : ℂ) * qPhase r j.val) • toCenter (restrictZ (φX i)))
            else 0) ∧
          (∀ (j : Fin (r - 1)) (i : ExceptionalIndex) (k : ℤ),
            let l := i.2.1.val
            let lead : ℤ := amp - stride * ((l : ℤ) + 1)
            k < lead + stride →
            C₀ j (cZ i) k = if k = lead then
              Polynomial.C (((qAmplitude r : ℂ) * qPhase r j.val *
                ((-1 : ℂ) ^ l * lambdaPhase r j.val ^ (l + 1))) • toCenter (φZ ⟨i.1, i.2.2⟩))
            else 0)
    let G := masterFourierSourceFiltration X I r hr codimension g ampleW N b degree
    ∃ maps : ProjectionMaps G,
      CompletedFourierProjections X I r hr codimension g ampleW h N b degree P maps ∧ columnSpec G maps

/-- Unfold the normalized initial-column predicate to its completed projection and
coefficient conditions. -/
theorem iritaniNormalizedFourierColumns_def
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
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))) : by
  have hUnfold :
      IritaniNormalizedFourierColumns X I r hr codimension g h bX bZ hUnitX hUnitZ frame P =
        IritaniNormalizedFourierColumns X I r hr codimension g h bX bZ hUnitX hUnitZ frame P := rfl
  conv_rhs at hUnfold => unfold IritaniNormalizedFourierColumns
  exact type_of% hUnfold
  := by
  have hUnfold :
      IritaniNormalizedFourierColumns X I r hr codimension g h bX bZ hUnitX hUnitZ frame P =
        IritaniNormalizedFourierColumns X I r hr codimension g h bX bZ hUnitX hUnitZ frame P := rfl
  conv_rhs at hUnfold => unfold IritaniNormalizedFourierColumns
  exact hUnfold

end HodgeAtoms
