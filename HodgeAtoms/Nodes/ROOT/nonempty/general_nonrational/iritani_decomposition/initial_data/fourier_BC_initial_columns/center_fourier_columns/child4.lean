module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.child2
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.constant_word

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
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

attribute [local irreducible] masterFourierSourceFiltration CompletedFourierProjections

/-- The exceptional initial center column: for every smooth connected projective
complex variety `X`, smooth connected closed `Z ⊂ X` of codimension `r ≥ 2`,
master degeneration geometry `g`, ample real divisor class `ampleW` on the
master blowup, degeneration hyperplane classes `h`, homogeneous `ℂ`-bases
`{φ_{X,i}}` of `H*(X(ℂ); ℂ)` and `{φ_{Z,m}}` of `H*(Z(ℂ); ℂ)` containing the
unit classes in degree `0`, homogeneous `ℂ[λ]`-frame `frame` with a unit index
`one` (`frame.basis one = 1`), parameter-space datum `P` satisfying
`GeometricFourierUnitFactorization`, completed Fourier projections `maps`
(`CompletedFourierProjections`), and degreewise lifting map `word` realizing
each homogeneous class as a `masterShiftedFourierWord` of a
`MasterFourierHomogeneousInput`: for every branch `0 ≤ j ≤ r - 2`, degree `q`,
exceptional index `0 ≤ l ≤ r - 2`, center basis index `m`, and exceptional
exponent `k < lead + stride` (with `stride = 𝔰 / (r - 1)`,
`amp = centerAmplitudePower r hr`, and `lead = amp - stride * (l + 1)`), the
`(Q_W = 0, θ = 0)` coefficient `C₀ j (cZ ⟨q, l, m⟩) k` equals
`Polynomial.C ((qAmplitude r * qPhase r j * ((-1)^l * lambdaPhase r j^(l+1))) • toCenter (φZ ⟨q, m⟩))`
when `k = lead`, and `0` otherwise. Here one step of size `stride` in `k` is
one `𝔮^(-1/(r-1))` step, expressing
`C_j(c_{l,m})|_{Q_W=θ=0} = q_j (-1)^l λ_j^(l+1) (toCenter(φ_{Z,m}) + O(𝔮^(-1/(r-1))))`
in the graded Laurent completion of `master_data.graded_completions`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.child4"]
theorem centerFourierColumnsChild4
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
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) :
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
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let stride : ℤ := (s : ℤ) / ((r : ℤ) - 1)
    let amp := centerAmplitudePower r hr
    let cn := masterCenterNormalData X I r hr codimension
    let Z := Z[X.over,I]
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
    let cZ (i : Σ d, Fin (r - 1) × ιZ d) : H :=
      DirectSum.of _ (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2)
    let φZ (i : Σ d, ιZ d) : HZ := DirectSum.of _ i.1 (bZ i.1 i.2)
    let toCenter : HZ →ₐ[ℂ] HCenter :=
      ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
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
      (fourierTargetPositivePiece (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) Λ J chamber chamberDegree (weight degree))
      (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree (weight degree))
      (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree (weight degree)) r
    let G := masterFourierSourceFiltration X I r hr codimension g ampleW N b degree
    ∀ (one : Fin N), frame.basis one = 1 →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g
          (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))),
        GeometricFourierUnitFactorization X I r hr codimension g N
          frame.basis one frame.degree P →
      ∀ (maps : ProjectionMaps G)
        (word : ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → G.1 d),
      let tower (w : ℤ) : TauCeti.ModuleTower ℂ :=
        TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
      let embed (w : ℤ) : (G.1 w) →ₗ[ℂ] (tower w).lim :=
        TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
      let C₀ (j : Fin (r - 1)) (v : H) (k : ℤ) : Polynomial HCenter :=
        ∑ d ∈ v.support, (maps.center j d (embed d (word d (v d)))).val (0, k) 0
      CompletedFourierProjections X I r hr codimension g ampleW h N b degree P maps →
      (∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)), ∃ R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ampleW,
        let p (δ : D) (m : J →₀ ℕ) :=
          if δ = 0 ∧ m = 0 then
            Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (b.repr (DirectSum.of _ d v))
          else 0
        MasterFourierHomogeneousInput X I r hr codimension g ampleW N b degree d p R ∧
          (word d v).val = masterShiftedFourierWord X I r hr codimension g ampleW 0 0 R) →
      ∀ (j : Fin (r - 1)) (q : ℕ) (l : Fin (r - 1)) (m : ιZ q) (k : ℤ),
        let lead : ℤ := amp - stride * ((l.val : ℤ) + 1)
        k < lead + stride →
        C₀ j (cZ ⟨q, l, m⟩) k = if k = lead then
          Polynomial.C (((qAmplitude r : ℂ) * qPhase r j.val *
            ((-1 : ℂ) ^ l.val * lambdaPhase r j.val ^ (l.val + 1))) • toCenter (φZ ⟨q, m⟩))
        else 0 := by
  dsimp only
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  have : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  have : ConnectedSpace X.over.left := inferInstance
  have : ConnectedSpace I.subscheme := inferInstance
  have : Smooth X.over.hom := X.smooth
  intro one hone P hP maps word hmaps hword j q l m k hk
  have key := centerFourierColumns_constant_word X I r hr codimension g ampleW h frame one hone P hP
    maps hmaps word hword
  have hcast : ((l.val + 1 : ℕ) : ℤ) = (l.val : ℤ) + 1 := by push_cast; rfl
  have hk0 : k < centerAmplitudePower r hr -
      (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) *
        ((l.val + 1 : ℕ) : ℤ) +
      (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) := by
    rw [hcast]
    exact hk
  have hzero : ∀ d : ℕ, (maps.center j (d : ℤ) (TauCeti.ModuleTower.toLimQuotients (R := ℂ) _ _
      (word d 0))).val (0, k) 0 = 0 := by
    intro d
    refine (key d 0 0 (l.val + 1) (by rw [map_zero, map_zero, map_zero, zero_mul]; rfl) j k hk0).trans ?_
    rw [smul_zero]
    split_ifs
    · exact Polynomial.C_0
    · rfl
  refine (DFinsupp.sum_single_index
    (h := fun (d : ℕ) w => (maps.center j (d : ℤ) (TauCeti.ModuleTower.toLimQuotients (R := ℂ) _ _
      (word d w))).val (0, k) 0) (hzero (2 * l.val + q + 2))).trans ?_
  have hres := actualSliceFamily_snd_centerRestriction X.over ⟨X.isIntegral, X.projective⟩ I r hr
    codimension g h bX bZ hUnitX hUnitZ q l m
  refine (key (2 * l.val + q + 2) _ _ (l.val + 1) hres j k hk0).trans ?_
  rw [hcast]
  refine congrArg (fun y => if k = centerAmplitudePower r hr -
      (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) * ((l.val : ℤ) + 1) then
    Polynomial.C y else 0) ?_
  refine (smul_smul _ _ _).trans ?_
  refine (congrArg (fun a : ℂ => a • _) (show (qAmplitude r : ℂ) * qPhase r j.val *
      lambdaPhase r j.val ^ (l.val + 1) * (-1) ^ l.val = (qAmplitude r : ℂ) * qPhase r j.val *
      ((-1) ^ l.val * lambdaPhase r j.val ^ (l.val + 1)) by ring)).trans ?_
  exact congrArg _ (masterCenterNormalData_pullback_apply X I r hr codimension _).symm

end HodgeAtoms
