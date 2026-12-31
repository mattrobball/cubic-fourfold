module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.complexified_tangent_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The center Fourier intertwining package for branch `j`, in the project's
fundamental-solution coordinates. Clause (a): the admissible solution values
for the center chart factor `(P.center j).primary` (the translated
`σ_j - h_j`) and for its `η_j`-shift
`η_j = σ_j - (r-1)λ_j·1` (coefficients `σcoeff`, `ηcoeff` as in
`center_map_jacobian/child3`: primary plus `h_j` at `(0,0)`, minus
`((r-1) * lambdaPhase r j) • 1` at `(0,-1)`), on the reduced center
coefficient ring. Clause (tie): the center solution family `cz j` of a
dressed homogeneous input is the one realized by `C_j = maps.center j`
through the shifted Fourier words. Clauses (b), (c): every image family of a master series
satisfies `MasterFourierFlatEquations`, whose center components are the
bulk directions `θ`, the Novikov divisor directions `D_ξ` for
`ξ ∈ H_T²(W)` in `η_j`-pulled form (with the `-(χ q * lambdaPhase)` term
at `l.2 + 1`), and `z∂_z` with the `+(r-1)λ_j` term at `l.2 + 1`.
Clause (e): multiplication by the master `λ` goes to
`z∇^{σ_j}_{S∂S} + λ_j` on the center component, where `λ_j` acts at
`l.2 + 1`. Clause (d): the chamber-scalar (`𝔖`) action on the
source is intertwined with the `la`-reindexed scalar action (`S`) on
`C_j`. Finally `C_j` is homogeneous of degree `-r`, coefficientwise. -/
@[blueprint "center_fourier_connection_intertwining"]
def CenterFourierConnectionIntertwining (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (h : DegenerationHyperplaneClasses g) (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let Ct := lat.2.1.2.2
    let wt := lat.1.2.2.2
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Zv := (masterCenterNormalData X I r hr codimension).1
    let chamber (l : Λ × ℤ) := l.1 ∈ Ct ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ QW
    let chamberDegree (l : Λ × ℤ) := wt l.1
    let lauDegree (l : Λ × ℤ) := wt l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    (b : Module.Basis (Fin N) A H) → (degree : Fin N → ℕ) →
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)) →
      (maps : FourierProjectionMaps (masterFourierSourceFiltration X I r hr codimension g ω N b degree)
        (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (bulk degree))
        (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent lauDegree (bulk degree))
        (fourierTargetPositivePiece (ComplexPoint Zv.over) Λ J laurent lauDegree (bulk degree)) r) →
      Fin (r - 1) → Prop := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let F := ComplexPoint W[X.over,I]
  let A := Polynomial ℂ
  let H := BorelCohomologyRing F ℂ
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  let J := Fin N ×ₗ ℕ
  let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let L := masterOrdinaryCoordinateSubgroup N₁[X.over]
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let QW := lat.2.1.1
  let Ct := lat.2.1.2.2
  let wt := lat.1.2.2.2
  let y : L := ⟨(0, ![0,1,0]), rfl⟩
  let Sgen : Λ := (0, ![0,0,1])
  let qgen : Λ := (0, ![0,1,-1])
  let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  let stride : ℤ := (s : ℤ) / ((r : ℤ)-1)
  let ampPower : ℤ := ((r : ℤ) * s) / (2 * ((r : ℤ)-1))
  let sub := blowupSubstitutionCoordinates N₁[X.over] s
  let la (l : Λ) : Λ × ℤ := (sub.1 l, sub.2 l)
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let Z := (masterCenterNormalData X I r hr codimension).1
  let Zdata := masterCenterNormalData X I r hr codimension
  let ex := masterFourierNovikovExponents X I r hr codimension g
  let M := J →₀ ℕ
  let pos := D → M → ((Fin N × ℕ) →₀ A)
  let rat := M → localizedRationalGiventalSpace X.over I r hr codimension g ω
  let V := L → M → LocalizedBorelLoopCohomology F ℂ
  let word : L → ℤ → rat → V := @masterShiftedFourierWord X I _ _ r hr codimension g ω M
  let coordQ (d : D) : QW :=
    ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
      ⟨masterBlowupCurveEquiv X.over I d.val,
        masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
  let slice (R : rat) (d : D) (m : M) : LocalizedBorelLoopCohomology F ℂ :=
    (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff (coordQ d)
  let chamber (l : Λ × ℤ) := l.1 ∈ Ct ∧ l.2 = 0
  let laurent (l : Λ × ℤ) := l.1 ∈ QW
  let chamberDegree (l : Λ × ℤ) := wt l.1
  let lauDegree (l : Λ × ℤ) := wt l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
  let rho := Zdata.2.2.2.2.2.2.2.2.2.2.2.2
  let kir := equivariantRestrictionMaps g h rho r hr
  let lamξ : borelCohomology (ModuleCat.of ℂ ℂ) F 2 := (borelLambda F ℂ) 2
  exact fun (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ)
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree))
      (maps : FourierProjectionMaps (masterFourierSourceFiltration X I r hr codimension g ω N b degree)
        (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (bulk degree))
        (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent lauDegree (bulk degree))
        (fourierTargetPositivePiece (ComplexPoint Z.over) Λ J laurent lauDegree (bulk degree)) r)
      (j : Fin (r - 1)) =>
    let θ := bulk degree
    let input : ℤ → pos → rat → Prop := MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
    let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
    let tower (w : ℤ) : TauCeti.ModuleTower ℂ :=
      TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
    let embed (w : ℤ) : (G.1 w) →ₗ[ℂ] (tower w).lim :=
      TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
    let projZ := maps.center
    let HZ := OrdinaryCohomologyRing (ComplexPoint Zdata.1.over) ℂ
    let hj : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap Zdata.2.1.hom)
      (masterCenterBranchShift X I r hr codimension j)
    let unitShift : HZ := (((r : ℂ) - 1) * lambdaPhase r j.val) • (1 : HZ)
    let σcoeff : (Λ × ℤ) → (J →₀ ℕ) → HZ := fun ℓ m => (P.center j).primary ℓ m +
      (if ℓ = (0, 0) ∧ m = 0 then hj else 0)
    let ηcoeff : (Λ × ℤ) → (J →₀ ℕ) → HZ := fun ℓ m => σcoeff ℓ m -
      (if ℓ = (0, -1) ∧ m = 0 then unitShift else 0)
    (∃ v out, OrdinaryFourierSolutionValue Z θ ex.2.2
        (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
        (P.center j).primary v out) ∧
    (∃ v out, OrdinaryFourierSolutionValue Z θ ex.2.2
        (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
        (fun ℓ m => ηcoeff ℓ m - (if ℓ = (0, 0) ∧ m = 0 then hj else 0)) v out) ∧
    (∀ (w : ℤ) (p : pos) (R : rat), input w p R →
      ∃ bx bt cz uz, MasterFourierImages X I r hr codimension g (J →₀ ℕ) (slice R) bx bt cz ∧
        OrdinaryFourierSolutionValue Z θ ex.2.2
          (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
          (P.center j).primary uz (cz j) ∧
        ∀ (i k : ℕ),
          let δ := i • Sgen + k • qgen
          let total := w + wt δ
          let v := word (k • y) ((i : ℤ) - k) R
          ∃ hv : v ∈ G.1 total,
            let t := embed total ⟨v, hv⟩
            FourierCoefficientReindex
              (fun l : Λ × ℤ => (l.1 + sub.1 δ, stride * l.2 + ampPower + sub.2 δ))
              (fun l m => ((qAmplitude r : ℂ) * qPhase r j.val) • uz l m)
              (projZ j total t).val) ∧
    (∀ (w : ℤ) (f : D → M → LocalizedBorelLoopCohomology F ℂ)
        (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
        (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
        (cz : Fin (r - 1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
      MasterFourierImages X I r hr codimension g M f bx bt cz →
      MasterFourierFlatEquations X I r hr codimension g h θ w f bx bt cz) ∧
    (∀ (f : D → M → LocalizedBorelLoopCohomology F ℂ)
        (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
        (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
        (cz : Fin (r - 1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
      MasterFourierImages X I r hr codimension g M f bx bt cz →
      MasterFourierImages X I r hr codimension g M
        (fun d m => localizedLambda F * f d m)
        (fun l m z => ((l.2 2 : ℤ) : ℂ) • bx l m (z - 1) +
          (DirectSum.of _ 2 (ConcreteCategory.hom (kir.1 2) lamξ) :
            OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) * bx l m z)
        (fun l m z => ((l.2 2 : ℤ) : ℂ) • bt l m (z - 1) +
          (DirectSum.of _ 2 (ConcreteCategory.hom (kir.2.1 2) lamξ) :
            OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ) * bt l m z)
        (fun j' l m z =>
          (((l.1.2 2 : ℤ) : ℂ) + ((l.2 : ℂ) + (r : ℂ) / 2) / ((r : ℂ) - 1)) • cz j' l m (z - 1) +
            (DirectSum.of _ 2 (ConcreteCategory.hom kir.2.2 lamξ) :
              OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ) * cz j' l m z +
            lambdaPhase r j'.val • cz j' (l.1, l.2 + 1) m z)) ∧
    (∀ (u : ℤ) (c : Λ → M → Polynomial ℂ), FourierChamberScalarWeight Ct wt θ u c →
      ∃ cLa, FourierCoefficientReindex la c cLa ∧
        ∀ w (v : (tower w).lim), ∃ cv : (tower (u+w)).lim,
          FourierChamberScalarAction θ cLa (projZ j w v).val (projZ j (u+w) cv).val) ∧
    (∀ w (v : (tower w).lim) l m k n, (((projZ j w v).val l m).coeff k) n ≠ 0 →
      lauDegree l + m.sum (fun a e => (e : ℤ) * θ a) + 2 * (k : ℤ) + (n : ℤ) = w - (r : ℤ))

end HodgeAtoms
