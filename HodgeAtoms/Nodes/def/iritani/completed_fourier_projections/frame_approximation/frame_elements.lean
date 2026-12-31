module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.frame_values
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.reindex
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import HodgeAtoms.Nodes.«def».iritani.fourier_degreewise_adic_tower.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations.of_images
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation.word_values
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation.reindex_support
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation.step3T
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation.step3B
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation.step3Z

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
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

open scoped Classical in
/-- Delta inputs from the frame values, representing lifts of a basis of the blowup
cohomology, and the projections of their unshifted words. -/
@[blueprint "completed_fourier_projections_frame_approximation_frame_elements"]
theorem completedFourierProjections_frame_approximation_frame_elements (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (h : DegenerationHyperplaneClasses g) (N : ℕ) :
    (by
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
    let coord (d : D) : QW :=
      ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
        ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    let x : L := ⟨(0, ![1,0,0]), rfl⟩
    let y : L := ⟨(0, ![0,1,0]), rfl⟩
    let Sgen : Λ := (0, ![0,0,1])
    let qgen : Λ := (0, ![0,1,-1])
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let stride : ℤ := (s : ℤ) / ((r : ℤ)-1)
    let ampPower : ℤ := ((r : ℤ) * s) / (2 * ((r : ℤ)-1))
    let sub := blowupSubstitutionCoordinates N₁[X.over] s
    let incl (l : Λ) : Λ × ℤ := (l,0)
    let la (l : Λ) : Λ × ℤ := (sub.1 l,sub.2 l)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let M := J →₀ ℕ
    let pos := D → M → ((Fin N × ℕ) →₀ A)
    let rat := M → localizedRationalGiventalSpace X.over I r hr codimension g ω
    let V := L → M → LocalizedBorelLoopCohomology F ℂ
    let word : L → ℤ → rat → V := @masterShiftedFourierWord X I _ _ r hr codimension g ω M
    let slice (R : rat) (d : D) (m : M) : LocalizedBorelLoopCohomology F ℂ :=
      (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff (coord d)
    let chamber (l : Λ × ℤ) := l.1 ∈ Ct ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ QW
    let chamberDegree (l : Λ × ℤ) := wt l.1
    let lauDegree (l : Λ × ℤ) := wt l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    let low (cut : ℕ) (m : M) := m.sum (fun _ a => a) < cut ∧ ∀ j ∈ m.support, j.2 < cut
    exact ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
      GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
      let θ := bulk degree
      let input : ℤ → pos → rat → Prop := MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
      let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
      let tower (w : ℤ) : TauCeti.ModuleTower ℂ := TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
      let embed (w : ℤ) : (G.1 w) →ₗ[ℂ] (tower w).lim := TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
      let XT := fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree θ
      let XB := fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent lauDegree θ
      let ZB := fourierTargetPositivePiece (ComplexPoint Z.over) Λ J laurent lauDegree θ
      ∀ maps : FourierProjectionMaps G XT XB ZB r,
        let projT := maps.blowup
        let projB := maps.base
        let projZ := maps.center
        (∀ w (p : pos) (R : rat), input w p R →
          (∃ p' R', input (w+2) p' R' ∧ word 0 1 R = word 0 0 R') ∧
          (∃ p' R', input (w+2) p' R' ∧ word x (-1) R = word 0 0 R') ∧
          ∃ bx bt cz vx vt, ∃ uz : Fin (r-1) → (Λ × ℤ) → M →
              Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
            MasterFourierImages X I r hr codimension g M (slice R) bx bt cz ∧
            MasterFourierFlatEquations X I r hr codimension g h θ w (slice R) bx bt cz ∧
            (∀ l m, l ∉ lat.2.1.2.1 → vx l m = 0 ∧ ∀ z, bx l m z = 0) ∧
            (∀ l m, l ∉ Ct → vt l m = 0 ∧ ∀ z, bt l m z = 0) ∧
            OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary vx bx ∧
            OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary vt bt ∧
            (∀ j, OrdinaryFourierSolutionValue Z θ ex.2.2
              (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
              (P.center j).primary (uz j) (cz j)) ∧
            ∀ i j : ℕ,
              let δ := i • Sgen + j • qgen
              let total := w + wt δ
              let v := word (j • y) ((i : ℤ)-j) R
              ∃ hv : v ∈ G.1 total,
                let t := embed total ⟨v,hv⟩
                FourierCoefficientReindex (fun l => incl (l+δ)) vt (projT total t).val ∧
                FourierCoefficientReindex (fun l => la (l+δ)) vx (projB total t).val ∧
                ∀ a, FourierCoefficientReindex
                  (fun l : Λ × ℤ => (l.1 + sub.1 δ, stride * l.2 + ampPower + sub.2 δ))
                  (fun l m => ((qAmplitude r : ℂ) * qPhase r a.val) • uz a l m)
                  (projZ a total t).val) →
        ∀ (K : ℕ) (β : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
          (lifts : Fin K → H) (deg : Fin K → ℕ),
          (∀ i n, n ≠ deg i → (lifts i) n = 0 ∧ (β i) n = 0) →
          (∀ i, ConcreteCategory.hom (kirwanMapXTilde h (deg i)) ((lifts i) (deg i)) = (β i) (deg i)) →
          let p (i : Fin K) (d : D) (m : M) : (Fin N × ℕ) →₀ A :=
            if d = 0 ∧ m = 0 then Finsupp.mapDomain (fun a => (a,0)) (b.repr (lifts i)) else 0
      ∃ (FVx : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
        (FVt : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
        (FVz : Fin K → Fin (r-1) → (Λ × ℤ) → M →
          Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
        (R : Fin K → rat) (v : ∀ i, G.1 (deg i))
        (bx : ∀ i, Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
        (bt : ∀ i, Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
        (cz : ∀ i, Fin (r-1) → (Λ × ℤ) → M → ℤ →
          OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
        (∀ i, FVt i 0 0 = Polynomial.C (β i) ∧
          input (deg i) (p i) (R i) ∧ (v i).val = word 0 0 (R i) ∧
          MasterFourierImages X I r hr codimension g M (slice (R i)) (bx i) (bt i)
            (cz i) ∧
          MasterFourierFlatEquations X I r hr codimension g h θ (deg i) (slice (R i))
            (bx i) (bt i) (cz i) ∧
          (∀ l m, l ∉ lat.2.1.2.1 → FVx i l m = 0) ∧
          (∀ l m, l ∉ Ct → FVt i l m = 0) ∧
          OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary
            (FVx i) (bx i) ∧
          OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary
            (FVt i) (bt i) ∧
          ∀ j, OrdinaryFourierSolutionValue Z θ ex.2.2
            (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
            (P.center j).primary (FVz i j) (cz i j)) ∧
        (∀ i, FourierCoefficientReindex incl (FVt i)
          (projT (deg i) (embed (deg i) (v i))).val) ∧
        (∀ i, FourierCoefficientReindex la (FVx i)
          (projB (deg i) (embed (deg i) (v i))).val) ∧
        (∀ i (a : Fin (r-1)), FourierCoefficientReindex
          (fun l : Λ × ℤ => (l.1, stride * l.2 + ampPower))
          (fun l m => ((qAmplitude r : ℂ) * qPhase r a.val) • FVz i a l m)
          (projZ a (deg i) (embed (deg i) (v i))).val) ∧
        (∀ i (j : Fin (r-1)) (l : Λ × ℤ) (m : M) (k n : ℕ),
          ((FVz i j l m).coeff k) n ≠ 0 → l.1 ∈ QW ∧
            (n : ℤ) + 2 * (k : ℤ) + (wt l.1 - 2 * l.2) +
              m.sum (fun a e => (e : ℤ) * θ a) = (deg i : ℤ)) ∧
        ∀ (w : ℤ) (c : Fin K → D → M → Polynomial ℂ),
          (∀ t, FourierChamberScalarWeight Set.univ (fun d => wt ((coord d).1)) θ
            (w - deg t) (c t)) →
          ∃ (pFV : D → M → ((Fin N × ℕ) →₀ Polynomial ℂ))
            (RFV : rat)
            (bxFV : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
            (btFV : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
            (czFV : Fin (r-1) → (Λ × ℤ) → M → ℤ →
              OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
            (vx' : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
            (vt' : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
            (uz' : Fin K → Fin (r-1) → (Λ × ℤ) → M →
              Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
            (∀ (d : D) (m : M) (a : Fin N) (n : ℕ), pFV d m (a, n) =
              ∑ t : Fin K, Polynomial.C ((c t d m).coeff n) * b.repr (lifts t) a) ∧
            input w pFV RFV ∧
            MasterFourierImages X I r hr codimension g M (slice RFV) bxFV btFV czFV ∧
            OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary
              (fun l m => ∑ t, vx' t l m) bxFV ∧
            OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary
              (fun l m => ∑ t, vt' t l m) btFV ∧
            (∀ j, OrdinaryFourierSolutionValue Z θ ex.2.2
              (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
              (P.center j).primary (fun l m => ∑ t, uz' t j l m) (czFV j)) ∧
            ∀ t, (∃ scalar : Λ → M → Polynomial ℂ,
                FourierCoefficientReindex (fun d => (coord d).1) (c t) scalar ∧
                FourierChamberScalarAction θ scalar (FVx t) (vx' t) ∧
                FourierChamberScalarAction θ scalar (FVt t) (vt' t)) ∧
              ∃ scalar : (Λ × ℤ) → M → Polynomial ℂ,
                FourierCoefficientReindex (fun d : D => ((coord d).1, (0 : ℤ))) (c t) scalar ∧
                ∀ j, FourierChamberScalarAction θ scalar (FVz t j) (uz' t j)) := by
  intro F A H J bulk Λ L D lat QW Ct wt coord x y Sgen qgen s stride ampPower sub
    incl la Xt Z ex M pos rat V word slice chamber laurent chamberDegree lauDegree
    low b one degree hb1 hbdeg P hP θ input G tower embed XT XB ZB maps projT
    projB projZ hmaps K β lifts deg hlifts hkir p
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  letI : Module A H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  obtain ⟨FVx, FVt, FVz, hFVhead, hFVall⟩ := by
    with_reducible
    exact masterFourierHomogeneousInput_frame_values X I r hr codimension g ω h N
      b one degree hb1 hbdeg P hP K β lifts deg hlifts hkir
  have hact_unique : ∀ {L' J' H' : Type} [AddCommMonoid L'] [LinearOrder J'] [Ring H']
      [Algebra ℂ H'] (bulk : J' → ℤ) (c : L' → (J' →₀ ℕ) → Polynomial ℂ)
      (v o₁ o₂ : L' → (J' →₀ ℕ) → Polynomial H'),
      FourierChamberScalarAction bulk c v o₁ → FourierChamberScalarAction bulk c v o₂ →
      o₁ = o₂ := by
    intro L' J' H' _ _ _ _ bulk c v o₁ o₂ h1 h2
    funext l m
    exact ((fourierChamberScalarAction_iff bulk c v o₁).mp h1 l m).2.trans
      ((fourierChamberScalarAction_iff bulk c v o₂).mp h2 l m).2.symm
  have hact_zero_left : ∀ {L' J' H' : Type} [AddCommMonoid L'] [LinearOrder J'] [Ring H']
      [Algebra ℂ H'] (bulk : J' → ℤ) (v o : L' → (J' →₀ ℕ) → Polynomial H'),
      FourierChamberScalarAction bulk 0 v o → o = 0 := by
    intro L' J' H' _ _ _ _ bulk v o h
    funext l m
    rw [((fourierChamberScalarAction_iff bulk 0 v o).mp h l m).2]
    have hsub : Function.support (fun t : (L' × (J' →₀ ℕ)) × (L' × (J' →₀ ℕ)) =>
        if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
          let word := t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort
          bulkKoszulSign bulk word.get •
            (((0 : L' → (J' →₀ ℕ) → Polynomial ℂ) t.1.1 t.1.2).map (algebraMap ℂ H') *
              v t.2.1 t.2.2)
        else 0) ⊆ ↑(∅ : Finset ((L' × (J' →₀ ℕ)) × (L' × (J' →₀ ℕ)))) := by
      intro t ht
      obtain ⟨⟨a, m1⟩, ⟨b, m2⟩⟩ := t
      have hzero : (fun t : (L' × (J' →₀ ℕ)) × (L' × (J' →₀ ℕ)) =>
          if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
            let word := t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort
            bulkKoszulSign bulk word.get •
              (((0 : L' → (J' →₀ ℕ) → Polynomial ℂ) t.1.1 t.1.2).map (algebraMap ℂ H') *
                v t.2.1 t.2.2)
          else 0) ((a, m1), (b, m2)) = 0 := by
        dsimp only
        split_ifs with _
        · simp
        · rfl
      exact absurd hzero (Function.mem_support.mp ht)
    rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_empty]
    rfl
  have hdelta_reindex : ∀ {D' L' M' A' : Type} [AddCommMonoid L'] [Zero M'] [AddCommMonoid A']
      (e : D' → L') (d₀ : D') (he0 : e d₀ = 0)
      (v : D' → M' → A') (out : L' → M' → A'),
      FourierCoefficientReindex e v out →
      (∀ d m, v d m ≠ 0 → d = d₀ ∧ m = 0) →
      (∀ l m, l ≠ 0 ∨ m ≠ 0 → out l m = 0) ∧ out 0 0 = v d₀ 0 := by
    intro D' L' M' A' _ _ _ e d₀ he0 v out hre hv
    classical
    constructor
    · intro l m hl
      refine fourierCoefficientReindex_eq_zero hre l m fun d hd => ?_
      by_contra hne
      obtain ⟨rfl, rfl⟩ := hv d m hne
      rcases hl with hl | hm
      · exact hl (by rw [← hd, he0])
      · exact hm rfl
    · rw [(fourierCoefficientReindex_eq_fibreSum hre 0 0),
        SourceMapInjective.fibreSum, finsum_mem_def,
        finsum_eq_single _ d₀ (fun d hdne => ?_),
        Set.indicator_of_mem (s := {β : D' | e β = 0}) (Set.mem_setOf.mpr he0) _]
      · by_cases hdmem : d ∈ {β : D' | e β = 0}
        · rw [Set.indicator_of_mem hdmem]
          by_contra hne
          exact hdne (hv d 0 hne).1
        · rw [Set.indicator_of_notMem hdmem]
  have hpoly_zero : ∀ {F : Type} [TopologicalSpace F]
      (x : Polynomial (OrdinaryCohomologyRing F ℂ)),
      (∀ k n, ((x.coeff k) n) = 0) → x = 0 := by
    intro F _ x hx
    apply Polynomial.ext_iff.mpr
    intro k
    exact DFinsupp.ext_iff.mpr fun n => by simp [hx k n]
  have step1 : ∀ i, ∃ (Ri : rat) (vi : G.1 (deg i))
      (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (cz : Fin (r-1) → (Λ × ℤ) → M → ℤ →
        OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
      input (deg i) (p i) Ri ∧ vi.val = word 0 0 Ri ∧
      MasterFourierImages X I r hr codimension g M (slice Ri) bx bt cz ∧
      MasterFourierFlatEquations X I r hr codimension g h θ (deg i) (slice Ri)
        bx bt cz ∧
      (∀ l m, l ∉ lat.2.1.2.1 → FVx i l m = 0) ∧
      (∀ l m, l ∉ Ct → FVt i l m = 0) ∧
      OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary
        (FVx i) bx ∧
      OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary
        (FVt i) bt ∧
      ∀ j, OrdinaryFourierSolutionValue Z θ ex.2.2
        (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
        (P.center j).primary (FVz i j) (cz j) := by
    classical
    intro i
    set cδ : Fin K → D → M → Polynomial ℂ :=
      fun j d m => if j = i ∧ d = 0 ∧ m = 0 then 1 else 0 with hcδdef
    have hδapply : ∀ j d m, cδ j d m =
        if j = i ∧ d = 0 ∧ m = 0 then (1 : Polynomial ℂ) else 0 := fun j d m => rfl
    have hcoord0 : (coord (0 : D)).1 = 0 := by
      show lat.1.2.1 (masterBlowupCurveEquiv X.over I (0 : D).val) = 0
      simp
    have hweight : ∀ j, FourierChamberScalarWeight Set.univ (fun d => wt ((coord d).1)) θ
        ((deg i : ℤ) - (deg j : ℤ)) (cδ j) := by
      intro j
      rw [fourierChamberScalarWeight_iff]
      constructor
      · intro d m hor
        rw [hδapply]
        by_cases h1 : j = i ∧ d = 0 ∧ m = 0
        · obtain ⟨-, -, rfl⟩ := h1
          rcases hor with hnot | ⟨a, -, hgt⟩
          · exact absurd (Set.mem_univ d) hnot
          · simp at hgt
        · rw [if_neg h1]
      · intro d m k hk
        rw [hδapply] at hk
        by_cases h1 : j = i ∧ d = 0 ∧ m = 0
        · obtain ⟨rfl, rfl, rfl⟩ := h1
          rw [if_pos ⟨rfl, rfl, rfl⟩] at hk
          have hk0 : k = 0 := by
            by_contra hne
            apply hk
            rw [Polynomial.coeff_one, if_neg hne]
          subst hk0
          show wt ((coord (0 : D)).1) +
              (0 : M).sum (fun a e => (e : ℤ) * θ a) + 2 * ((0 : ℕ) : ℤ) =
            (deg j : ℤ) - (deg j : ℤ)
          rw [hcoord0]
          simp
        · rw [if_neg h1] at hk
          simp at hk
    obtain ⟨pFV, RFV, bx, bt, cz, vx', vt', uz', hpFV, hinputFV, himages, hsolX',
      hsolT', hsolZ', hscal⟩ := by
      with_reducible
      exact hFVall (deg i) cδ hweight
    have hp_apply : ∀ i d m, p i d m =
        if d = 0 ∧ m = 0 then Finsupp.mapDomain (fun a => (a, 0)) (b.repr (lifts i))
        else 0 := fun i d m => rfl
    have hp_eq : pFV = p i := by
      funext d m
      apply Finsupp.ext
      rintro ⟨a, n⟩
      rw [hpFV d m a n, hp_apply]
      by_cases hd0 : d = 0 ∧ m = 0
      · obtain ⟨rfl, rfl⟩ := hd0
        rw [if_pos ⟨rfl, rfl⟩]
        rw [Finset.sum_eq_single i (fun j _ hj => by
          rw [hδapply, if_neg (fun h => hj h.1)]
          simp) (fun h => absurd (Finset.mem_univ i) h)]
        by_cases hn : n = 0
        · subst hn
          rw [hδapply, if_pos ⟨rfl, rfl, rfl⟩,
            Finsupp.mapDomain_apply_of_injective
              (f := fun a : Fin N => (a, (0 : ℕ))) (fun x y h => congrArg Prod.fst h),
            Polynomial.coeff_one_zero]
          simp
        · rw [Finsupp.mapDomain_of_notMem_range _ _ (by
            rintro ⟨x, hx⟩
            exact hn ((Prod.ext_iff.mp hx).2.symm))]
          rw [hδapply, if_pos ⟨rfl, rfl, rfl⟩, Polynomial.coeff_one, if_neg hn]
          simp
      · rw [if_neg hd0]
        simp only [Finsupp.zero_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hδapply, if_neg (fun h => hd0 ⟨h.2.1, h.2.2⟩)]
        simp
    have hinput : input (deg i) (p i) RFV := by
      rw [← hp_eq]
      exact hinputFV
    have hgoodX : ∀ l m k n, ((FVx i l m).coeff k) n ≠ 0 →
        l ∈ lat.2.1.2.1 ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
        (n : ℤ) + 2 * (k : ℤ) + wt l + m.sum (fun j e => (e : ℤ) * θ j) =
          (deg i : ℤ) := (hFVhead i).2.1
    have hgoodT : ∀ l m k n, ((FVt i l m).coeff k) n ≠ 0 →
        l ∈ Ct ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
        (n : ℤ) + 2 * (k : ℤ) + wt l + m.sum (fun j e => (e : ℤ) * θ j) =
          (deg i : ℤ) := (hFVhead i).2.2.1
    have hgoodZ : ∀ (jj : Fin (r-1)) (l : Λ × ℤ) (m : M) (k n : ℕ),
        ((FVz i jj l m).coeff k) n ≠ 0 →
        l.1 ∈ QW ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
        (n : ℤ) + 2 * (k : ℤ) + (wt l.1 - 2 * l.2) +
          m.sum (fun j e => (e : ℤ) * θ j) = (deg i : ℤ) :=
      fun jj => ((hFVhead i).2.2.2 jj).1
    have hoddX : ∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) → FVx i l m = 0 := by
      intro l m ⟨j, hjodd, hjgt⟩
      apply hpoly_zero
      intro k n
      by_contra hne
      exact absurd ((hgoodX l m k n hne).2.1 j hjodd) (not_le.mpr hjgt)
    have hoddT : ∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) → FVt i l m = 0 := by
      intro l m ⟨j, hjodd, hjgt⟩
      apply hpoly_zero
      intro k n
      by_contra hne
      exact absurd ((hgoodT l m k n hne).2.1 j hjodd) (not_le.mpr hjgt)
    have hoddZ : ∀ (jj : Fin (r-1)) (l : Λ × ℤ) (m : M),
        (∃ j, Odd (θ j) ∧ 1 < m j) → FVz i jj l m = 0 := by
      intro jj l m ⟨j, hjodd, hjgt⟩
      apply hpoly_zero
      intro k n
      by_contra hne
      exact absurd ((hgoodZ jj l m k n hne).2.1 j hjodd) (not_le.mpr hjgt)
    have hsuppX : ∀ l m, l ∉ lat.2.1.2.1 → FVx i l m = 0 := by
      intro l m hl
      apply hpoly_zero
      intro k n
      by_contra hne
      exact hl ((hgoodX l m k n hne).1)
    have hsuppT : ∀ l m, l ∉ Ct → FVt i l m = 0 := by
      intro l m hl
      apply hpoly_zero
      intro k n
      by_contra hne
      exact hl ((hgoodT l m k n hne).1)
    have hvδ : ∀ d m, cδ i d m ≠ 0 → d = (0 : D) ∧ m = 0 := by
      intro d m hne
      rw [hδapply] at hne
      by_cases h1 : i = i ∧ d = 0 ∧ m = 0
      · exact ⟨h1.2.1, h1.2.2⟩
      · rw [if_neg h1] at hne
        exact absurd hne (by simp)
    have hscalar_zero : ∀ (j : Fin K), j ≠ i →
        ∀ (s : Λ → M → Polynomial ℂ),
        FourierCoefficientReindex (fun d => (coord d).1) (cδ j) s → s = 0 := by
      intro j hji s hsre
      funext l m
      refine fourierCoefficientReindex_eq_zero hsre l m fun d _ => ?_
      rw [hδapply, if_neg (fun h => hji h.1)]
    have hvx'_zero : ∀ j, j ≠ i → vx' j = 0 := by
      intro j hji
      obtain ⟨s, hsre, hsactX, -⟩ := (hscal j).1
      have hs0 : s = 0 := hscalar_zero j hji s hsre
      rw [hs0] at hsactX
      exact hact_zero_left θ (FVx j) (vx' j) hsactX
    have hvt'_zero : ∀ j, j ≠ i → vt' j = 0 := by
      intro j hji
      obtain ⟨s, hsre, -, hsactT⟩ := (hscal j).1
      have hs0 : s = 0 := hscalar_zero j hji s hsre
      rw [hs0] at hsactT
      exact hact_zero_left θ (FVt j) (vt' j) hsactT
    have huz'_zero : ∀ j, j ≠ i → ∀ jj, uz' j jj = 0 := by
      intro j hji jj
      obtain ⟨sz, hszre, hszact⟩ := (hscal j).2
      have hsz0 : sz = 0 := by
        funext l m
        refine fourierCoefficientReindex_eq_zero hszre l m fun d _ => ?_
        rw [hδapply, if_neg (fun h => hji h.1)]
      rw [hsz0] at hszact
      exact hact_zero_left θ (FVz j jj) (uz' j jj) (hszact jj)
    obtain ⟨s, hsre, hsactX, hsactT⟩ := (hscal i).1
    obtain ⟨sz, hszre, hszact⟩ := (hscal i).2
    obtain ⟨hszero, hs00⟩ := hdelta_reindex (fun d => (coord d).1) (0 : D) hcoord0
      (cδ i) s hsre hvδ
    have hs_eq : s = fun l m => if l = 0 ∧ m = 0 then (1 : Polynomial ℂ) else 0 := by
      funext l m
      by_cases h1 : l = 0 ∧ m = 0
      · obtain ⟨rfl, rfl⟩ := h1
        rw [if_pos ⟨rfl, rfl⟩, hs00, hδapply, if_pos ⟨rfl, rfl, rfl⟩]
      · rw [if_neg h1]
        exact hszero l m (not_and_or.mp h1)
    obtain ⟨hszeroZ, hsz00⟩ := hdelta_reindex (fun d => ((coord d).1, (0 : ℤ))) (0 : D)
      (Prod.ext_iff.mpr ⟨hcoord0, rfl⟩) (cδ i) sz hszre hvδ
    have hsz_eq : sz = fun l m => if l = 0 ∧ m = 0 then (1 : Polynomial ℂ) else 0 := by
      funext l m
      by_cases h1 : l = 0 ∧ m = 0
      · obtain ⟨rfl, rfl⟩ := h1
        rw [if_pos ⟨rfl, rfl⟩, hsz00, hδapply, if_pos ⟨rfl, rfl, rfl⟩]
      · rw [if_neg h1]
        exact hszeroZ l m (not_and_or.mp h1)
    have hvx'_i : vx' i = FVx i := by
      rw [hs_eq] at hsactX
      refine hact_unique θ _ _ _ _ hsactX ?_
      convert fourierChamberScalarAction_one θ (FVx i) hoddX using 2 <;>
        funext m <;> split_ifs with h1 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1
    have hvt'_i : vt' i = FVt i := by
      rw [hs_eq] at hsactT
      refine hact_unique θ _ _ _ _ hsactT ?_
      convert fourierChamberScalarAction_one θ (FVt i) hoddT using 2 <;>
        funext m <;> split_ifs with h1 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1
    have huz'_i : ∀ jj, uz' i jj = FVz i jj := by
      intro jj
      rw [hsz_eq] at hszact
      refine hact_unique θ _ _ _ _ (hszact jj) ?_
      convert fourierChamberScalarAction_one θ (FVz i jj) (hoddZ jj) using 2 <;>
        funext m <;> split_ifs with h1 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1
    have hsumX : (fun l m => ∑ j, vx' j l m) = FVx i := by
      funext l m
      refine (Finset.sum_eq_single i (fun j _ hj => ?_)
        (fun h => absurd (Finset.mem_univ i) h)).trans ?_
      · simp [hvx'_zero j hj]
      · rw [hvx'_i]
    have hsumT : (fun l m => ∑ j, vt' j l m) = FVt i := by
      funext l m
      refine (Finset.sum_eq_single i (fun j _ hj => ?_)
        (fun h => absurd (Finset.mem_univ i) h)).trans ?_
      · simp [hvt'_zero j hj]
      · rw [hvt'_i]
    have hsumZ : ∀ jj, (fun l m => ∑ j, uz' j jj l m) = FVz i jj := by
      intro jj
      funext l m
      refine (Finset.sum_eq_single i (fun j _ hj => ?_)
        (fun h => absurd (Finset.mem_univ i) h)).trans ?_
      · simp [huz'_zero j hj jj]
      · rw [huz'_i jj]
    have hsolX : OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1)
        P.source.primary (FVx i) bx := hsumX ▸ hsolX'
    have hsolT : OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1)
        P.blowup.primary (FVt i) bt := hsumT ▸ hsolT'
    have hsolZ : ∀ jj, OrdinaryFourierSolutionValue Z θ ex.2.2
        (fun d => Complex.exp (hScalar r jj.val * ((ex.2.2 d).2 : ℂ)))
        (P.center jj).primary (FVz i jj) (cz jj) := fun jj => hsumZ jj ▸ hsolZ' jj
    have hflat : MasterFourierFlatEquations X I r hr codimension g h θ (deg i)
        (slice RFV) bx bt cz :=
      masterFourierFlatEquations_of_images X I r hr codimension g h θ (deg i)
        (slice RFV) bx bt cz himages
    have hv0' : word 0 0 RFV ∈ G.1 (deg i) := by
      refine (mem_fourierDegreewiseAdicTower_carrier _ _ _).mpr ?_
      refine Submodule.subset_span ⟨0, p i, RFV, ?_, ?_⟩
      · simpa using hinput
      · simp only [zero_smul, sub_self]
        rfl
    with_reducible
    exact ⟨RFV, ⟨word 0 0 RFV, hv0'⟩, bx, bt, cz, hinput, rfl, himages, hflat,
      hsuppX, hsuppT, hsolX, hsolT, hsolZ⟩
  choose R v bx bt cz hR using step1
  have houtZall : ∀ i (j : Fin (r-1)) (l : Λ × ℤ) (m : M), l.1 ∉ QW →
      FVz i j l m = 0 := by
    intro i j l m hl
    apply hpoly_zero
    intro k n
    by_contra hne
    exact hl (((hFVhead i).2.2.2 j).1 l m k n hne).1
  have hlowZall : ∀ i (j : Fin (r-1)) (l : Λ) (m : M),
      ∃ low : ℤ, ∀ kk < low, FVz i j (l, kk) m = 0 := by
    intro i j l m
    with_reducible
    exact frameApprox_exists_low_of_weight_eq (v := FVz i j)
      (wt := fun l => wt l) (B := fun m => m.sum (fun a e => (e : ℤ) * θ a))
      (w := (deg i : ℤ))
      (fun l' kk m k n hkn => (((hFVhead i).2.2.2 j).1 (l', kk) m k n hkn).2.2) l m
  have hoddXall : ∀ i l m, (∃ j, Odd (θ j) ∧ 1 < m j) → FVx i l m = 0 := by
    intro i l m ⟨j, hjodd, hjgt⟩
    apply hpoly_zero
    intro k n
    by_contra hne
    have hgood : ∀ l m k n, ((FVx i l m).coeff k) n ≠ 0 →
        l ∈ lat.2.1.2.1 ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
        (n : ℤ) + 2 * (k : ℤ) + wt l + m.sum (fun j e => (e : ℤ) * θ j) =
          (deg i : ℤ) := (hFVhead i).2.1
    exact absurd ((hgood l m k n hne).2.1 j hjodd) (not_le.mpr hjgt)
  have hoddTall : ∀ i l m, (∃ j, Odd (θ j) ∧ 1 < m j) → FVt i l m = 0 := by
    intro i l m ⟨j, hjodd, hjgt⟩
    apply hpoly_zero
    intro k n
    by_contra hne
    have hgood : ∀ l m k n, ((FVt i l m).coeff k) n ≠ 0 →
        l ∈ Ct ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
        (n : ℤ) + 2 * (k : ℤ) + wt l + m.sum (fun j e => (e : ℤ) * θ j) =
          (deg i : ℤ) := (hFVhead i).2.2.1
    exact absurd ((hgood l m k n hne).2.1 j hjodd) (not_le.mpr hjgt)
  have hoddZall : ∀ i (j : Fin (r-1)) (l : Λ × ℤ) (m : M),
      (∃ a, Odd (θ a) ∧ 1 < m a) → FVz i j l m = 0 := by
    intro i j l m ⟨a, haodd, hagt⟩
    apply hpoly_zero
    intro k n
    by_contra hne
    have hgood : ∀ l m k n, ((FVz i j l m).coeff k) n ≠ 0 →
        l.1 ∈ QW ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
        (n : ℤ) + 2 * (k : ℤ) + (wt l.1 - 2 * l.2) +
          m.sum (fun j e => (e : ℤ) * θ j) = (deg i : ℤ) :=
      ((hFVhead i).2.2.2 j).1
    exact absurd ((hgood l m k n hne).2.1 a haodd) (not_le.mpr hagt)
  have step3T : ∀ i, FourierCoefficientReindex incl (FVt i)
      (projT (deg i) (embed (deg i) (v i))).val := by
    with_reducible
    exact completedFourierProjections_frame_approximation_frame_elements_step3T X I r hr
      codimension g ω h N b one degree hb1 hbdeg P hP maps hmaps K β lifts deg hlifts
      hkir FVx FVt FVz R v bx bt cz hR houtZall hlowZall hoddXall hoddTall hoddZall
  have step3B : ∀ i, FourierCoefficientReindex la (FVx i)
      (projB (deg i) (embed (deg i) (v i))).val := by
    with_reducible
    exact completedFourierProjections_frame_approximation_frame_elements_step3B X I r hr
      codimension g ω h N b one degree hb1 hbdeg P hP maps hmaps K β lifts deg hlifts
      hkir FVx FVt FVz R v bx bt cz hR houtZall hlowZall hoddXall hoddTall hoddZall
  have step3Z : ∀ i (a : Fin (r-1)), FourierCoefficientReindex
      (fun l : Λ × ℤ => (l.1, stride * l.2 + ampPower))
      (fun l m => ((qAmplitude r : ℂ) * qPhase r a.val) • FVz i a l m)
      (projZ a (deg i) (embed (deg i) (v i))).val := by
    with_reducible
    exact completedFourierProjections_frame_approximation_frame_elements_step3Z X I r hr
      codimension g ω h N b one degree hb1 hbdeg P hP maps hmaps K β lifts deg hlifts
      hkir FVx FVt FVz R v bx bt cz hR houtZall hlowZall hoddXall hoddTall hoddZall
  have hgoodZall : ∀ i (j : Fin (r-1)) (l : Λ × ℤ) (m : M) (k n : ℕ),
      ((FVz i j l m).coeff k) n ≠ 0 → l.1 ∈ QW ∧
        (n : ℤ) + 2 * (k : ℤ) + (wt l.1 - 2 * l.2) +
          m.sum (fun a e => (e : ℤ) * θ a) = (deg i : ℤ) := by
    intro i j l m k n hkn
    have h := ((hFVhead i).2.2.2 j).1 l m k n hkn
    exact ⟨h.1, h.2.2⟩
  with_reducible
  exact ⟨FVx, FVt, FVz, R, v, bx, bt, cz, fun i => ⟨(hFVhead i).1, hR i⟩, step3T, step3B,
    step3Z, hgoodZall, hFVall⟩

end HodgeAtoms
