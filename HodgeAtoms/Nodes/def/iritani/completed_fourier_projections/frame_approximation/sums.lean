module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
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
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.reindex

import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_target
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation.word_values
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.determined
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation.reindex_support
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.sums.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.linear
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations.of_images
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear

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

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials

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
/-- The frame-values sums for one word input: scalar families, support, vanishing
and low-degree properties of the summed frame values, images and solutions. -/
theorem completedFourierProjections_frame_approximation_word_expansion_sums
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
      ∀ (FVx : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
        (FVt : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
        (FVz : Fin K → Fin (r-1) → (Λ × ℤ) → M →
          Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
        (vf : ∀ i, G.1 (deg i)),
        (∀ i, FourierCoefficientReindex incl (FVt i)
          (projT (deg i) (embed (deg i) (vf i))).val) →
        (∀ i, FourierCoefficientReindex la (FVx i)
          (projB (deg i) (embed (deg i) (vf i))).val) →
        (∀ i (a : Fin (r-1)), FourierCoefficientReindex
          (fun l : Λ × ℤ => (l.1, stride * l.2 + ampPower))
          (fun l m => ((qAmplitude r : ℂ) * qPhase r a.val) • FVz i a l m)
          (projZ a (deg i) (embed (deg i) (vf i))).val) →
        (∀ i, (∀ l m, l ∉ lat.2.1.2.1 → FVx i l m = 0) ∧
          (∀ l m, l ∉ Ct → FVt i l m = 0)) →
        (∀ i (j : Fin (r-1)) (l : Λ × ℤ) (m : M) (k n : ℕ),
          ((FVz i j l m).coeff k) n ≠ 0 → l.1 ∈ QW ∧
            (n : ℤ) + 2 * (k : ℤ) + (wt l.1 - 2 * l.2) +
              m.sum (fun a e => (e : ℤ) * θ a) = (deg i : ℤ)) →
        (∀ (w : ℤ) (c : Fin K → D → M → Polynomial ℂ),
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
                ∀ j, FourierChamberScalarAction θ scalar (FVz t j) (uz' t j)) →
      ∀ (w : ℤ) (c : Fin K → D → M → Polynomial ℂ),
        (∀ t, FourierChamberScalarWeight Set.univ (fun d => wt ((coord d).1)) θ
          (w - deg t) (c t)) →
        ∀ (p : pos) (R : rat), input w p R →
          (∀ (d : D) (m : M) (a : Fin N) (n : ℕ), p d m (a, n) =
            ∑ t : Fin K, Polynomial.C ((c t d m).coeff n) * b.repr (lifts t) a) →
          ∃ (s : Fin K → Λ → M → Polynomial ℂ)
            (sz : Fin K → (Λ × ℤ) → M → Polynomial ℂ)
            (vx' : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
            (vt' : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
            (uz' : Fin K → Fin (r - 1) → (Λ × ℤ) → M →
              Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
            (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
            (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
            (cz : Fin (r - 1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
            (∀ t, FourierCoefficientReindex (fun d => (coord d).1) (c t) (s t) ∧
              FourierChamberScalarAction θ (s t) (FVx t) (vx' t) ∧
              FourierChamberScalarAction θ (s t) (FVt t) (vt' t)) ∧
            (∀ t, FourierCoefficientReindex (fun d : D => ((coord d).1, (0 : ℤ))) (c t) (sz t) ∧
              ∀ j, FourierChamberScalarAction θ (sz t) (FVz t j) (uz' t j)) ∧
            MasterFourierImages X I r hr codimension g M (slice R) bx bt cz ∧
            OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary
              (fun l m => ∑ t, vx' t l m) bx ∧
            OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary
              (fun l m => ∑ t, vt' t l m) bt ∧
            (∀ j, OrdinaryFourierSolutionValue Z θ ex.2.2
              (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
              (P.center j).primary (fun l m => ∑ t, uz' t j l m) (cz j)) ∧
            (∀ l m, l ∉ lat.2.1.2.1 → (fun l m => ∑ t, vx' t l m) l m = 0) ∧
            (∀ l m, l ∉ Ct → (fun l m => ∑ t, vt' t l m) l m = 0) ∧
            (∀ (a : Fin (r - 1)) (l : Λ × ℤ) (m : M), l.1 ∉ QW →
              (fun l m => ∑ t, uz' t a l m) l m = 0) ∧
            (∀ (a : Fin (r - 1)) (l : Λ) (m : M),
              ∃ low : ℤ, ∀ kk < low, (fun l m => ∑ t, uz' t a l m) (l, kk) m = 0) ∧
            (∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) → (fun l m => ∑ t, vx' t l m) l m = 0) ∧
            (∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) → (fun l m => ∑ t, vt' t l m) l m = 0) ∧
            (∀ (a : Fin (r - 1)) (l : Λ × ℤ) (m : M),
              (∃ j, Odd (θ j) ∧ 1 < m j) → (fun l m => ∑ t, uz' t a l m) l m = 0) : Prop) := by
  intro F A H J bulk Λ L D lat QW Ct wt coord x y Sgen qgen s stride ampPower sub
    incl la Xt Z ex M pos rat V word slice chamber laurent chamberDegree lauDegree
    low b one degree hb1 hbdeg P hP θ input G tower embed XT XB ZB maps projT
    projB projZ hmaps K β lifts deg hlifts hkir FVx FVt FVz vf hrepT hrepB hrepZ
    hsuppFV hgoodZFz hFVall w c hweight p R hinput hpcoeff
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  have hstride_all := frameApprox_stride_eq (r := (r : ℤ)) (by exact_mod_cast hr)
  have hstride_ne : stride ≠ 0 := hstride_all.2.1
  have hstride_ge : 1 ≤ stride := hstride_all.2.2.1
  have hs0 : ((s : ℕ) : ℤ) ≠ 0 := hstride_all.2.2.2.2
  have hla_inj : Function.Injective la := blowupSubstitution_pair_injective s hs0
  have hincl_inj : Function.Injective incl := fun a b hab => congrArg Prod.fst hab
  have hlat_inj : Function.Injective lat.1.2.1 :=
    blowupCurveCoordinate_injective (K := ℂ) ℂ X.over I r hr codimension _ g
  have hcoord_inj : Function.Injective (fun d : D => (coord d).1) := by
    intro d1 d2 h
    apply Subtype.ext
    apply (masterBlowupCurveEquiv X.over I).injective
    apply hlat_inj
    exact h
  have hcoord2 : ∀ d : D, ((coord d).1).2 2 = 0 := by
    intro d
    have hhom : lat.1.2.1 =
        (coordinatesAndCurveMonomials ℂ X.over I r hr codimension _ g).2.1 := rfl
    have h := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.coordinatesAndCurveMonomials_apply ℂ X.over I r hr codimension _ g
      (masterBlowupCurveEquiv X.over I d.val)
    show (lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)).2 2 = 0
    rw [hhom]
    exact congrFun (congrArg Prod.snd h) 2
  have hcones := equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g
  have hcones1 : lat.2.1.2.1 = QW ⊔ AddSubmonoid.closure {((0, ![1, 0, -1]) : Λ)} ⊔
      AddSubmonoid.closure {((0, ![0, -1, 1]) : Λ)} := hcones.1
  have hcones2 : Ct = QW ⊔ AddSubmonoid.closure {((0, ![0, 1, -1]) : Λ)} ⊔
      AddSubmonoid.closure {((0, ![0, 0, 1]) : Λ)} := hcones.2
  have hQWCX : ∀ q ∈ QW, q ∈ lat.2.1.2.1 := by
    intro q hq
    rw [hcones1]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left hq)
  have hQWCt : ∀ q ∈ QW, q ∈ Ct := by
    intro q hq
    rw [hcones2]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left hq)
  obtain ⟨pFV, RFV, bx, bt, cz, vx', vt', uz', hpFV, hinputFV, himagesFV, hsolX',
    hsolT', hsolZ', hscal⟩ := hFVall w c hweight
  have hp_eq : pFV = p := by
    funext d m
    apply Finsupp.ext
    rintro ⟨a, n⟩
    exact (hpFV d m a n).trans (hpcoeff d m a n).symm
  have hinputR : input w p RFV := hp_eq ▸ hinputFV
  have hR_eq : RFV = R :=
    masterFourierHomogeneousInput_determined X I r hr codimension g ω N
      b degree w w p RFV R hinputR hinput
  subst hR_eq
  choose s hs using fun t => (hscal t).1
  choose sz hsz using fun t => (hscal t).2
  have hpoly_zero : ∀ x : Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
      (∀ k n, ((x.coeff k) n) = 0) → x = 0 := by
    intro x hx
    apply Polynomial.ext_iff.mpr
    intro k
    exact DFinsupp.ext_iff.mpr fun n => by simp [hx k n]
  have hsuppXsum : ∀ l m, l ∉ lat.2.1.2.1 → (fun l m => ∑ t, vx' t l m) l m = 0 := by
    intro l m hl
    show (∑ t, vx' t l m) = 0
    refine Finset.sum_eq_zero fun t _ => ?_
    refine frameApprox_action_eq_zero_of_notMem (allowed := ↑(lat.2.1.2.1))
      (fun a b ha hb => add_mem ha hb) (hs t).2.1 ?_ ?_ hl
    · intro a m' ha
      by_contra hne
      obtain ⟨d, hd, -⟩ := frameApprox_exists_of_reindex_ne_zero (hs t).1 hne
      exact ha (by rw [← hd]; exact hQWCX (coord d).1 (coord d).2)
    · intro l' m' hl'
      exact (hsuppFV t).1 l' m' hl'
  have hsuppTsum : ∀ l m, l ∉ Ct → (fun l m => ∑ t, vt' t l m) l m = 0 := by
    intro l m hl
    show (∑ t, vt' t l m) = 0
    refine Finset.sum_eq_zero fun t _ => ?_
    refine frameApprox_action_eq_zero_of_notMem (allowed := ↑Ct)
      (fun a b ha hb => add_mem ha hb) (hs t).2.2 ?_ ?_ hl
    · intro a m' ha
      by_contra hne
      obtain ⟨d, hd, -⟩ := frameApprox_exists_of_reindex_ne_zero (hs t).1 hne
      exact ha (by rw [← hd]; exact hQWCt (coord d).1 (coord d).2)
    · intro l' m' hl'
      exact (hsuppFV t).2 l' m' hl'
  have houtZsum : ∀ (a : Fin (r - 1)) (l : Λ × ℤ) (m : M), l.1 ∉ QW →
      (fun l m => ∑ t, uz' t a l m) l m = 0 := by
    intro a l m hl
    show (∑ t, uz' t a l m) = 0
    refine Finset.sum_eq_zero fun t _ => ?_
    have hvz : ∀ (p : Λ × ℤ) (m' : M), p.1 ∉ QW → FVz t a p m' = 0 := by
      intro p m' hp
      apply hpoly_zero
      intro k n
      by_contra hne
      exact hp (hgoodZFz t a p m' k n hne).1
    refine frameApprox_action_eq_zero_of_notMem (allowed := {p : Λ × ℤ | p.1 ∈ QW})
      (fun a' b' ha' hb' => add_mem (show a'.1 ∈ QW from ha') (show b'.1 ∈ QW from hb')) ((hsz t).2 a) ?_ ?_ hl
    · intro p m' hp
      by_contra hne
      obtain ⟨d, hd, -⟩ := frameApprox_exists_of_reindex_ne_zero (hsz t).1 hne
      exact hp (by show p.1 ∈ QW; rw [← congrArg Prod.fst hd]; exact (coord d).2)
    · intro p m' hp
      exact hvz p m' hp
  have hlowZsum : ∀ (a : Fin (r - 1)) (l : Λ) (m : M),
      ∃ low : ℤ, ∀ kk < low, (fun l m => ∑ t, uz' t a l m) (l, kk) m = 0 := by
    have hlow_t : ∀ (t : Fin K) (a : Fin (r - 1)) (l : Λ) (m : M),
        ∃ low : ℤ, ∀ kk < low, uz' t a (l, kk) m = 0 := by
      intro t a l m
      have he_sz : Function.Injective (fun d : D => ((coord d).1, (0 : ℤ))) := by
        intro d1 d2 hd
        apply hcoord_inj
        exact congrArg Prod.fst hd
      refine frameApprox_action_exists_low_centre (wt := fun l => wt l)
        (Wc := w - deg t) (Wv := (deg t : ℤ))
        (AddMonoidHom.map_add wt) ((hsz t).2 a) ?_ ?_ ?_ l m
      · intro p m' k hk
        have hne : sz t p m' ≠ 0 := by
          by_contra h0
          exact hk (by simp [h0])
        obtain ⟨d, hd, -⟩ := frameApprox_exists_of_reindex_ne_zero (hsz t).1 hne
        have hcoeff : (sz t p m').coeff k = (c t d m').coeff k := by
          rw [← hd]
          exact congrArg (fun u => (u.coeff k))
            (fourierCoefficientReindex_apply_of_injective (hsz t).1 he_sz d m')
        rw [hcoeff] at hk
        have hw := ((fourierChamberScalarWeight_iff Set.univ
          (fun d => wt ((coord d).1)) θ (w - (deg t : ℤ)) (c t)).mp (hweight t)).2 d m' k hk
        have hp1 : (coord d).1 = p.1 := congrArg Prod.fst hd
        rw [hp1] at hw
        exact hw
      · intro p m' hne
        obtain ⟨d, hd, -⟩ := frameApprox_exists_of_reindex_ne_zero (hsz t).1 hne
        exact (congrArg Prod.snd hd).symm
      · intro p m' k n hkn
        exact (hgoodZFz t a p m' k n hkn).2
    have hlow_sum : ∀ (s' : Finset (Fin K)) (a : Fin (r - 1)) (l : Λ) (m : M),
        ∃ low : ℤ, ∀ kk < low, (∑ t ∈ s', uz' t a (l, kk) m) = 0 := by
      intro s'
      induction s' using Finset.induction with
      | empty => intro a l m; exact ⟨0, fun kk _ => by simp⟩
      | @insert t s' ht ih =>
        intro a l m
        obtain ⟨low1, hl1⟩ := hlow_t t a l m
        obtain ⟨low2, hl2⟩ := ih a l m
        refine ⟨min low1 low2, fun kk hk => ?_⟩
        rw [Finset.sum_insert ht, hl1 kk (lt_of_lt_of_le hk (min_le_left _ _)),
          hl2 kk (lt_of_lt_of_le hk (min_le_right _ _)), add_zero]
    intro a l m
    obtain ⟨low, hlow⟩ := hlow_sum Finset.univ a l m
    exact ⟨low, fun kk hk => hlow kk hk⟩
  have hoddXsum : ∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) →
      (fun l m => ∑ t, vx' t l m) l m = 0 := by
    intro l m hm
    show (∑ t, vx' t l m) = 0
    exact Finset.sum_eq_zero fun t _ => frameApprox_action_eq_zero_of_odd (hs t).2.1 hm
  have hoddTsum : ∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) →
      (fun l m => ∑ t, vt' t l m) l m = 0 := by
    intro l m hm
    show (∑ t, vt' t l m) = 0
    exact Finset.sum_eq_zero fun t _ => frameApprox_action_eq_zero_of_odd (hs t).2.2 hm
  have hoddZsum : ∀ (a : Fin (r - 1)) (l : Λ × ℤ) (m : M),
      (∃ j, Odd (θ j) ∧ 1 < m j) → (fun l m => ∑ t, uz' t a l m) l m = 0 := by
    intro a l m hm
    show (∑ t, uz' t a l m) = 0
    exact Finset.sum_eq_zero fun t _ =>
      frameApprox_action_eq_zero_of_odd ((hsz t).2 a) hm
  exact ⟨s, sz, vx', vt', uz', bx, bt, cz, hs, hsz, himagesFV, hsolX', hsolT', hsolZ',
    hsuppXsum, hsuppTsum, houtZsum, hlowZsum, hoddXsum, hoddTsum, hoddZsum⟩

end HodgeAtoms
