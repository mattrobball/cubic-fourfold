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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation_iterate
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.reindex
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation.word_expansion
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation.frame_elements
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation.reindex_support
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_target
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.sums.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective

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
/-- The rest of the word part of the frame approximation: from the generation
package and the per-word expansions, modulo every step of the source filtration
each source element has its three projections expanded in the projections of
fixed frame lifts, with the same chamber scalars. -/
theorem completedFourierProjections_frame_approximation_word_rest (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
          ∀ (w : ℤ) (yy : G.1 w) (k : ℕ)
            (cgen : ℕ → ℕ → Fin K → D → M → Polynomial ℂ)
            (p' : ℕ → ℕ → D → M → ((Fin N × ℕ) →₀ Polynomial ℂ)) (R' : ℕ → ℕ → rat)
            (hweightgen : ∀ (i j : ℕ) (t : Fin K),
              FourierChamberScalarWeight Set.univ (fun d => wt ((coord d).1)) θ
                (w - wt (i • Sgen + j • qgen) - deg t) (cgen i j t))
            (hgen : ∀ (i j : ℕ),
              input (w - wt (i • Sgen + j • qgen)) (p' i j) (R' i j) ∧
              ∀ (d : D) (m : M) (a : Fin N) (n : ℕ), (p' i j d m) (a, n) =
                ∑ t : Fin K, Polynomial.C ((cgen i j t d m).coeff n) * b.repr (lifts t) a)
            (vf : ∀ i, G.1 (deg i))
            (hvsum : (∑ n ∈ Finset.range k, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
              word (q.2 • y) ((q.1 : ℤ) - q.2) (R' q.1 q.2)) ∈ G.1 w)
            (hdiff : yy - ⟨∑ n ∈ Finset.range k, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
              word (q.2 • y) ((q.1 : ℤ) - q.2) (R' q.1 q.2), hvsum⟩ ∈ G.2.1 w k)
  (hword : ∀ u : Σ (_ : ℕ), ℕ × ℕ, ∃ (cT cLa : Fin K → (Λ × ℤ) → M → Polynomial ℂ),
      (∀ t, FourierCoefficientReindex
          (fun d => incl ((coord d).1 + (u.2.1 • Sgen + u.2.2 • qgen))) (cgen u.2.1 u.2.2 t)
          (cT t) ∧
        FourierCoefficientReindex
          (fun d => la ((coord d).1 + (u.2.1 • Sgen + u.2.2 • qgen))) (cgen u.2.1 u.2.2 t)
          (cLa t)) ∧
      ∃ hv : word (u.2.2 • y) ((u.2.1 : ℤ) - u.2.2) (R' u.2.1 u.2.2) ∈ G.1 w,
        (∃ value : Fin K → (Λ × ℤ) → M →
            Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ),
          (∀ t, FourierChamberScalarAction θ (cT t)
            (projT (deg t) (embed (deg t) (vf t))).val (value t)) ∧
          (projT w (embed w ⟨word (u.2.2 • y) ((u.2.1 : ℤ) - u.2.2) (R' u.2.1 u.2.2),
            hv⟩)).val = ∑ t, value t) ∧
        (∃ value : Fin K → (Λ × ℤ) → M →
            Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ),
          (∀ t, FourierChamberScalarAction θ (cLa t)
            (projB (deg t) (embed (deg t) (vf t))).val (value t)) ∧
          (projB w (embed w ⟨word (u.2.2 • y) ((u.2.1 : ℤ) - u.2.2) (R' u.2.1 u.2.2),
            hv⟩)).val = ∑ t, value t) ∧
        ∀ a, ∃ value : Fin K → (Λ × ℤ) → M →
            Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
          (∀ t, FourierChamberScalarAction θ (cLa t)
            (projZ a (deg t) (embed (deg t) (vf t))).val (value t)) ∧
          (projZ a w (embed w ⟨word (u.2.2 • y) ((u.2.1 : ℤ) - u.2.2) (R' u.2.1 u.2.2),
            hv⟩)).val = ∑ t, value t),
          ∃ y' : G.1 w, yy - y' ∈ G.2.1 w k ∧
              ∃ c : Fin K → Λ → M → Polynomial ℂ,
                (∀ i, FourierChamberScalarWeight Ct wt θ (w - deg i) (c i)) ∧
                ∃ (cT cLa : Fin K → (Λ × ℤ) → M → Polynomial ℂ),
                  (∀ i, FourierCoefficientReindex incl (c i) (cT i) ∧
                    FourierCoefficientReindex la (c i) (cLa i)) ∧
                  (∃ value : Fin K → (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ),
                    (∀ i, FourierChamberScalarAction θ (cT i) (projT (deg i) (embed (deg i) (vf i))).val (value i)) ∧
                    (projT w (embed w y')).val = ∑ i, value i) ∧
                  (∃ value : Fin K → (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ),
                    (∀ i, FourierChamberScalarAction θ (cLa i) (projB (deg i) (embed (deg i) (vf i))).val (value i)) ∧
                    (projB w (embed w y')).val = ∑ i, value i) ∧
                  ∀ a, ∃ value : Fin K → (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
                    (∀ i, FourierChamberScalarAction θ (cLa i) (projZ a (deg i) (embed (deg i) (vf i))).val (value i)) ∧
                    (projZ a w (embed w y')).val = ∑ i, value i : Prop) := by
  intro F A H J bulk Λ L D lat QW Ct wt coord x y Sgen qgen s stride ampPower sub
    incl la Xt Z ex M pos rat V word slice chamber laurent chamberDegree lauDegree
    low b one degree hb1 hbdeg P hP θ input G tower embed XT XB ZB maps projT
    projB projZ hmaps K β lifts deg hlifts hkir p w yy k cgen p' R' hweightgen hgen vf hvsum
    hdiff hword
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  have hincl_inj : Function.Injective incl := fun a b hab => congrArg Prod.fst hab
  have hlat_inj : Function.Injective lat.1.2.1 :=
    blowupCurveCoordinate_injective (K := ℂ) ℂ X.over I r hr codimension _ g
  have hcoord_inj : Function.Injective (fun d : D => (coord d).1) := by
    intro d1 d2 h
    apply Subtype.ext
    apply (masterBlowupCurveEquiv X.over I).injective
    apply hlat_inj
    exact h
  have hgen_lattice := equivariantCurveLattice_chamber_generators ℂ X.over I r hr codimension _ g
  have hQWCt : ∀ q ∈ QW, q ∈ Ct := by
    intro q hq
    show q ∈ (equivariantCurveLattice ℂ X.over I r hr codimension
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).2.1.2.2
    rw [(equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g).2]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left hq)
  choose cT_of cLa_of hchar_of hv_of hB_of hX_of hZ_of using hword
  have hmove : ∀ (u : Σ (_ : ℕ), ℕ × ℕ) (t : Fin K), ∃ s : Λ → M → Polynomial ℂ,
      FourierCoefficientReindex (fun d => (coord d).1 + (u.2.1 • Sgen + u.2.2 • qgen))
        (cgen u.2.1 u.2.2 t) s := by
    intro u t
    exact fourierCoefficientReindex_exists_of_injective
      (Function.Injective.comp (fun a b hab => add_right_cancel hab) hcoord_inj) _
  choose cmove_of hmove_of using hmove
  set sσ : Finset (Σ (_ : ℕ), ℕ × ℕ) :=
    (Finset.range k).sigma (fun n => Finset.HasAntidiagonal.antidiagonal n) with hsσ
  have hreT : ∀ t, FourierCoefficientReindex incl
      (∑ u ∈ sσ, cmove_of u t) (∑ u ∈ sσ, cT_of u t) := by
    intro t
    refine fourierCoefficientReindex_sum incl sσ _ _ fun u _ => ?_
    obtain ⟨o, ho⟩ := fourierCoefficientReindex_exists_of_injective hincl_inj (cmove_of u t)
    have hcomp := fourierCoefficientReindex_comp_of_injective
      (fun d => (coord d).1 + (u.2.1 • Sgen + u.2.2 • qgen)) incl hincl_inj
      (cgen u.2.1 u.2.2 t) (cmove_of u t) o (hmove_of u t) ho
    have heq : o = cT_of u t :=
      frameApprox_reindex_unique_of_injective
        (hincl_inj.comp (Function.Injective.comp (fun a b hab => add_right_cancel hab) hcoord_inj))
        hcomp (hchar_of u t).1
    rwa [← heq]
  have hreLa : ∀ t, FourierCoefficientReindex la
      (∑ u ∈ sσ, cmove_of u t) (∑ u ∈ sσ, cLa_of u t) := by
    intro t
    refine fourierCoefficientReindex_sum la sσ _ _ fun u _ => ?_
    have hla_inj : Function.Injective la := by
      have hstride_all := frameApprox_stride_eq (r := (r : ℤ)) (by exact_mod_cast hr)
      exact blowupSubstitution_pair_injective s hstride_all.2.2.2.2
    obtain ⟨o, ho⟩ := fourierCoefficientReindex_exists_of_injective hla_inj (cmove_of u t)
    have hcomp := fourierCoefficientReindex_comp_of_injective
      (fun d => (coord d).1 + (u.2.1 • Sgen + u.2.2 • qgen)) la hla_inj
      (cgen u.2.1 u.2.2 t) (cmove_of u t) o (hmove_of u t) ho
    have heq : o = cLa_of u t :=
      frameApprox_reindex_unique_of_injective
        (hla_inj.comp (Function.Injective.comp (fun a b hab => add_right_cancel hab) hcoord_inj))
        hcomp (hchar_of u t).2
    rwa [← heq]
  have hweightc : ∀ t, FourierChamberScalarWeight Ct wt θ (w - deg t)
      (∑ u ∈ sσ, cmove_of u t) := by
    intro t
    rw [fourierChamberScalarWeight_iff]
    refine ⟨?_, ?_⟩
    · intro l m hl
      show (∑ u ∈ sσ, cmove_of u t) l m = 0
      simp only [Finset.sum_apply]
      refine Finset.sum_eq_zero fun u hu => ?_
      by_contra hne
      obtain ⟨d, hd, hcd⟩ := frameApprox_exists_of_reindex_ne_zero (hmove_of u t) hne
      have hlCt : l ∈ Ct := by
        rw [← hd]
        have hSgen : (u.2.1 • Sgen) ∈ Ct :=
          AddSubmonoid.nsmul_mem Ct hgen_lattice.2.2.1 u.2.1
        have hqgen : (u.2.2 • qgen) ∈ Ct :=
          AddSubmonoid.nsmul_mem Ct hgen_lattice.2.2.2 u.2.2
        exact add_mem (hQWCt (coord d).1 (coord d).2) (add_mem hSgen hqgen)
      rcases hl with hl | hl
      · exact hl hlCt
      · obtain ⟨j', hjodd, hjgt⟩ := hl
        exact absurd (((fourierChamberScalarWeight_iff _ _ _ _ _).mp (hweightgen u.2.1 u.2.2 t)).1 d m (Or.inr ⟨j', hjodd, hjgt⟩) ▸ hcd)
          (by simp)
    · intro l m k hk
      have hex : ∃ u ∈ sσ, ((cmove_of u t l m).coeff k) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        apply hk
        rw [Finset.sum_apply, Finset.sum_apply, Polynomial.finsetSum_coeff]
        exact Finset.sum_eq_zero fun u hu => hcon u hu
      obtain ⟨u, hu, hku⟩ := hex
      have hne : cmove_of u t l m ≠ 0 := by
        by_contra h0
        exact hku (by simp [h0])
      obtain ⟨d, hd, hcd⟩ := frameApprox_exists_of_reindex_ne_zero (hmove_of u t) hne
      have hcoordδ_inj : Function.Injective
          (fun d => (coord d).1 + (u.2.1 • Sgen + u.2.2 • qgen)) :=
        Function.Injective.comp (fun a b hab => add_right_cancel hab) hcoord_inj
      have hcoeff : (cmove_of u t l m).coeff k = (cgen u.2.1 u.2.2 t d m).coeff k := by
        rw [← hd]
        exact congrArg (fun u => (u.coeff k))
          (fourierCoefficientReindex_apply_of_injective (hmove_of u t) hcoordδ_inj d m)
      rw [hcoeff] at hku
      have hw : wt ((coord d).1) + m.sum (fun a e => (e : ℤ) * θ a) + 2 * (k : ℤ) =
          w - lat.1.2.2.2 (u.2.1 • Sgen + u.2.2 • qgen) - (deg t : ℤ) :=
        ((fourierChamberScalarWeight_iff _ _ _ _ _).mp (hweightgen u.2.1 u.2.2 t)).2 d m k hku
      have hwtl : wt l = wt ((coord d).1) + wt (u.2.1 • Sgen + u.2.2 • qgen) := by
        rw [← hd, map_add]
      rw [hwtl]
      have hwtδ : wt (u.2.1 • Sgen + u.2.2 • qgen) =
          lat.1.2.2.2 (u.2.1 • Sgen + u.2.2 • qgen) := rfl
      rw [hwtδ]
      omega
  obtain ⟨valueT, hactTsum, hsumT⟩ := fourierFrameTarget_sum θ sσ (fun u t => cT_of u t)
    (fun t => (projT (deg t) (embed (deg t) (vf t))).val)
    (fun u => (projT w (embed w ⟨word (u.2.2 • y) ((u.2.1 : ℤ) - u.2.2)
      (R' u.2.1 u.2.2), hv_of u⟩)).val)
    (fun u _ => hB_of u)
  obtain ⟨valueX, hactXsum, hsumX⟩ := fourierFrameTarget_sum θ sσ (fun u t => cLa_of u t)
    (fun t => (projB (deg t) (embed (deg t) (vf t))).val)
    (fun u => (projB w (embed w ⟨word (u.2.2 • y) ((u.2.1 : ℤ) - u.2.2)
      (R' u.2.1 u.2.2), hv_of u⟩)).val)
    (fun u _ => hX_of u)
  have hZsum : ∀ a, ∃ value : Fin K → (Λ × ℤ) → M →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
      (∀ t, FourierChamberScalarAction θ (∑ u ∈ sσ, cLa_of u t)
        (projZ a (deg t) (embed (deg t) (vf t))).val (value t)) ∧
      (∑ u ∈ sσ, (projZ a w (embed w ⟨word (u.2.2 • y) ((u.2.1 : ℤ) - u.2.2)
        (R' u.2.1 u.2.2), hv_of u⟩)).val) = ∑ t, value t :=
    fun a => fourierFrameTarget_sum θ sσ (fun u t => cLa_of u t)
      (fun t => (projZ a (deg t) (embed (deg t) (vf t))).val)
      (fun u => (projZ a w (embed w ⟨word (u.2.2 • y) ((u.2.1 : ℤ) - u.2.2)
        (R' u.2.1 u.2.2), hv_of u⟩)).val)
      (fun u _ => hZ_of u a)
  have h1 : (⟨_, hvsum⟩ : G.1 w) =
      ∑ u ∈ sσ, ⟨word (u.2.2 • y) ((u.2.1 : ℤ) - u.2.2) (R' u.2.1 u.2.2), hv_of u⟩ := by
    apply Subtype.ext
    show (∑ n ∈ Finset.range k, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
        word (q.2 • y) ((q.1 : ℤ) - q.2) (R' q.1 q.2)) = _
    rw [hsσ, Finset.sum_sigma']
    simp [Submodule.coe_sum]
  have hgenT : (projT w (embed w ⟨_, hvsum⟩)).val =
      ∑ u ∈ sσ, (projT w (embed w ⟨word (u.2.2 • y) ((u.2.1 : ℤ) - u.2.2)
        (R' u.2.1 u.2.2), hv_of u⟩)).val := by
    rw [h1, map_sum (embed w), map_sum (projT w)]
    simp only [Submodule.coe_sum]
  have hgenB : (projB w (embed w ⟨_, hvsum⟩)).val =
      ∑ u ∈ sσ, (projB w (embed w ⟨word (u.2.2 • y) ((u.2.1 : ℤ) - u.2.2)
        (R' u.2.1 u.2.2), hv_of u⟩)).val := by
    rw [h1, map_sum (embed w), map_sum (projB w)]
    simp only [Submodule.coe_sum]
  have hgenZ : ∀ a, (projZ a w (embed w ⟨_, hvsum⟩)).val =
      ∑ u ∈ sσ, (projZ a w (embed w ⟨word (u.2.2 • y) ((u.2.1 : ℤ) - u.2.2)
        (R' u.2.1 u.2.2), hv_of u⟩)).val := by
    intro a
    rw [h1, map_sum (embed w), map_sum (projZ a w)]
    simp only [Submodule.coe_sum]
  refine ⟨⟨_, hvsum⟩, hdiff, fun t => ∑ u ∈ sσ, cmove_of u t, hweightc,
    fun t => ∑ u ∈ sσ, cT_of u t, fun t => ∑ u ∈ sσ, cLa_of u t,
    fun i => ⟨hreT i, hreLa i⟩, ⟨valueT, hactTsum, ?_⟩, ⟨valueX, hactXsum, ?_⟩, ?_⟩
  · rw [hgenT, hsumT]
  · rw [hgenB, hsumX]
  · intro a
    obtain ⟨valueZ, hactZ, hsumZ⟩ := hZsum a
    exact ⟨valueZ, hactZ, by rw [hgenZ a, hsumZ]⟩


end HodgeAtoms
