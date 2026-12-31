module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.center_map
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.shift
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.cutoff_bound
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.lim_extension
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.energy_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight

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
/-- The Fourier solution values at a center point extend to the completed source filtration, with the
energy cutoffs. -/
@[blueprint "master_fourier_source_filtration_center_extension"]
theorem masterFourierSourceFiltration_exists_center_extension (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) :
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
    let M := J →₀ ℕ
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let L := masterOrdinaryCoordinateSubgroup N₁[X.over]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let CX := lat.2.1.2.1
    let Ct := lat.2.1.2.2
    let wt := lat.1.2.2.2
    let coord (d : D) : QW :=
      ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
        ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    let y : L := ⟨(0, ![0,1,0]), rfl⟩
    let Sgen : Λ := (0, ![0,0,1])
    let qgen : Λ := (0, ![0,1,-1])
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let stride : ℤ := (s : ℤ) / ((r : ℤ)-1)
    let ampPower : ℤ := ((r : ℤ) * s) / (2 * ((r : ℤ)-1))
    let sub := blowupSubstitutionCoordinates N₁[X.over] s
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let pos := D → M → ((Fin N × ℕ) →₀ A)
    let rat := M → localizedRationalGiventalSpace X.over I r hr codimension g ω
    let word : L → ℤ → rat → L → M → LocalizedBorelLoopCohomology F ℂ :=
      @masterShiftedFourierWord X I _ _ r hr codimension g ω M
    let slice (R : rat) (d : D) (m : M) : LocalizedBorelLoopCohomology F ℂ :=
      (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff (coord d)
    exact ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      let input : ℤ → pos → rat → Prop :=
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
      let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
      let tower (w : ℤ) : TauCeti.ModuleTower ℂ :=
        TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
      let embed (w : ℤ) : (G.1 w) →ₗ[ℂ] (tower w).lim :=
        TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g θ),
      GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
      ∀ a : Fin (r-1),
      let lauDegree (l : Λ × ℤ) : ℤ := wt l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
      let good (w : ℤ) (R : rat)
          (cz : (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
          (uz : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)) : Prop :=
        (∃ (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
          (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
          (cz' : Fin (r-1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
          cz' a = cz ∧ MasterFourierImages X I r hr codimension g M (slice R) bx bt cz') ∧
        OrdinaryFourierSolutionValue Z θ ex.2.2
          (fun d => Complex.exp (hScalar r a.val * ((ex.2.2 d).2 : ℂ))) (P.center a).primary uz cz ∧
        (∀ (l : Λ × ℤ) (m : M), (l.1 ∉ QW ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → uz l m = 0) ∧
        (∀ (l : Λ) (m : M), ∃ low : ℤ, ∀ k < low, uz (l,k) m = 0) ∧
        ∀ (l : Λ × ℤ) (m : M) (k n : ℕ), ((uz l m).coeff k) n ≠ 0 →
          wt l.1 - 2 * l.2 + m.sum (fun j e => (e : ℤ) * θ j) + 2 * (k : ℤ) + n = w
        ∃ Φ : ∀ w : ℤ, (tower w).lim →ₗ[ℂ] (fourierTargetPositivePiece (ComplexPoint Z.over) Λ J
            (fun l => l.1 ∈ QW) lauDegree θ (w - r)),
          (∀ (w : ℤ) (p : pos) (R : rat)
            (cz : (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
            (uz : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
            input w p R → good w R cz uz → ∀ i j : ℕ,
              ∃ hv : word (j • y) ((i : ℤ) - j) R ∈ G.1 (w + wt (i • Sgen + j • qgen)),
                FourierCoefficientReindex (fun l : Λ × ℤ =>
                    ((l.1 + sub.1 (i • Sgen + j • qgen),
                      stride * l.2 + ampPower + sub.2 (i • Sgen + j • qgen)) : Λ × ℤ))
                  (fun l m => ((qAmplitude r : ℂ) * qPhase r a.val) • uz l m)
                  (Φ (w + wt (i • Sgen + j • qgen)) (embed (w + wt (i • Sgen + j • qgen)) ⟨word (j • y) ((i : ℤ) - j) R, hv⟩)).val) ∧
          (∀ (ωcut : AmpleRealDivisorClass (W[X.over,I]).left) (w : ℤ) (cut : ℕ), ∃ k : ℕ, ∀ v ∈ G.2.1 w k,
            ∀ l : QW, masterEffectiveEnergy X.over I r hr codimension g
                (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g)
                (masterBlowup_left X.over I ▸ ωcut) l < cut →
              ∀ m : M, m.sum (fun _ a => a) < cut → (∀ j ∈ m.support, j.2 < cut) →
                ∀ t : ℤ, (Φ w (embed w v)).val (l.val, t) m = 0) ∧
          ∀ (w : ℤ) (t : (tower w).lim) (n : ℕ), ∃ v : G.1 w,
            TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) n v =
                (tower w).limπ n t ∧
              ∀ (l : Λ) (m : M), (∀ u ∈ G.2.1 w n, ∀ k : ℤ, (Φ w (embed w u)).val (l, k) m = 0) →
                ∀ k : ℤ, (Φ w t).val (l, k) m = (Φ w (embed w v)).val (l, k) m : Prop) := by
  intro F A H J M Λ L D lat QW CX Ct wt coord y Sgen qgen s stride ampPower
    sub Xt Z ex pos rat word slice b one degree hb1 hdeg θ input G tower embed P hP a lauDegree
    good
  have hb2 : (0 : ℤ) < 2 * ((r : ℤ) - 1) := by
    have hr2 : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    linarith
  -- Step 1: the maps `φ` on `G_w` from `center_map`, supplying its three hypotheses.
  have hprim : ∀ k : ℤ, k ≤ 0 → (P.center a).primary (0, k) 0 = 0 :=
    fun k hk => GeometricFourierUnitFactorization.center_primary_eq_zero_of_nonpos X I r hr
      codimension g ⟨b, degree, hdeg⟩ one P hP a k hk
  have hshift : ∀ (w : ℤ) (p : pos) (R : rat), input w p R →
      ∃ p' R', input (w + 2) p' R' ∧ word 0 1 R = word 0 0 R' :=
    fun w p R hin => (masterFourierHomogeneousInput_shift X I r hr codimension g ω N b degree
      hdeg w p R hin).1
  have hdecomp : ∀ (w : ℤ) (p : pos) (R : rat), input w p R →
      ∃ (cz : (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
        (uz : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
        good w R cz uz ∧ ∀ (l : Λ × ℤ) (m : M), uz l m ≠ 0 →
          ∃ (d : D) (m' : M), m' ≤ m ∧ p d m' ≠ 0 ∧ l.1 - (coord d).val ∈ QW := by
    obtain ⟨vx, vt, uzfam, -, hconv⟩ := masterFourierHomogeneousInput_values X I r hr
      codimension g ω N b one degree hb1 hdeg P hP
    intro w p R hin
    obtain ⟨bx', bt', cz', vx', vt', uz', himg, -, -, hsolZ, -, -, hgZ, -, -,
      hconuz, -, -, hdecz⟩ := hconv w p R hin
    refine ⟨cz' a, uz' a, ⟨⟨bx', bt', cz', rfl, himg⟩, hsolZ a, ?_, (hgZ a).2, ?_⟩, hdecz a⟩
    · intro l m hl
      rcases hl with hl | hl
      · by_contra hne
        obtain ⟨d, m', -, -, hQ⟩ := hdecz a l m hne
        have hQ' : l.1 - (coord d).val ∈ QW := hQ
        have hsum := add_mem hQ' (coord d).property
        rw [sub_add_cancel] at hsum
        exact hl hsum
      · obtain ⟨j, hodd, hj⟩ := hl
        rw [hconuz a l m, if_pos ⟨j, hodd, hj⟩]
    · intro l m k n hknz
      have h := ((hgZ a).1 l m k n hknz).2.2
      linarith
  have hvals : ∀ (w : ℤ) (p : pos) (R : rat), input w p R →
      ∃ (cz : (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
        (uz : (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
        good w R cz uz := by
    intro w p R hin
    obtain ⟨cz, uz, hgood, -⟩ := hdecomp w p R hin
    exact ⟨cz, uz, hgood⟩
  obtain ⟨φ, hφword⟩ := masterFourierSourceFiltration_exists_center_map X I r hr codimension g ω N
    b degree hdeg P a hprim hshift hvals
  -- Weights and the first-coordinate translation of a word.
  obtain ⟨hwS, hwq, -, -⟩ := equivariantCurveLattice_chamber_generators ℂ X.over I r hr
    codimension ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
  have hwtshift : ∀ i j : ℕ, wt (i • Sgen + j • qgen) =
      2 * (i : ℤ) + 2 * ((r : ℤ) - 1) * (j : ℤ) := by
    intro i j
    have hwS' : lat.1.2.2.2 Sgen = 2 := hwS
    have hwq' : lat.1.2.2.2 qgen = 2 * ((r : ℤ) - 1) := hwq
    show lat.1.2.2.2 (i • Sgen + j • qgen) = _
    rw [map_add, map_nsmul, map_nsmul, hwS', hwq']
    simp [nsmul_eq_mul]
    ring
  have hsub : ∀ i j : ℕ, sub.1 (i • Sgen + j • qgen) = i • (0, ![0, 1, 0]) := by
    intro i j
    have hS : sub.1 Sgen = (0, ![0, 1, 0]) := rfl
    have hq : sub.1 qgen = 0 := by
      show (sub.1 (0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ)) = 0
      have h1 : ∀ v : Λ, sub.1 v = (v.1, ![v.2 0, v.2 1 + v.2 2, 0]) := fun v => rfl
      rw [h1]
      refine Prod.ext ?_ ?_
      · rfl
      · funext k; fin_cases k <;> simp
    rw [map_add, map_nsmul, map_nsmul, hS, hq]
    simp
  -- The generator predicate `Gen` is the homogeneous input.
  have hGenFPW : ∀ (w0 : ℤ) (i j : ℕ) (p : pos) (R : rat), input w0 p R →
      FourierPositiveInputWeight (fun d => wt (coord d).val) θ degree w0 p :=
    fun w0 i j p R hin => masterFourierHomogeneousInput_fpw X I r hr codimension g ω N b degree
      w0 p R hin
  have hGenQ : ∀ (w0 : ℤ) (i j : ℕ) (p : pos) (R : rat), input w0 p R →
      ∀ d m, p d m ≠ 0 → (coord d).val ∈ QW :=
    fun w0 i j p R _ d m _ => (coord d).property
  have hKgen : ∀ (w : ℤ) (k : ℕ) (v : G.1 w), v ∈ G.2.1 w k →
      v.val ∈ Submodule.span ℂ {x | ∃ i j : ℕ, ∃ p : pos, ∃ R : rat, k ≤ i + j ∧
        input (w - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * (j : ℤ)) p R ∧
        x = word (j • y) ((i : ℤ) - j) R} := by
    intro w k v hv
    have hmem := (mem_masterFourierSourceFiltration_level X I r hr codimension g ω N b degree
      w k v).mp hv
    refine Submodule.span_mono ?_ hmem
    rintro x ⟨i, j, hij, p, R, hin, rfl⟩
    exact ⟨i, j, p, R, hij, hin, rfl⟩
  have hgenGgen : ∀ (w0 : ℤ) (i j : ℕ) (p : pos) (R : rat), input w0 p R →
      word (j • y) ((i : ℤ) - j) R ∈ G.1 (w0 + 2 * (i : ℤ) + 2 * ((r : ℤ) - 1) * (j : ℤ)) := by
    intro w0 i j p R hin
    obtain ⟨cz, uz, hgood, -⟩ := hdecomp w0 p R hin
    obtain ⟨hv, -⟩ := hφword w0 p R cz uz hin hgood i j
    have hweq : w0 + 2 * (i : ℤ) + 2 * ((r : ℤ) - 1) * (j : ℤ) =
        w0 + wt (i • Sgen + j • qgen) := by
      rw [hwtshift i j]; ring
    rwa [hweq]
  have hvaleq : ∀ (W1 W2 : ℤ) (h12 : W1 = W2) (x1 : G.1 W1) (x2 : G.1 W2), x1.val = x2.val →
      (φ W2 x2).val = (φ W1 x1).val := by
    intro W1 W2 h12 x1 x2 hx
    subst h12
    have hx2 : x2 = x1 := Subtype.ext hx.symm
    rw [hx2]
  have hφgen : ∀ (w : ℤ) (i j : ℕ) (p : pos) (R : rat),
      input (w - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * (j : ℤ)) p R →
      ∀ hv : word (j • y) ((i : ℤ) - j) R ∈ G.1 w, ∀ (L0 : Λ) (t : ℤ) (m : M),
      (φ w ⟨word (j • y) ((i : ℤ) - j) R, hv⟩).val (L0, t) m ≠ 0 →
      ∃ d m', m' ≤ m ∧ p d m' ≠ 0 ∧ L0 - i • (0, ![0, 1, 0]) - (coord d).val ∈ QW := by
    intro w i j p R hin hv L0 t m hne
    obtain ⟨cz, uz, hgood, hdecuz⟩ := hdecomp _ p R hin
    obtain ⟨hv0, hreindex⟩ := hφword _ p R cz uz hin hgood i j
    have hweq : w - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * (j : ℤ) + wt (i • Sgen + j • qgen) = w := by
      rw [hwtshift i j]; ring
    rw [hvaleq _ _ hweq ⟨word (j • y) ((i : ℤ) - j) R, hv0⟩
      ⟨word (j • y) ((i : ℤ) - j) R, hv⟩ rfl] at hne
    have hex : ∃ l0 : Λ × ℤ,
        (l0.1 + sub.1 (i • Sgen + j • qgen),
          stride * l0.2 + ampPower + sub.2 (i • Sgen + j • qgen)) = (L0, t) ∧
        ((qAmplitude r : ℂ) * qPhase r a.val) • uz l0 m ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hne (fourierCoefficientReindex_eq_zero hreindex (L0, t) m hcon)
    obtain ⟨l0, hl0exp, hl0ne⟩ := hex
    have huz : uz l0 m ≠ 0 := fun h => hl0ne (by rw [h, smul_zero])
    obtain ⟨d, m', hm', hpd, hQ⟩ := hdecuz l0 m huz
    refine ⟨d, m', hm', hpd, ?_⟩
    have hL : L0 = l0.1 + sub.1 (i • Sgen + j • qgen) := (congrArg Prod.fst hl0exp).symm
    have heq : L0 - i • (0, ![0, 1, 0]) - (coord d).val = l0.1 - (coord d).val := by
      rw [hL, hsub i j]; abel
    rwa [heq]
  -- Step 2: the cutoff for `φ`, from the generic bound and the extended energy.
  have hcoordE := masterOrdinaryCurveCoord_surjective X.over I r hr codimension
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
  have hcutφ : ∀ (ωcut : AmpleRealDivisorClass (W[X.over, I]).left) (w : ℤ) (cut : ℕ),
      ∃ k : ℕ, ∀ v ∈ G.2.1 w k, ∀ l : QW, masterEffectiveEnergy X.over I r hr codimension g
          (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g)
          (masterBlowup_left X.over I ▸ ωcut) l < cut →
        ∀ m : M, m.sum (fun _ a => a) < cut → (∀ j ∈ m.support, j.2 < cut) →
        ∀ t : ℤ, (φ w v).val (l.val, t) m = 0 := by
    intro ωcut w cut
    obtain ⟨Eext, hEapply, hEQ, hfinQ, hyE⟩ := masterEffectiveEnergy_exists_extension X.over I r
      hr codimension _ g (masterBlowup_left X.over I ▸ ωcut)
    obtain ⟨k, hk⟩ := fourierPositiveInputWeight_cutoff_bound QW Eext hEQ hfinQ (0, ![0, 1, 0])
      hyE wt (fun d => (coord d).val) θ degree 2 (2 * ((r : ℤ) - 1)) (by norm_num) hb2 G.1 G.2.1
      (fun i j R => word (j • y) ((i : ℤ) - j) R)
      (fun w => (fourierTargetPositivePiece (ComplexPoint Z.over) Λ J
        (fun l => l.1 ∈ QW) lauDegree θ (w - r)).subtype.comp (φ w))
      (fun w0 i j p R => input w0 p R) hGenFPW hGenQ hKgen hgenGgen hφgen w cut
    refine ⟨k, fun v hv l hl m hm hm2 t => ?_⟩
    exact hk v hv l.val (by rwa [hEapply l] ) m hm hm2 t
  -- Step 3: extend `φ` to the limit, one weight at a time.
  have hlim : ∀ w : ℤ, ∃ Φw : (tower w).lim →ₗ[ℂ]
        fourierTargetPositivePiece (ComplexPoint Z.over) Λ J (fun l => l.1 ∈ QW) lauDegree θ
          (w - r),
      (∀ x, Φw (embed w x) = φ w x) ∧ ∀ t n, ∃ x : G.1 w,
        TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) n x =
          (tower w).limπ n t ∧
        ∀ (l : Λ) (m : M), (∀ y ∈ G.2.1 w n, ∀ k : ℤ, (φ w y).val (l, k) m = 0) →
          ∀ k : ℤ, (Φw t).val (l, k) m = (φ w x).val (l, k) m := by
    intro w
    have hφlim : ∀ (l : Λ) (m : M), ∃ n, ∀ x ∈ G.2.1 w n, ∀ t : ℤ,
        (φ w x).val (l, t) m = 0 := by
      intro l m
      by_cases hl : l ∈ QW
      · obtain ⟨c1, hc1⟩ := exists_nat_gt (masterEffectiveEnergy X.over I r hr codimension g
          hcoordE (masterBlowup_left X.over I ▸ ((masterBlowup_left X.over I).symm ▸ ω))
          ⟨l, hl⟩)
        let cut : ℕ := c1 + m.sum (fun _ a => a) + (∑ j ∈ m.support, (j.2 + 1)) + 1
        have hcutdef : cut = c1 + m.sum (fun _ a => a) + (∑ j ∈ m.support, (j.2 + 1)) + 1 :=
          rfl
        have hcutE : masterEffectiveEnergy X.over I r hr codimension g hcoordE
            (masterBlowup_left X.over I ▸ ((masterBlowup_left X.over I).symm ▸ ω)) ⟨l, hl⟩ <
            cut :=
          lt_of_lt_of_le hc1 (by exact_mod_cast (show c1 ≤ cut by omega))
        have hmsum : m.sum (fun _ a => a) < cut := by omega
        have hsupp : ∀ j ∈ m.support, j.2 < cut := by
          intro j hj
          have h1 : j.2 + 1 ≤ ∑ j' ∈ m.support, (j'.2 + 1) :=
            Finset.single_le_sum (f := fun j => j.2 + 1) (fun _ _ => Nat.zero_le _) hj
          omega
        obtain ⟨n, hn⟩ := hcutφ ((masterBlowup_left X.over I).symm ▸ ω) w cut
        refine ⟨n, fun x hx t => hn x hx ⟨l, hl⟩ hcutE m hmsum hsupp t⟩
      · refine ⟨0, fun x _ t => ?_⟩
        have hmem := (mem_fourierTargetPositivePiece_iff.mp (φ w x).property).1 (l, t) m
        exact hmem (Or.inl hl)
    have hlimw := @fourierTargetPositivePiece_exists_lim_extension (ComplexPoint Z.over) Λ J _
      (G.1 w) _ _ (G.2.1 w) (G.2.2 w) (fun l => l.1 ∈ QW) lauDegree θ (w - r) (φ w) hφlim
    exact hlimw
  choose Φ hΦ using hlim
  have hΦemb : ∀ (w : ℤ) (x : G.1 w), Φ w (embed w x) = φ w x := fun w x => (hΦ w).1 x
  have hΦrep : ∀ (w : ℤ) (t : (tower w).lim) (n : ℕ), ∃ x : G.1 w,
      TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) n x =
        (tower w).limπ n t ∧
      ∀ (l : Λ) (m : M), (∀ y ∈ G.2.1 w n, ∀ k : ℤ, (φ w y).val (l, k) m = 0) →
        ∀ k : ℤ, (Φ w t).val (l, k) m = (φ w x).val (l, k) m :=
    fun w t n => (hΦ w).2 t n
  -- Step 4: clauses (a), (b), (c).
  refine ⟨Φ, ⟨?_, ?_, ?_⟩⟩
  · intro w p R cz uz hin hgood i j
    obtain ⟨hv, hre⟩ := hφword w p R cz uz hin hgood i j
    exact ⟨hv, (hΦemb (w + wt (i • Sgen + j • qgen))
      ⟨word (j • y) ((i : ℤ) - j) R, hv⟩).symm ▸ hre⟩
  · intro ωcut w cut
    obtain ⟨k, hk⟩ := hcutφ ωcut w cut
    exact ⟨k, fun v hv l hl m hm hm2 t => (hΦemb w v).symm ▸ hk v hv l hl m hm hm2 t⟩
  · intro w t n
    obtain ⟨x, hxπ, hxrep⟩ := hΦrep w t n
    exact ⟨x, hxπ, fun l m hl k => (hΦemb w x).symm ▸
      hxrep l m (fun y hy kk => (hΦemb w y) ▸ hl y hy kk) k⟩

end HodgeAtoms
