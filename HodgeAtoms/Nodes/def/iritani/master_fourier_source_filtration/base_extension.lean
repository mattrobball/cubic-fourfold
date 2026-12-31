module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.shift
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.cutoff
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.cutoff
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.primary_zero
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.lim_extension
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.lambda_directions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_transform_fiber_mem_qw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_exceptional_fiber_line_mem_qw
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
/-- The Fourier solution values on the base extend to the completed source filtration, with the energy
cutoffs. -/
@[blueprint "master_fourier_source_filtration_base_extension"]
theorem masterFourierSourceFiltration_exists_base_extension (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
      let lauDegree (l : Λ × ℤ) : ℤ := wt l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
      let good (w : ℤ) (R : rat)
          (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
          (vx : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)) : Prop :=
        (∃ (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
          (cz : Fin (r-1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
          MasterFourierImages X I r hr codimension g M (slice R) bx bt cz) ∧
        OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary vx bx ∧
        (∀ (l : Λ) (m : M), (l ∉ CX ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → vx l m = 0) ∧
        ∀ (l : Λ) (m : M) (k n : ℕ), ((vx l m).coeff k) n ≠ 0 →
          wt l + m.sum (fun j e => (e : ℤ) * θ j) + 2 * (k : ℤ) + n = w
        ∃ Φ : ∀ w : ℤ, (tower w).lim →ₗ[ℂ] (fourierTargetPositivePiece (ComplexPoint X.over) Λ J
            (fun l => l.1 ∈ QW) lauDegree θ w),
          (∀ (w : ℤ) (p : pos) (R : rat)
            (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
            (vx : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)),
            input w p R → good w R bx vx → ∀ i j : ℕ,
              ∃ hv : word (j • y) ((i : ℤ) - j) R ∈ G.1 (w + wt (i • Sgen + j • qgen)),
                FourierCoefficientReindex (fun l : Λ =>
                    ((sub.1 (l + (i • Sgen + j • qgen)), sub.2 (l + (i • Sgen + j • qgen))) : Λ × ℤ)) vx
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
  intro F A H J M Lam L D lat QW CX Ct wt coord y Sgen qgen s stride
    ampPower sub Xt Z ex pos rat word slice b one degree hb1 hdeg theta input G tower embed
    P hPgeom lauDegree good
  -- Step 1: the base map `phi` on `G_w`, from base_map, values and the geometric hypothesis.
  have hprimary : P.source.primary 0 0 = 0 :=
    (geometricFourierUnitFactorization_primary_zero X I r hr codimension g ω N b one degree
      hdeg P hPgeom).1
  have hshift : ∀ (w : ℤ) (p : pos) (R : rat), input w p R →
      ∃ p' R', input (w + 2) p' R' ∧ word 0 1 R = word 0 0 R' := by
    intro w p R hinput
    exact (masterFourierHomogeneousInput_shift X I r hr codimension g ω N b degree hdeg w p R
      hinput).1
  have hvalues' : ∀ (w : ℤ) (p : pos) (R : rat), input w p R →
      ∃ (bx : Lam → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
        (vx : Lam → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)),
        good w R bx vx ∧ (∀ (l : Lam) (m : M), vx l m ≠ 0 →
          ∃ (d : D) (m' : M), m' ≤ m ∧ p d m' ≠ 0 ∧ l - (coord d).val ∈ CX) := by
    intro w p R hinput
    obtain ⟨vxF, vtF, uzF, -, hvals⟩ := masterFourierHomogeneousInput_values X I r hr
      codimension g ω N b one degree hb1 hdeg P hPgeom
    obtain ⟨bx', bt', cz', vx', vt', uz', hImages, hOrdX, -, -, hgoodCX, -, -, -, -, -, hexpX, -, -⟩ :=
      hvals w p R hinput
    refine ⟨bx', vx', ⟨⟨bt', cz', hImages⟩, hOrdX, ?_, ?_⟩, hexpX⟩
    · intro l m hl
      by_contra hne
      obtain ⟨k, hk⟩ : ∃ k, (vx' l m).coeff k ≠ 0 := by
        by_contra h
        push_neg at h
        exact hne (Polynomial.ext_iff.mpr fun k => by simpa using h k)
      obtain ⟨n, hn⟩ : ∃ n, ((vx' l m).coeff k) n ≠ 0 := DFinsupp.ne_iff.mp hk
      obtain ⟨hlCX, hodd, -⟩ := hgoodCX l m k n hn
      rcases hl with hl | ⟨j, hjodd, hjgt⟩
      · exact hl hlCX
      · have hj := hodd j hjodd
        omega
    · intro l m k n hk
      have h2 : (n : ℤ) + 2 * (k : ℤ) + wt l + m.sum (fun j e => (e : ℤ) * theta j) = w :=
        (hgoodCX l m k n hk).2.2
      omega
  have hvalues : ∀ (w : ℤ) (p : pos) (R : rat), input w p R →
      ∃ (bx : Lam → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
        (vx : Lam → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)),
        good w R bx vx := by
    intro w p R hinput
    obtain ⟨bx, vx, hg, -⟩ := hvalues' w p R hinput
    exact ⟨bx, vx, hg⟩
  obtain ⟨φ, hφ⟩ := masterFourierSourceFiltration_exists_base_map X I r hr codimension g ω N
    b degree hdeg P hprimary hshift hvalues
  -- Step 2: cutoff for `phi` on deep levels.
  have hcut : ∀ (ωcut : AmpleRealDivisorClass (W[X.over,I]).left) (w : ℤ) (cut : ℕ),
      ∃ k : ℕ, ∀ v ∈ G.2.1 w k,
        ∀ l : QW, masterEffectiveEnergy X.over I r hr codimension g
            (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g)
            (masterBlowup_left X.over I ▸ ωcut) l < cut →
          ∀ m : M, m.sum (fun _ a => a) < cut → (∀ j ∈ m.support, j.2 < cut) →
            ∀ t : ℤ, (φ w v).val (l.val, t) m = 0 := fun ωcut w cut =>
      masterFourierSourceFiltration_exists_cutoff X I r hr codimension g ω N b degree hdeg P φ
        hφ hvalues' ωcut w cut
  -- Step 3: extend `phi` to the limit, one weight at a time.
  have hvanish : ∀ (w : ℤ) (l : Lam) (m : M), ∃ n, ∀ x ∈ G.2.1 w n, ∀ t : ℤ,
      (φ w x).val (l, t) m = 0 := by
    intro w l m
    by_cases hl : l ∈ QW
    · obtain ⟨c1, hc1⟩ := exists_nat_gt (masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g)
        (masterBlowup_left X.over I ▸ ((masterBlowup_left X.over I).symm ▸ ω)) ⟨l, hl⟩)
      obtain ⟨k, hk⟩ := hcut ((masterBlowup_left X.over I).symm ▸ ω) w
        (max c1 (max (m.sum (fun _ a => a)) (∑ j ∈ m.support, j.2)) + 1)
      refine ⟨k, fun x hx t => hk x hx ⟨l, hl⟩ ?_ m ?_ ?_ t⟩
      · refine hc1.trans_le ?_
        exact_mod_cast (le_max_left c1 _).trans (Nat.le_succ _)
      · have h1 : m.sum (fun _ a => a) ≤
            max c1 (max (m.sum (fun _ a => a)) (∑ j ∈ m.support, j.2)) :=
          (le_max_left _ _).trans (le_max_right _ _)
        omega
      · intro j hj
        refine lt_of_le_of_lt ?_ (Nat.lt_succ_self _)
        refine (Finset.single_le_sum (f := fun j => j.2) (fun _ _ => Nat.zero_le _) hj).trans ?_
        exact (le_max_right _ _).trans (le_max_right _ _)
    · exact ⟨0, fun x _ t =>
        (mem_fourierTargetPositivePiece_iff.mp (φ w x).property).1 (l, t) m (Or.inl hl)⟩
  have hexists : ∀ w : ℤ, ∃ Φw : (tower w).lim →ₗ[ℂ]
        fourierTargetPositivePiece (ComplexPoint X.over) Lam J (fun l => l.1 ∈ QW) lauDegree theta w,
      (∀ x, Φw (embed w x) = φ w x) ∧
      ∀ t n, ∃ x, TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) n x =
          (tower w).limπ n t ∧
        ∀ (l : Lam) (m : M), (∀ u ∈ G.2.1 w n, ∀ k : ℤ, (φ w u).val (l, k) m = 0) →
          ∀ k : ℤ, (Φw t).val (l, k) m = (φ w x).val (l, k) m := by
    intro w
    show ∃ Φw : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)).lim
          →ₗ[ℂ] fourierTargetPositivePiece (ComplexPoint X.over) Lam J (fun l => l.1 ∈ QW)
            lauDegree theta w,
        (∀ x, Φw (TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) x)
          = φ w x) ∧
        ∀ t n, ∃ x, TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) n x =
            (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)).limπ n t ∧
          ∀ (l : Lam) (m : M), (∀ u ∈ G.2.1 w n, ∀ k : ℤ, (φ w u).val (l, k) m = 0) →
            ∀ k : ℤ, (Φw t).val (l, k) m = (φ w x).val (l, k) m
    have hlim := fourierTargetPositivePiece_exists_lim_extension (F := ComplexPoint X.over)
      (L := Lam) (J := J) (V := G.1 w) (G.2.1 w) (G.2.2 w)
      (fun l => l.1 ∈ QW) lauDegree theta w (φ w) (hvanish w)
    exact hlim
  choose Φ hΦemb hΦlim using hexists
  -- Step 4: assemble clauses (a), (b), (c).
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro w p R bx vx hinput hgood i j
    obtain ⟨hv, hφw⟩ := hφ w p R bx vx hinput hgood i j
    refine ⟨hv, ?_⟩
    rw [hΦemb _ ⟨word (j • y) ((i : ℤ) - j) R, hv⟩]
    exact hφw
  · intro ωcut w cut
    obtain ⟨k, hk⟩ := hcut ωcut w cut
    refine ⟨k, fun v hv l hl m hm1 hm2 t => ?_⟩
    rw [hΦemb w v]
    exact hk v hv l hl m hm1 hm2 t
  · intro w t n
    obtain ⟨x, hxπ, hx⟩ := hΦlim w t n
    refine ⟨x, hxπ, fun l m hlm k => ?_⟩
    rw [hΦemb w x]
    exact hx l m (fun u hu kk => by
      have h1 := hlm u hu kk
      rw [hΦemb w u] at h1
      exact h1) k

end HodgeAtoms
