module
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.shift
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.shift_step
import HodgeAtoms.Nodes.«def».iritani.fourier_degreewise_adic_tower.api
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.cutoff
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.lambda_directions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_transform_fiber_mem_qw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_exceptional_fiber_line_mem_qw

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.shift
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.lim_extension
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
/-- Deep levels of the source filtration are sent by the base map to zero at low exponents:
for every ample class, weight and cut there is a level whose image vanishes at every
effective exponent of energy below the cut and every low bulk monomial. -/
@[blueprint "master_fourier_source_filtration_cutoff"]
theorem masterFourierSourceFiltration_exists_cutoff (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
    exact ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      let input : ℤ → pos → rat → Prop :=
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
      let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g θ),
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
      ∀ (φ : ∀ w : ℤ, (G.1 w) →ₗ[ℂ] (fourierTargetPositivePiece (ComplexPoint X.over) Λ J
            (fun l => l.1 ∈ QW) lauDegree θ w)),
      (∀ (w : ℤ) (p : pos) (R : rat)
            (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
            (vx : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)),
            input w p R → good w R bx vx → ∀ i j : ℕ,
              ∃ hv : word (j • y) ((i : ℤ) - j) R ∈ G.1 (w + wt (i • Sgen + j • qgen)),
                FourierCoefficientReindex (fun l : Λ =>
                    ((sub.1 (l + (i • Sgen + j • qgen)), sub.2 (l + (i • Sgen + j • qgen))) : Λ × ℤ)) vx
                  (φ (w + wt (i • Sgen + j • qgen)) ⟨word (j • y) ((i : ℤ) - j) R, hv⟩).val) →
      (∀ (w : ℤ) (p : pos) (R : rat), input w p R →
        ∃ (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
          (vx : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)),
          good w R bx vx ∧ (∀ (l : Λ) (m : M), vx l m ≠ 0 →
            ∃ (d : D) (m' : M), m' ≤ m ∧ p d m' ≠ 0 ∧ l - (coord d).val ∈ CX)) →
      ∀ (ωcut : AmpleRealDivisorClass (W[X.over,I]).left) (w : ℤ) (cut : ℕ), ∃ k : ℕ, ∀ v ∈ G.2.1 w k,
            ∀ l : QW, masterEffectiveEnergy X.over I r hr codimension g
                (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g)
                (masterBlowup_left X.over I ▸ ωcut) l < cut →
              ∀ m : M, m.sum (fun _ a => a) < cut → (∀ j ∈ m.support, j.2 < cut) →
                ∀ t : ℤ, (φ w v).val (l.val, t) m = 0 : Prop) := by
  intro F A H J M Lam L D lat QW CX Ct wt coord y Sgen qgen s stride
    ampPower sub Xt Z ex pos rat word slice b degree hdeg theta input G P lauDegree good
    φ hφ hvalues' ωcut w cut
  have hQW2 : ∀ q ∈ QW, q.2 2 = 0 := by
    intro q hq
    haveI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) := by
      have hfst : IsProper (fst X.over Pline).left := by
        change IsProper (Limits.pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
        infer_instance
      have hXP1 : IsProper (X.over ⊗ Pline).hom := by
        rw [← Over.w (fst X.over Pline)]
        infer_instance
      have hπ : IsProper (masterBlowupCentre X.over I).blowUpπ := by
        have := LocallyOfFiniteType.isLocallyNoetherian (X.over ⊗ Pline).hom
        exact Scheme.IdealSheafData.blowUp.isProper_π _
      infer_instance
    have hmap : QW = (effectiveNumericalCurveClasses
        ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom)).map lat.1.2.1 :=
      (equivariantCurveLattice_coordinates ℂ X.over I r hr codimension _ g).2
    rw [hmap] at hq
    obtain ⟨δ, -, rfl⟩ := AddSubmonoid.mem_map.mp hq
    exact (equivariantCurveLattice_lambda_directions ℂ X.over I r hr codimension _ g).2 δ
  have hyQW : ((0, ![0, 1, 0]) : Lam) ∈ QW :=
    blowupExceptionalFiberLine_mem_qW ℂ X.over I r hr codimension _ g
  have hhQW : ((0, ![1, -1, 0]) : Lam) ∈ QW :=
    blowupStrictTransformFiber_mem_qW ℂ X.over I r hr codimension _ g
  have hπfixed : ∀ v ∈ QW, sub.1 v = v := by
    intro v hv
    have hm := hQW2 v hv
    refine Prod.ext rfl ?_
    funext i
    fin_cases i
    · rfl
    · change v.2 1 + v.2 2 = v.2 1
      rw [hm, add_zero]
    · exact hm.symm
  have hπg1 : sub.1 ((0, ![1, 0, -1]) : Lam) = ((0, ![1, -1, 0]) : Lam) := rfl
  have hπg2 : sub.1 ((0, ![0, -1, 1]) : Lam) = 0 :=
    Prod.ext rfl (by funext i; fin_cases i <;> rfl)
  have hsubQ : ∀ z ∈ CX, sub.1 z ∈ QW := by
    intro z hz
    have hz' : z ∈ QW ⊔ AddSubmonoid.closure {((0, ![1, 0, -1]) : Lam)} ⊔
        AddSubmonoid.closure {((0, ![0, -1, 1]) : Lam)} := by
      rw [← (equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g).1]
      exact hz
    rw [AddSubmonoid.mem_sup] at hz'
    rcases hz' with ⟨y, hy, z₂, hz₂, rfl⟩
    rw [AddSubmonoid.mem_sup] at hy
    rcases hy with ⟨q, hq, z₁, hz₁, rfl⟩
    rw [AddSubmonoid.mem_closure_singleton] at hz₁ hz₂
    rcases hz₁ with ⟨α, rfl⟩
    rcases hz₂ with ⟨β, rfl⟩
    rw [map_add, map_add, map_nsmul, map_nsmul, hπfixed q hq, hπg1, hπg2, nsmul_zero,
      add_zero]
    exact QW.add_mem hq (QW.nsmul_mem hhQW α)
  let proj : Lam →+ masterOrdinaryCoordinateSubgroup N₁[X.over] :=
    { toFun := fun v => ⟨(v.1, ![v.2 0, v.2 1, 0]), by
        change (v.1, ![v.2 0, v.2 1, 0]).2 2 = 0
        rfl⟩
      map_zero' := by
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext i
        fin_cases i <;> rfl
      map_add' := by
        intro a b
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext i
        fin_cases i <;> rfl }
  let E : Lam →+ ℝ := (masterOrdinaryEnergy X.over I r hr codimension g
    (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g)
    (masterBlowup_left X.over I ▸ ωcut)).comp proj
  have hEeq : ∀ q : QW, E q.val = masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g)
      (masterBlowup_left X.over I ▸ ωcut) q := by
    intro q
    show masterOrdinaryEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g)
        (masterBlowup_left X.over I ▸ ωcut) (proj q.val) = _
    rw [masterEffectiveEnergy_apply X.over I r hr codimension _ g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g)
      (masterBlowup_left X.over I ▸ ωcut) q]
    congr 1
    apply Subtype.ext
    show (q.val.1, ![q.val.2 0, q.val.2 1, 0]) =
      (masterEffectiveToOrdinary X.over I r hr codimension g q).val
    rw [masterEffectiveToOrdinary_val]
    refine Prod.ext rfl ?_
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact (hQW2 q.val q.2).symm
  obtain ⟨hpos, hfin⟩ := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _
    g (masterBlowup_left X.over I ▸ ωcut)
  have hE_Q : ∀ q ∈ QW, 0 ≤ E q := by
    intro q hq
    rw [hEeq ⟨q, hq⟩]
    by_cases h0 : (⟨q, hq⟩ : QW) = 0
    · rw [h0, map_zero]
    · exact le_of_lt (hpos _ h0)
  have hfin_Q : ∀ t : ℝ, {q | q ∈ QW ∧ E q < t}.Finite := by
    intro t
    have heq : {q | q ∈ QW ∧ E q < t} =
        Subtype.val '' {β : QW | masterEffectiveEnergy X.over I r hr codimension g
          (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g)
          (masterBlowup_left X.over I ▸ ωcut) β < t} := by
      ext q
      constructor
      · rintro ⟨hq, hqE⟩
        exact ⟨⟨q, hq⟩, by
          show masterEffectiveEnergy X.over I r hr codimension g _ _ ⟨q, hq⟩ < t
          rw [← hEeq ⟨q, hq⟩]
          exact hqE, rfl⟩
      · rintro ⟨β, hβ, rfl⟩
        exact ⟨β.2, by rw [hEeq β]; exact hβ⟩
    rw [heq]
    exact (hfin t).image _
  have hyE : 0 < E ((0, ![0, 1, 0]) : Lam) := by
    rw [hEeq ⟨((0, ![0, 1, 0]) : Lam), hyQW⟩]
    refine hpos _ ?_
    intro h
    have h1 := congrFun (congrArg Prod.snd (congrArg Subtype.val h)) 1
    simp at h1
  obtain ⟨k, hk⟩ := fourierPositiveInputWeight_exists_cutoff QW E hE_Q hfin_Q
    ((0, ![0, 1, 0]) : Lam) hyE wt (fun d => (coord d).val) theta degree 2
    (2 * ((r : ℤ) - 1)) w (by norm_num) (by
      have hr' : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
      omega) cut
  refine ⟨k, fun v hv l hl m hm1 hm2 t => ?_⟩
  have hspan := (mem_masterFourierSourceFiltration_level X I r hr codimension g ω N
    b degree w k v).mp hv
  have hgenG : ∀ (i j : ℕ) (p : pos) (R : rat),
      input (w - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * (j : ℤ)) p R →
      word (j • y) ((i : ℤ) - j) R ∈ G.1 w := by
    intro i
    induction i with
    | zero =>
      intro j p R hinput
      exact (mem_fourierDegreewiseAdicTower_carrier _ w _).mpr
        (Submodule.subset_span ⟨j, p, R, by simpa using hinput, rfl⟩)
    | succ i ih =>
      intro j p R hinput
      obtain ⟨p', R', hinput', hword⟩ := (masterFourierHomogeneousInput_shift X I r hr
        codimension g ω N b degree hdeg _ p R hinput).1
      have hinput'' : input (w - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * (j : ℤ)) p' R' := by
        have e : (w - 2 * (((i + 1 : ℕ)) : ℤ) - 2 * ((r : ℤ) - 1) * (j : ℤ)) + 2 =
            w - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * (j : ℤ) := by push_cast; ring
        rw [e] at hinput'
        exact hinput'
      have hstep := masterShiftedFourierWord_shift_step X I r hr codimension g ω R R' hword
        (j • y) ((i : ℤ) - j)
      have hsucc : (((i + 1 : ℕ) : ℤ) - (j : ℤ)) = (((i : ℤ) - (j : ℤ)) + 1) := by
        push_cast; ring
      have hstep' : word (j • y) (((i : ℤ) - (j : ℤ)) + 1) R =
          word (j • y) ((i : ℤ) - (j : ℤ)) R' := hstep
      rw [hsucc, hstep']
      exact ih j p' R' hinput''
  refine (Submodule.span_induction
    (p := fun x _ => x ∈ G.1 w ∧ ∀ hxG : x ∈ G.1 w, (φ w ⟨x, hxG⟩).val (l.val, t) m = 0)
    ?_ ?_ ?_ ?_ hspan).2 v.2
  · intro x hx
    obtain ⟨i, j, hij, p, R, hinput, hxeq⟩ := hx
    refine ⟨by rw [hxeq]; exact hgenG i j p R hinput, fun hxG => ?_⟩
    obtain ⟨bx', vx', hgood', hexp'⟩ :=
      hvalues' (w - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * (j : ℤ)) p R hinput
    obtain ⟨hv_mem, hreindex⟩ :=
      hφ (w - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * (j : ℤ)) p R bx' vx' hinput hgood' i j
    have hS : wt Sgen = 2 :=
      (equivariantCurveLattice_chamber_generators ℂ X.over I r hr codimension _ g).1
    have hqg : wt qgen = 2 * ((r : ℤ) - 1) :=
      (equivariantCurveLattice_chamber_generators ℂ X.over I r hr codimension _ g).2.1
    have hwtshift : wt (i • Sgen + j • qgen) =
        2 * (i : ℤ) + 2 * ((r : ℤ) - 1) * (j : ℤ) := by
      rw [map_add, map_nsmul, map_nsmul, hS, hqg, nsmul_eq_mul, nsmul_eq_mul]
      ring
    have hwsum : (w - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * (j : ℤ)) +
        wt (i • Sgen + j • qgen) = w := by
      rw [hwtshift]
      ring
    have hEqgen : ∀ (W' : ℤ) (a : G.1 W'), W' = w → a.val = x →
        (φ w ⟨x, hxG⟩).val (l.val, t) m = (φ W' a).val (l.val, t) m := by
      intro W' a hW ha
      subst hW
      rw [show a = ⟨x, hxG⟩ from Subtype.ext ha]
    have hEq : (φ w ⟨x, hxG⟩).val (l.val, t) m =
        (φ ((w - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * (j : ℤ)) +
          wt (i • Sgen + j • qgen))
          ⟨word (j • y) ((i : ℤ) - j) R, hv_mem⟩).val (l.val, t) m :=
      hEqgen _ _ hwsum hxeq.symm
    by_contra hne
    rw [hEq] at hne
    obtain ⟨l0, hexp, hvx0⟩ : ∃ l0 : Lam,
        (fun l : Lam => ((sub.1 (l + (i • Sgen + j • qgen)),
          sub.2 (l + (i • Sgen + j • qgen))) : Lam × ℤ)) l0 = (l.val, t) ∧
          vx' l0 m ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (fourierCoefficientReindex_eq_zero hreindex (l.val, t) m hcon)
    obtain ⟨d, m', hm'le, hpd, hdmem⟩ := hexp' l0 m hvx0
    have hexp1 : sub.1 (l0 + (i • Sgen + j • qgen)) = l.val :=
      congrArg Prod.fst hexp
    have hπS : sub.1 Sgen = ((0, ![0, 1, 0]) : Lam) := rfl
    have hπq : sub.1 qgen = 0 :=
      Prod.ext rfl (by funext i; fin_cases i <;> rfl)
    have hπshift : sub.1 (i • Sgen + j • qgen) = i • ((0, ![0, 1, 0]) : Lam) := by
      rw [map_add, map_nsmul, map_nsmul, hπS, hπq, nsmul_zero, add_zero]
    have hπcoord : sub.1 (coord d).val = (coord d).val := hπfixed _ (coord d).2
    have hdiff : sub.1 (l0 - (coord d).val) =
        l.val - i • ((0, ![0, 1, 0]) : Lam) - (coord d).val := by
      have e1 : l0 - (coord d).val =
          (l0 + (i • Sgen + j • qgen)) - (i • Sgen + j • qgen) - (coord d).val := by
        abel
      rw [e1, map_sub, map_sub, hexp1, hπshift, hπcoord]
    have hmemQ : l.val - i • ((0, ![0, 1, 0]) : Lam) - (coord d).val ∈ QW := by
      rw [← hdiff]
      exact hsubQ _ hdmem
    have hp0 : p d m' = 0 := hk i j hij p (masterFourierHomogeneousInput_weight X I r hr codimension g ω N b degree _ p R hinput) (fun d _ _ => (coord d).2)
      l.val (by rw [hEeq l]; exact hl) m hm1 hm2 d m' hm'le hmemQ
    exact hpd hp0
  · exact ⟨(G.1 w).zero_mem, fun hxG => by
      have e : (⟨0, hxG⟩ : G.1 w) = 0 := rfl
      rw [e, map_zero]
      rfl⟩
  · intro x y hx hy ihx ihy
    obtain ⟨hxG', hφx⟩ := ihx
    obtain ⟨hyG', hφy⟩ := ihy
    refine ⟨add_mem hxG' hyG', fun hxG => ?_⟩
    have e : (⟨x + y, hxG⟩ : G.1 w) = ⟨x, hxG'⟩ + ⟨y, hyG'⟩ := rfl
    rw [e, map_add]
    show ((φ w ⟨x, hxG'⟩).val + (φ w ⟨y, hyG'⟩).val) (l.val, t) m = 0
    rw [Pi.add_apply, Pi.add_apply, hφx hxG', hφy hyG', add_zero]
  · intro a x hx ihx
    obtain ⟨hxG', hφx⟩ := ihx
    refine ⟨Submodule.smul_mem _ a hxG', fun hxG => ?_⟩
    have e : (⟨a • x, hxG⟩ : G.1 w) = a • ⟨x, hxG'⟩ := rfl
    rw [e, map_smul]
    show (a • (φ w ⟨x, hxG'⟩).val) (l.val, t) m = 0
    rw [Pi.smul_apply, Pi.smul_apply, hφx hxG', smul_zero]

end HodgeAtoms
