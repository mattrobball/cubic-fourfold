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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api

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

/-- An element of level `k` of the source filtration maps under the blowup word map, at every
exponent far at level `k`, to zero: it is a combination of words with at least `k` shifts, and
the value of such a word at a far exponent is a solution value outside the chamber cone. -/
theorem masterFourierBlowupEquiv_level_zero (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) :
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
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let pos := D → M → ((Fin N × ℕ) →₀ A)
    let rat := M → localizedRationalGiventalSpace X.over I r hr codimension g ω
    let word : L → ℤ → rat → L → M → LocalizedBorelLoopCohomology F ℂ :=
      @masterShiftedFourierWord X I _ _ r hr codimension g ω M
    let slice (R : rat) (d : D) (m : M) : LocalizedBorelLoopCohomology F ℂ :=
      (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff (coord d)
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      let input : ℤ → pos → rat → Prop :=
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
      let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g θ),
      let good (w : ℤ) (R : rat)
          (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
          (vt : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)) : Prop :=
        (∃ (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
          (cz : Fin (r-1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
          MasterFourierImages X I r hr codimension g M (slice R) bx bt cz) ∧
        OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary vt bt ∧
        (∀ (l : Λ) (m : M), (l ∉ Ct ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → vt l m = 0) ∧
        ∀ (l : Λ) (m : M) (k n : ℕ), ((vt l m).coeff k) n ≠ 0 →
          wt l + m.sum (fun j e => (e : ℤ) * θ j) + 2 * (k : ℤ) + n = w
      ∀ (φ : ∀ w : ℤ, (G.1 w) →ₗ[ℂ] (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J
            (fun l => l.1 ∈ Ct ∧ l.2 = 0) (fun l => wt l.1) θ w)),
      (∀ (w : ℤ) (p : pos) (R : rat)
        (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
        (vt : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)),
        input w p R → good w R bt vt → ∀ i j : ℕ,
          ∃ hv : word (j • y) ((i : ℤ) - j) R ∈ G.1 (w + wt (i • Sgen + j • qgen)),
            FourierCoefficientReindex (fun l : Λ => ((l + (i • Sgen + j • qgen), (0 : ℤ)) : Λ × ℤ)) vt
              (φ (w + wt (i • Sgen + j • qgen)) ⟨word (j • y) ((i : ℤ) - j) R, hv⟩).val) →
      (∀ (w : ℤ) (p : pos) (R : rat), input w p R →
        ∃ (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
          (vt : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)),
          good w R bt vt) →
      wt Sgen = 2 → wt qgen = 2 * ((r : ℤ) - 1) →
      ∀ (w : ℤ) (k : ℕ) (v : (G.1 w)), v ∈ G.2.1 w k →
        ∀ (l : Λ) (m : M), (∀ i j : ℕ, k ≤ i + j → l - (i • Sgen + j • qgen) ∉ Ct) →
          (φ w v).val (l, 0) m = 0 := by
  intro F A H J M Λ L D lat QW CX Ct wt coord y Sgen qgen Xt Z ex pos rat word slice
    b degree hbdeg θ input G P good φ hφ hgood hwtS hwtq w k v hv l m hfar
  have hwtshift : ∀ i j : ℕ, wt (i • Sgen + j • qgen) =
      2 * (i : ℤ) + 2 * ((r : ℤ) - 1) * (j : ℤ) := by
    intro i j
    rw [map_add, map_nsmul, map_nsmul, hwtS, hwtq, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hgenmem : ∀ x ∈ {x | ∃ i j : ℕ, k ≤ i + j ∧ ∃ p R,
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
          (w - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * j) p R ∧
        x = word (j • y) ((i : ℤ) - j) R}, x ∈ G.1 w := by
    rintro x ⟨i, j, -, p, R, hRin, rfl⟩
    obtain ⟨bt, vt, hgoodR⟩ := hgood _ p R hRin
    obtain ⟨hvR, -⟩ := hφ _ p R bt vt hRin hgoodR i j
    have hweq : (w - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * j) +
        wt (i • Sgen + j • qgen) = w := by
      rw [hwtshift i j]
      ring
    rwa [hweq] at hvR
  have hspanle : Submodule.span ℂ {x | ∃ i j : ℕ, k ≤ i + j ∧ ∃ p R,
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
          (w - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * j) p R ∧
        x = word (j • y) ((i : ℤ) - j) R} ≤ G.1 w :=
    Submodule.span_le.mpr hgenmem
  have hvspan : v.val ∈ Submodule.span ℂ {x | ∃ i j : ℕ, k ≤ i + j ∧ ∃ p R,
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
          (w - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * j) p R ∧
        x = word (j • y) ((i : ℤ) - j) R} :=
    (mem_masterFourierSourceFiltration_level X I r hr codimension g ω N b degree w k v).mp hv
  have key : ∀ x (hx : x ∈ Submodule.span ℂ {x | ∃ i j : ℕ, k ≤ i + j ∧ ∃ p R,
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
          (w - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * j) p R ∧
        x = word (j • y) ((i : ℤ) - j) R}), ∀ (hxG : x ∈ G.1 w),
      (φ w ⟨x, hxG⟩).val (l, 0) m = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨i, j, hkij, p, R, hRin, rfl⟩ := hx
        obtain ⟨bt, vt, hgoodR⟩ := hgood _ p R hRin
        obtain ⟨hvR, hre⟩ := hφ _ p R bt vt hRin hgoodR i j
        have hweq : (w - 2 * (i : ℤ) - 2 * ((r : ℤ) - 1) * j) +
            wt (i • Sgen + j • qgen) = w := by
          rw [hwtshift i j]
          ring
        have hinj : Function.Injective
            (fun l : Λ => ((l + (i • Sgen + j • qgen), (0 : ℤ)) : Λ × ℤ)) :=
          fun a b hab => add_right_cancel (congrArg Prod.fst hab)
        have key : ∀ (u : ℤ) (hu : word (j • y) ((i : ℤ) - j) R ∈ G.1 u),
            FourierCoefficientReindex
              (fun l : Λ => ((l + (i • Sgen + j • qgen), (0 : ℤ)) : Λ × ℤ)) vt
              (φ u ⟨word (j • y) ((i : ℤ) - j) R, hu⟩).val → u = w →
            ∀ (hxG : word (j • y) ((i : ℤ) - j) R ∈ G.1 w),
              (φ w ⟨word (j • y) ((i : ℤ) - j) R, hxG⟩).val (l, 0) m = 0 := by
          intro u hu hre_u huq hxG
          subst huq
          have hsub : (⟨word (j • y) ((i : ℤ) - j) R, hxG⟩ : G.1 u) =
              ⟨word (j • y) ((i : ℤ) - j) R, hu⟩ := rfl
          rw [hsub]
          have hval := fourierCoefficientReindex_apply_of_injective hre_u hinj
            (l - (i • Sgen + j • qgen)) m
          rw [sub_add_cancel] at hval
          rw [hval]
          exact hgoodR.2.2.1 (l - (i • Sgen + j • qgen)) m (Or.inl (hfar i j hkij))
        exact key _ hvR hre hweq
    | zero =>
        intro _
        change (φ w (0 : G.1 w)).val (l, 0) m = 0
        rw [map_zero]
        rfl
    | add x y hx hy ihx ihy =>
        intro hxy
        have h1 := ihx (hspanle hx)
        have h2 := ihy (hspanle hy)
        have hsplit : (⟨x + y, hxy⟩ : G.1 w) = ⟨x, hspanle hx⟩ + ⟨y, hspanle hy⟩ := rfl
        rw [hsplit, map_add]
        change (φ w ⟨x, hspanle hx⟩).val (l, 0) m +
          (φ w ⟨y, hspanle hy⟩).val (l, 0) m = 0
        rw [h1, h2, add_zero]
    | smul a x hx ih =>
        intro hax
        have h1 := ih (hspanle hx)
        have hsplit : (⟨a • x, hax⟩ : G.1 w) = a • ⟨x, hspanle hx⟩ := rfl
        rw [hsplit, map_smul]
        change a • (φ w ⟨x, hspanle hx⟩).val (l, 0) m = 0
        rw [h1, smul_zero]
  exact key v.val hvspan v.property

end HodgeAtoms
