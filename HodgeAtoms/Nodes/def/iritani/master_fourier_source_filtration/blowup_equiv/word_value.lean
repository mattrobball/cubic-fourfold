module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_map
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values
import HodgeAtoms.Nodes.«def».iritani.quotient_tower_lim_equiv
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.chamber_levels
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.words
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.frame_values
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation_iterate
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.shift
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.cone_facts
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.energy
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.basis_lifts
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.assembly
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.frame_words
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.frame_words_master
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.level_zero
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.primary_zero
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.series_support
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.coord_injective
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_target
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.sums.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_unique
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.linear
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.«def».iritani.fourier_degreewise_adic_tower.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import Mathlib.Data.Set.Finite.Basic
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


/-- The value of a frame word under the blowup map is the sum of the actions of the shifted
scalars on the frame values: the word lies in the shifted piece at every level up to its shift
count, since the scalar of the frame values is the given scalar family (coordinate fibres are
singletons by `masterFourierBlowupEquiv_coord_injective`). -/
theorem masterFourierBlowupEquiv_word_value (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (hhyper : DegenerationHyperplaneClasses g) (N : ℕ) :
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
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      let input : ℤ → pos → rat → Prop :=
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
      let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g θ),
      GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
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
      ∀ (K : ℕ) (β : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
        (lifts : Fin K → H) (deg : Fin K → ℕ),
        (∀ i n, n ≠ deg i → (lifts i) n = 0 ∧ (β i) n = 0) →
        (∀ i, ConcreteCategory.hom (kirwanMapXTilde hhyper (deg i)) ((lifts i) (deg i)) =
          (β i) (deg i)) →
      ∀ (φ : ∀ w : ℤ, (G.1 w) →ₗ[ℂ] (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J
            (fun l => l.1 ∈ Ct ∧ l.2 = 0) (fun l => wt l.1) θ w)),
          (∀ (w : ℤ) (p : pos) (R : rat)
            (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
            (vt : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)),
            input w p R → good w R bt vt → ∀ i j : ℕ,
              ∃ hv : word (j • y) ((i : ℤ) - j) R ∈ G.1 (w + wt (i • Sgen + j • qgen)),
                FourierCoefficientReindex (fun l : Λ => ((l + (i • Sgen + j • qgen), (0 : ℤ)) : Λ × ℤ)) vt
                  (φ (w + wt (i • Sgen + j • qgen)) ⟨word (j • y) ((i : ℤ) - j) R, hv⟩).val) →
          ∀ (posF : (Fin K → Λ → M → Polynomial ℂ) → pos),
            (∀ (c : Fin K → Λ → M → Polynomial ℂ) (d : D) (m : M) (a : Fin N) (n : ℕ),
              posF c d m (a, n) =
                ∑ t, Polynomial.C ((c t (coord d) m).coeff n) * b.repr (lifts t) a) →
            (∀ (w : ℤ) (c : Fin K → Λ → M → Polynomial ℂ),
              (∀ t, FourierChamberScalarWeight (QW : Set Λ) wt θ (w - deg t) (c t)) →
              ∃ R, input w (posF c) R) →
            (∀ (w w' : ℤ) (p : pos) (R R' : rat),
              input w p R → input w' p R' → R = R') →
            ∀ (VX : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
              (UZ : Fin K → Fin (r-1) → (Λ × ℤ) → M →
                Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
∀ (VTf : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)),
              (∀ t b m, b ∉ Ct → VTf t b m = 0) →
              (∀ (w : ℤ) (c : Fin K → D → M → Polynomial ℂ),
                (∀ i, FourierChamberScalarWeight Set.univ
                  (fun d => wt (lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val))) θ
                  (w - deg i) (c i)) →
                ∃ (p : D → M → ((Fin N × ℕ) →₀ Polynomial ℂ))
                  (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω)
                  (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
                  (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
                  (cz : Fin (r-1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
                  (vx' : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
                  (vt' : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
                  (uz' : Fin K → Fin (r-1) → (Λ × ℤ) → M →
                    Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
                  (∀ (d : D) (m : M) (a : Fin N) (n : ℕ), p d m (a, n) =
                    ∑ i : Fin K, Polynomial.C ((c i d m).coeff n) * b.repr (lifts i) a) ∧
                  input w p R ∧
                  MasterFourierImages X I r hr codimension g M (slice R) bx bt cz ∧
                  OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary
                    (fun l m => ∑ i, vx' i l m) bx ∧
                  OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary
                    (fun l m => ∑ i, vt' i l m) bt ∧
                  (∀ j, OrdinaryFourierSolutionValue Z θ ex.2.2
                    (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
                    (P.center j).primary (fun l m => ∑ i, uz' i j l m) (cz j)) ∧
                  ∀ i, (∃ scalar : Λ → M → Polynomial ℂ,
                      FourierCoefficientReindex
                        (fun d => lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)) (c i) scalar ∧
                      FourierChamberScalarAction θ scalar (VX i) (vx' i) ∧
                      FourierChamberScalarAction θ scalar (VTf i) (vt' i)) ∧
                    ∃ scalar : (Λ × ℤ) → M → Polynomial ℂ,
                      FourierCoefficientReindex
                        (fun d : D => (lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val), (0 : ℤ)))
                        (c i) scalar ∧
                      ∀ j, FourierChamberScalarAction θ scalar (UZ i j) (uz' i j)) →
              ∀ (a : ∀ i, fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J
                  (fun l => l.1 ∈ Ct ∧ l.2 = 0) (fun l => wt l.1) θ ((deg i : ℤ))),
                (∀ t l m, (a t).val (l, 0) m = VTf t l m) →
                (∀ (w : ℤ) (p : pos) (R : rat), input w p R →
                  ∃ (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
                    (vt : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)),
                    good w R bt vt) →
∀ (w w' : ℤ) (i j : ℕ) (c : Fin K → Λ → M → Polynomial ℂ),
      (∀ t, FourierChamberScalarWeight (QW : Set Λ) wt θ (w - deg t) (c t)) →
      w' = w + wt (i • Sgen + j • qgen) →
      ∃ hv : fourierFrameWord input posF (fun i j R => word (j • y) ((i : ℤ) - j) R) i j c ∈
          G.1 w',
        (∀ k ≤ i + j, (⟨fourierFrameWord input posF
            (fun i j R => word (j • y) ((i : ℤ) - j) R) i j c, hv⟩ : G.1 w') ∈ G.2.1 w' k) ∧
        ∀ value : Fin K → (Λ × ℤ) → M →
            Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ),
          (∀ t, ∃ scalar : (Λ × ℤ) → M → Polynomial ℂ,
            FourierCoefficientReindex (fun l : Λ => ((l + (i • Sgen + j • qgen), (0 : ℤ)) : Λ × ℤ))
              (c t) scalar ∧
            FourierChamberScalarAction θ scalar (a t).val (value t)) →
          (φ w' ⟨fourierFrameWord input posF
            (fun i j R => word (j • y) ((i : ℤ) - j) R) i j c, hv⟩).val = ∑ t, value t := by
  intro F A H J M Λ L D lat QW CX Ct wt coord y Sgen qgen Xt Z ex pos rat word slice b one degree hb1 hbdeg θ input G P hP good K β lifts deg hlift hkir φ hφ posF hposF hexists hdet VX UZ VTf hVTfsup hFV a haval hvaluesA w w' i j c hc hw'
  obtain ⟨hQle, -, -, -, -, -, -, hwtS, hwtq⟩ :=
    masterFourierBlowupEquiv_coneFacts X I r hr codimension g
  subst hw'
  haveI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  haveI : IsProper (W[X.over,I]).hom := inferInstance
  have hcoordInj : Function.Injective coord :=
    masterFourierBlowupEquiv_coord_injective X I r hr codimension g
  have hinjΛ : Function.Injective (fun d : D => (coord d).val) :=
    fun a b hab => hcoordInj (Subtype.ext hab)
  have hcoord : ∀ ℓ : QW, ∃ d : D, coord d = ℓ := by
    intro ℓ
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
      (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    have hcoord' := equivariantCurveLattice_coordinates (K := ℂ) ℂ X.over I r hr codimension
      _ g
    have hℓ : ℓ.val ∈ (effectiveNumericalCurveClasses
        ((masterBlowupCentre X.over I).blowUpπ ≫
          (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)).map lat.1.2.1 := by
      rw [← hcoord'.2]
      exact ℓ.property
    obtain ⟨δ, hδ, hδeq⟩ := AddSubmonoid.mem_map.mp hℓ
    refine ⟨⟨(masterBlowupCurveEquiv X.over I).symm δ,
      masterBlowupCurveEquiv_symm_mem_effective X.over I hδ⟩, ?_⟩
    apply Subtype.ext
    show lat.1.2.1 (masterBlowupCurveEquiv X.over I
      ((masterBlowupCurveEquiv X.over I).symm δ)) = ℓ.val
    rw [AddEquiv.apply_symm_apply]
    exact hδeq
  have hcDw : ∀ t, FourierChamberScalarWeight Set.univ
      (fun d => wt (lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val))) θ
      (w - deg t) (fun d m => c t (coord d).val m) := by
    intro t
    obtain ⟨h1, h2⟩ := (fourierChamberScalarWeight_iff _ _ _ _ _).mp (hc t)
    refine (fourierChamberScalarWeight_iff _ _ _ _ _).mpr
      ⟨fun d m hd => ?_, fun d m kk hk => h2 (coord d).val m kk hk⟩
    rcases hd with hd | hd
    · simp at hd
    · exact h1 (coord d).val m (Or.inr hd)
  obtain ⟨p₀, R₀, bx₁, bt₁, cz₁, vx', vt', uz', hpform, hinp0, himgs1, hsolx, hsolt, hsolz,
    hact⟩ := hFV w (fun t d m => c t (coord d).val m) hcDw
  have hposEq : posF c = p₀ := by
    funext d m
    apply Finsupp.ext
    rintro ⟨a, n⟩
    rw [hposF, hpform]
  rw [← hposEq] at hinp0
  choose σ hσrei hσx hσact using fun t => (hact t).1
  have hσc : ∀ t, σ t = c t := by
    intro t
    funext l m
    by_cases hl : l ∈ (QW : Set Λ)
    · obtain ⟨d, hd⟩ := hcoord ⟨l, hl⟩
      have hdv : (coord d).val = l := congrArg Subtype.val hd
      rw [← hdv]
      exact fourierCoefficientReindex_apply_of_injective (hσrei t) hinjΛ d m
    · have e1 : σ t l m = 0 := fourierCoefficientReindex_eq_zero (hσrei t) l m fun d hd => by
        have hmem : l ∈ QW := by rw [← hd]; exact (coord d).property
        exact absurd hmem hl
      have e2 : c t l m = 0 :=
        ((fourierChamberScalarWeight_iff _ _ _ _ _).mp (hc t)).1 l m (Or.inl hl)
      rw [e1, e2]
  have hsup' : ∀ t l m, (l ∉ Ct ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → vt' t l m = 0 := by
    intro t l m hl
    have hactt : FourierChamberScalarAction θ (c t) (VTf t) (vt' t) := by
      rw [← hσc t]
      exact hσact t
    rw [(fourierChamberScalarAction_spec θ (c t) (VTf t) (vt' t) hactt l m).2]
    refine finsum_eq_zero_of_forall_eq_zero fun s => ?_
    obtain ⟨⟨a, m1⟩, ⟨b, m2⟩⟩ := s
    dsimp only
    by_cases hcond : a + b = l ∧ m1 + m2 = m ∧ ∀ j, Odd (θ j) → m j ≤ 1
    · rw [if_pos hcond]
      rcases hl with hl | ⟨j, hj, hjm⟩
      · by_cases ha : a ∈ (QW : Set Λ)
        · have hb : b ∉ Ct := by
            intro hbmem
            have hmem : a + b ∈ Ct := Ct.add_mem (hQle ha) hbmem
            rw [hcond.1] at hmem
            exact hl hmem
          rw [hVTfsup t b m2 hb]
          simp
        · have hca : c t a m1 = 0 :=
            ((fourierChamberScalarWeight_iff _ _ _ _ _).mp (hc t)).1 a m1 (Or.inl ha)
          rw [hca]
          simp
      · exfalso
        exact absurd (hcond.2.2 j hj) (by omega)
    · rw [if_neg hcond]
  obtain ⟨bt₀, vt₀, hgood0⟩ := hvaluesA w (posF c) R₀ hinp0
  obtain ⟨⟨bx₀, cz₀, himgs0⟩, hsol0, hsup0, hw0⟩ := hgood0
  have hbtEq : bt₁ = bt₀ := by
    rw [masterFourierImages_def] at himgs0 himgs1
    obtain ⟨exc₁, hexc₁, -, hbt₁, -⟩ := himgs1
    obtain ⟨exc₀, hexc₀, -, hbt₀, -⟩ := himgs0
    have hexcEq : exc₁ = exc₀ := Subtype.ext (hexc₁.trans hexc₀.symm)
    subst hexcEq
    funext l m n
    exact fixedDivisorFourierImage_unique _ _ _ _ hbt₁ hbt₀ (fun _ => rfl) l n
  rw [hbtEq] at hsolt himgs1
  have hvtEq : vt₀ = fun l m => ∑ t, vt' t l m := by
    have hdiff := ordinaryFourierSolutionValue_add Xt θ ex.2.1 (fun _ => 1) P.blowup.primary
      hsol0 (ordinaryFourierSolutionValue_smul Xt θ ex.2.1 (fun _ => 1) P.blowup.primary
        (-1 : ℂ) hsolt)
    have hb0 : bt₀ + (-1 : ℂ) • bt₀ = fun _ _ _ => 0 := by
      funext l m n
      show bt₀ l m n + (-1 : ℂ) • bt₀ l m n = 0
      rw [neg_one_smul, add_neg_cancel]
    rw [hb0] at hdiff
    have hu0 := masterFourierBlowupValue_eq_zero X I r hr codimension g ω N θ P
      (u := vt₀ + (-1 : ℂ) • (fun l m => ∑ t, vt' t l m)) (fun l m hl => by
        simp only [Pi.add_apply, Pi.smul_apply]
        rw [hsup0 l m hl, Finset.sum_eq_zero (fun t _ => hsup' t l m hl), smul_zero,
          add_zero]) hdiff
    funext l m
    have h1 : vt₀ l m + (-1 : ℂ) • (∑ t, vt' t l m) = 0 := by
      have h2 := congrFun (congrFun hu0 l) m
      simpa only [Pi.add_apply, Pi.smul_apply] using h2
    rw [neg_one_smul, ← sub_eq_add_neg] at h1
    exact sub_eq_zero.mp h1
  have hsupSum : ∀ l m, (l ∉ Ct ∨ ∃ j, Odd (θ j) ∧ 1 < m j) →
      (fun l m => ∑ t, vt' t l m) l m = 0 :=
    fun l m hl => Finset.sum_eq_zero fun t _ => hsup' t l m hl
  have hwSum : ∀ l m kk n, (((fun l m => ∑ t, vt' t l m) l m).coeff kk) n ≠ 0 →
      wt l + m.sum (fun j e => (e : ℤ) * θ j) + 2 * (kk : ℤ) + n = w := by
    intro l m kk n hne
    rw [← hvtEq] at hne
    exact hw0 l m kk n hne
  have hgood' : good w R₀ bt₀ (fun l m => ∑ t, vt' t l m) :=
    ⟨⟨bx₁, cz₁, himgs1⟩, hsolt, hsupSum, hwSum⟩
  obtain ⟨hv', hreiφ⟩ := hφ w (posF c) R₀ bt₀ (fun l m => ∑ t, vt' t l m) hinp0 hgood' i j
  have hwtd : wt (i • Sgen + j • qgen) =
      2 * (i : ℤ) + 2 * ((r : ℤ) - 1) * (j : ℤ) := by
    rw [map_add, map_nsmul, map_nsmul, hwtS, hwtq, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hV : ∀ t, FourierCoefficientReindex (fun l : Λ => ((l, (0 : ℤ)) : Λ × ℤ))
      (VTf t) (a t).val := by
    intro t
    obtain ⟨out₀, h₀, hval₀, hzero₀⟩ := fourierCoefficientReindex_exists_inclusion (VTf t)
    obtain ⟨hsup, -, -⟩ := (mem_fourierTargetPositivePiece_iff).mp (a t).2
    have hEq : (a t).val = out₀ := by
      funext p m
      obtain ⟨l, kk⟩ := p
      by_cases hk : kk = 0
      · subst hk
        rw [haval t l m, hval₀ l m]
      · rw [hsup (l, kk) m (Or.inl fun hmem => hk hmem.2), hzero₀ l kk m hk]
    rw [hEq]
    exact h₀
  refine ⟨?_, ?_, ?_⟩
  · rw [fourierFrameWord_eq input posF _ hdet w c R₀ hinp0 i j]
    exact hv'
  · intro kk hkk
    have hmem : (⟨word (j • y) ((i : ℤ) - j) R₀, hv'⟩ :
        G.1 (w + wt (i • Sgen + j • qgen))) ∈
        G.2.1 (w + wt (i • Sgen + j • qgen)) kk := by
      refine (mem_fourierDegreewiseAdicTower_level
        (fun (w' : ℤ) (i' j' : ℕ) => {v | ∃ p R,
          MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
            (w' - 2 * (i' : ℤ) - 2 * ((r : ℤ) - 1) * (j' : ℤ)) p R ∧
          v = masterShiftedFourierWord X I r hr codimension g ω (j' • y)
            ((i' : ℤ) - (j' : ℤ)) R}) (w + wt (i • Sgen + j • qgen)) kk
        ⟨word (j • y) ((i : ℤ) - j) R₀, hv'⟩).mpr ?_
      refine Submodule.subset_span ⟨i, j, hkk, ⟨posF c, R₀, ?_, rfl⟩⟩
      have hweq : w + wt (i • Sgen + j • qgen) - 2 * (i : ℤ) -
          2 * ((r : ℤ) - 1) * (j : ℤ) = w := by rw [hwtd]; ring
      rw [hweq]
      exact hinp0
    convert hmem using 1
    exact Subtype.ext (fourierFrameWord_eq input posF _ hdet w c R₀ hinp0 i j)
  · intro value hvalP
    choose scalar hsrei hsact using hvalP
    have hframe := fourierFrameTarget_word θ (fun l => ((l, (0 : ℤ)) : Λ × ℤ))
      (fun l => ((l + (i • Sgen + j • qgen), (0 : ℤ)) : Λ × ℤ))
      ((i • Sgen + j • qgen, (0 : ℤ)) : Λ × ℤ)
      (fun a b h => congrArg Prod.fst h)
      (fun a b h => add_right_cancel (congrArg Prod.fst h))
      (fun a b => by
        show (((a + (i • Sgen + j • qgen), (0 : ℤ)) : Λ × ℤ) + ((b, (0 : ℤ)) : Λ × ℤ)) =
          (((a + b, (0 : ℤ)) : Λ × ℤ) + ((i • Sgen + j • qgen, (0 : ℤ)) : Λ × ℤ))
        rw [Prod.mk_add_mk, Prod.mk_add_mk]
        exact Prod.ext (add_right_comm a _ b) rfl)
      c scalar VTf vt' (fun t => (a t).val)
      (φ (w + wt (i • Sgen + j • qgen)) ⟨word (j • y) ((i : ℤ) - j) R₀, hv'⟩).val
      (fun t => by rw [← hσc t]; exact hσact t)
      hsrei hV
      (fourierCoefficientReindex_congr_map
        (e := fun l => ((l + (i • Sgen + j • qgen), (0 : ℤ)) : Λ × ℤ))
        (e' := fun l => ((l, (0 : ℤ)) : Λ × ℤ) +
          ((i • Sgen + j • qgen, (0 : ℤ)) : Λ × ℤ))
        (fun l m _ => by simp [Prod.ext_iff]) hreiφ)
    obtain ⟨value', hact', hout'⟩ := hframe
    have huniq : ∀ t, value' t = value t := by
      intro t
      funext l m
      exact ((fourierChamberScalarAction_spec θ (scalar t) (a t).val (value' t)
        (hact' t) l m).2).trans
        ((fourierChamberScalarAction_spec θ (scalar t) (a t).val (value t)
          (hsact t) l m).2).symm
    have hEq := fourierFrameWord_eq input posF
      (fun i j R => word (j • y) ((i : ℤ) - j) R) hdet w c R₀ hinp0 i j
    have hvfw : fourierFrameWord input posF (fun i j R => word (j • y) ((i : ℤ) - j) R) i j c ∈
        G.1 (w + wt (i • Sgen + j • qgen)) := by
      rw [hEq]
      exact hv'
    have hsub : (⟨_, hvfw⟩ : G.1 (w + wt (i • Sgen + j • qgen))) =
        ⟨word (j • y) ((i : ℤ) - j) R₀, hv'⟩ := Subtype.ext hEq
    rw [hsub]
    exact hout'.trans (Finset.sum_congr rfl fun t _ => huniq t)

end HodgeAtoms
