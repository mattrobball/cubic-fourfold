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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.frame_words
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.frame_words_master
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.level_zero
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.primary_zero
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.series_support
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.coord_injective
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.word_value
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_target
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.sums.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_unique
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.operator
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.linear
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

open scoped Classical in
/-- The completed source filtration is isomorphic to the chamber pieces of the blowup by the Fourier
solution values of the words, and the filtration steps are the exponent levels. -/
@[blueprint "master_fourier_source_filtration_blowup_equiv"]
theorem masterFourierSourceFiltration_exists_blowup_equiv (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
        ∃ Φ : ∀ w : ℤ, (tower w).lim ≃ₗ[ℂ] (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J
            (fun l => l.1 ∈ Ct ∧ l.2 = 0) (fun l => wt l.1) θ w),
          (∀ (w : ℤ) (p : pos) (R : rat)
            (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
            (vt : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)),
            input w p R → good w R bt vt → ∀ i j : ℕ,
              ∃ hv : word (j • y) ((i : ℤ) - j) R ∈ G.1 (w + wt (i • Sgen + j • qgen)),
                FourierCoefficientReindex (fun l : Λ => ((l + (i • Sgen + j • qgen), (0 : ℤ)) : Λ × ℤ)) vt
                  (Φ (w + wt (i • Sgen + j • qgen)) (embed (w + wt (i • Sgen + j • qgen)) ⟨word (j • y) ((i : ℤ) - j) R, hv⟩)).val) ∧
          ∀ (w : ℤ) (n : ℕ) (t : (tower w).lim) (v : G.1 w),
            TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) n v =
                (tower w).limπ n t ↔
              ∀ (l : Λ) (m : M), (∀ i j : ℕ, n ≤ i + j → l - (i • Sgen + j • qgen) ∉ Ct) →
                (Φ w t).val (l, 0) m = (Φ w (embed w v)).val (l, 0) m : Prop) := by
  intro F A H J M Λ L D lat QW CX Ct wt coord y Sgen qgen s stride ampPower sub Xt Z ex
    pos rat word slice b one degree hb1 hbdeg θ input G tower embed P hP good
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  have hP0 : P.blowup.primary 0 0 = 0 :=
    (geometricFourierUnitFactorization_primary_zero X I r hr codimension g ω N b one degree
      hbdeg P hP).2.1
  have hshiftA : ∀ (w : ℤ) (p : pos) (R : rat), input w p R →
      ∃ (p' : pos) (R' : rat), input (w + 2) p' R' ∧ word 0 1 R = word 0 0 R' :=
    fun w p R h => (masterFourierHomogeneousInput_shift X I r hr codimension g ω N b degree
      hbdeg w p R h).1
  have hvaluesA : ∀ (w : ℤ) (p : pos) (R : rat), input w p R →
      ∃ (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
        (vt : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)),
        good w R bt vt := by
    intro w p R hR
    have hV := masterFourierHomogeneousInput_values X I r hr codimension g ω N b one degree hb1
      hbdeg P hP
    obtain ⟨vx0, vt0, uz0, -, hval⟩ := hV
    obtain ⟨bx, bt, cz, vx, vt, uz, him, hsx, hst, hsz, hgx, hgt, -⟩ := hval w p R hR
    exact ⟨bt, vt, ⟨bx, cz, him⟩, hst, polynomialSeries_support_and_weight hgt⟩
  obtain ⟨φ, hφ⟩ := masterFourierSourceFiltration_exists_blowup_map X I r hr codimension g ω N
    b degree hbdeg P hshiftA hvaluesA
  obtain ⟨hQle, hsCt, hqCt, hyQ, hsumQ, hdecomp, hgQ0, hwtS, hwtq⟩ :=
    masterFourierBlowupEquiv_coneFacts X I r hr codimension g
  obtain ⟨hhyper⟩ :=
    masterFourierBlowupBasisLifts_nonempty_hyperplaneClasses X I r hr codimension g
  obtain ⟨K, β, lifts, deg, hlift, hkir⟩ :=
    masterFourierBlowupBasisLifts_exists_basis_lifts X I r hr codimension g hhyper
  obtain ⟨VT, Rt, btT, bxT, czT, hVT, hRT⟩ :=
    masterFourierBlowupBasisLifts_exists_vt X I r hr codimension g ω hhyper N b one degree hb1
      hbdeg P hP K β lifts deg hlift hkir hP0
  obtain ⟨VX, VTf, UZ, hVTf, hFV⟩ :=
    masterFourierHomogeneousInput_frame_values X I r hr codimension g ω hhyper N b one degree hb1
      hbdeg P hP K β lifts deg hlift hkir
  have haex : ∀ i, ∃ a : fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J
        (fun l => l.1 ∈ Ct ∧ l.2 = 0) (fun l => wt l.1) θ ((deg i : ℤ)),
      a.val (0, 0) 0 = Polynomial.C (β i) ∧ ∀ l m, a.val (l, 0) m = VTf i l m := by
    intro i
    obtain ⟨a, h1, h2⟩ := masterFourierBlowupBasisLifts_mem_targetLift Ct wt θ ((deg i : ℤ))
      (VTf i) (hVTf i).2.2.1
    exact ⟨a, by rw [h1, (hVTf i).1], h2⟩
  choose a ha0 haval using haex
  let hgdef : Λ →+ ℤ := { toFun := fun l => l.2 2, map_zero' := rfl, map_add' := fun _ _ => rfl }
  obtain ⟨e, hepos, hefin, hCfinE⟩ :=
    masterFourierBlowupEquiv_exists_energy X I r hr codimension g ω
  obtain ⟨posF, hposF, hposadd, hexists, hdet, haddInp, hshiftInp⟩ :=
    masterFourierBlowupEquiv_frame_words_master X I r hr codimension g ω hhyper N b one degree
      hb1 hbdeg P hP K β lifts deg hlift hkir
  have haddD : ∀ (w : ℤ) (i j : ℕ) (c c' : Fin K → Λ → M → Polynomial ℂ),
      (∀ t, FourierChamberScalarWeight (QW : Set Λ) wt θ (w - deg t) (c t)) →
      (∀ t, FourierChamberScalarWeight (QW : Set Λ) wt θ (w - deg t) (c' t)) →
      fourierFrameWord input posF (fun i j R => word (j • y) ((i : ℤ) - j) R) i j (c + c') =
        fourierFrameWord input posF (fun i j R => word (j • y) ((i : ℤ) - j) R) i j c +
        fourierFrameWord input posF (fun i j R => word (j • y) ((i : ℤ) - j) R) i j c' := by
    intro w i j c c' hc hc'
    refine fourierFrameWord_add input posF _ hdet haddInp hposadd ?_ w i j c c'
      (hexists w c hc) (hexists w c' hc')
    intro i j R R'
    obtain ⟨-, Ψ, -, hΨ⟩ := masterShiftedFourierWord_operator X I r hr codimension g ω M
    have hz := (masterShiftedFourierWord_zero_linear X I r hr codimension g ω M).2.1 R R'
    exact (hΨ _ _ (R + R')).trans (((congrArg (Ψ _ _) hz).trans (map_add _ _ _)).trans
      (congrArg₂ (· + ·) (hΨ _ _ R).symm (hΨ _ _ R').symm))
  have hshiftD : ∀ (w : ℤ) (i j : ℕ) (c : Fin K → Λ → M → Polynomial ℂ),
      (∀ t, FourierChamberScalarWeight (QW : Set Λ) wt θ (w - deg t) (c t)) →
      fourierFrameWord input posF (fun i j R => word (j • y) ((i : ℤ) - j) R) (i + 1) (j + 1) c =
        fourierFrameWord input posF (fun i j R => word (j • y) ((i : ℤ) - j) R) i j
          (fun t l m => c t (l - (Sgen + qgen)) m) := by
    intro w i j c hc
    obtain ⟨R, hR⟩ := hexists w c hc
    obtain ⟨R', hR', hW⟩ := hshiftInp w c R hc hR
    refine fourierFrameWord_shift input posF (fun i j R => word (j • y) ((i : ℤ) - j) R)
      (fun c t l m => c t (l - (Sgen + qgen)) m)
      hdet w (w + wt (Sgen + qgen)) c R R' hR hR' ?_ i j
    intro i j
    exact hW i j
  have hwordD : ∀ (w w' : ℤ) (i j : ℕ) (c : Fin K → Λ → M → Polynomial ℂ),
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
    have hVTfsup : ∀ t b m, b ∉ Ct → VTf t b m = 0 := by
      intro t b m hb
      by_contra hne
      obtain ⟨k, hk⟩ : ∃ k, (VTf t b m).coeff k ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact hne (Polynomial.ext fun k => by simp [hall k])
      obtain ⟨n, hn⟩ : ∃ n, ((VTf t b m).coeff k) n ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact hk (DFinsupp.ext fun n => by simp [hall n])
      exact hb ((hVTf t).2.2.1 b m k n hn).1
    exact masterFourierBlowupEquiv_word_value X I r hr codimension g ω hhyper N b one degree hb1
      hbdeg P hP K β lifts deg hlift hkir φ hφ posF hposF hexists hdet VX UZ VTf hVTfsup hFV a
      haval hvaluesA
  have hgenD : ∀ (w : ℤ) (k : ℕ) (v : G.1 w),
      ∃ c : ℕ → ℕ → Fin K → Λ → M → Polynomial ℂ,
        (∀ i j t, FourierChamberScalarWeight (QW : Set Λ) wt θ
          (w - wt (i • Sgen + j • qgen) - deg t) (c i j t)) ∧
        ∃ hv : ∑ n ∈ Finset.range k, ∑ p ∈ @Finset.HasAntidiagonal.antidiagonal _ _ _ n,
            fourierFrameWord input posF (fun i j R => word (j • y) ((i : ℤ) - j) R)
              p.1 p.2 (c p.1 p.2) ∈ G.1 w,
          v - ⟨_, hv⟩ ∈ G.2.1 w k := by
    intro w k v
    haveI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    haveI : IsProper (W[X.over,I]).hom := inferInstance
    have hcoordInj : Function.Injective coord :=
      masterFourierBlowupEquiv_coord_injective X I r hr codimension g
    have hinjΛ : Function.Injective (fun d : D => (coord d).val) :=
      fun a b hab => hcoordInj (Subtype.ext hab)
    have hcoordval : ∀ d : D, (coord d).val =
        lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) := fun d => rfl
    have hexcoeff : ∀ {D' L' M' : Type} {e : D' → L'} {u : D' → M' → Polynomial ℂ}
        {out : L' → M' → Polynomial ℂ}, FourierCoefficientReindex e u out →
        ∀ (l : L') (m : M') (kk : ℕ), (out l m).coeff kk ≠ 0 →
        ∃ d, e d = l ∧ (u d m).coeff kk ≠ 0 := by
      intro D' L' M' e u out h l m kk hne
      classical
      by_contra hcon
      push_neg at hcon
      have hfin := fourierCoefficientReindex_fibre_finite h l m
      have hfin' : ({β : D' | e β = l} ∩ Function.support (fun β => u β m)).Finite := hfin
      have hsum : out l m = ∑ d ∈ hfin.toFinset, u d m := by
        rw [fourierCoefficientReindex_out_eq h l m, SourceMapInjective.fibreSum,
          finsum_mem_eq_sum _ hfin']
        refine congrArg (fun t : Finset D' => ∑ d ∈ t, u d m) ?_
        ext d
        simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_setOf_eq,
          Function.mem_support]
      have hzero : (out l m).coeff kk = 0 := by
        rw [hsum, Polynomial.finsetSum_coeff]
        exact Finset.sum_eq_zero fun d hd => hcon d (hfin.mem_toFinset.mp hd).1
      exact hne hzero
    obtain ⟨cD, hcDw, p', R', hp'R', hv0⟩ :=
      masterFourierHomogeneousInput_generation_iterate X I r hr codimension g ω hhyper N b degree
        hbdeg K β lifts deg hlift hkir w v k
    choose cΛ hcΛ using fun i j t =>
      fourierCoefficientReindex_exists_of_injective hinjΛ (cD i j t)
    have hcΛw : ∀ i j t, FourierChamberScalarWeight (QW : Set Λ) wt θ
        (w - wt (i • Sgen + j • qgen) - deg t) (cΛ i j t) := by
      intro i j t
      obtain ⟨h1, h2⟩ := (fourierChamberScalarWeight_iff _ _ _ _ _).mp (hcDw i j t)
      refine (fourierChamberScalarWeight_iff _ _ _ _ _).mpr ⟨fun l m hl => ?_,
        fun l m kk hk => ?_⟩
      · refine fourierCoefficientReindex_eq_zero (hcΛ i j t) l m fun d hd => ?_
        rcases hl with hl | hl
        · have hmem : l ∈ QW := by rw [← hd]; exact (coord d).property
          exact absurd hmem hl
        · exact h1 d m (Or.inr hl)
      · obtain ⟨d, hd, hdne⟩ := hexcoeff (hcΛ i j t) l m kk hk
        have h3 := h2 d m kk hdne
        rw [← hcoordval d, hd] at h3
        exact h3
    have hRΛex : ∀ i j, ∃ Rr, input (w - wt (i • Sgen + j • qgen)) (posF (cΛ i j)) Rr :=
      fun i j => hexists _ _ (hcΛw i j)
    choose RΛ hRΛ using hRΛex
    have hRR : ∀ i j, RΛ i j = R' i j := by
      intro i j
      apply hdet
      · exact hRΛ i j
      · have hpos : posF (cΛ i j) = p' i j := by
          funext d m
          apply Finsupp.ext
          rintro ⟨a, n⟩
          rw [hposF, (hp'R' i j).2 d m a n]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hcd : cΛ i j t (coord d).val m = cD i j t d m :=
            fourierCoefficientReindex_apply_of_injective (hcΛ i j t) hinjΛ d m
          rw [hcd]
        rw [hpos]
        exact (hp'R' i j).1
    obtain ⟨hv0, hvmem⟩ := hv0
    refine ⟨cΛ, hcΛw, ?_⟩
    have hsumEq : (∑ n ∈ Finset.range k, ∑ p ∈ @Finset.HasAntidiagonal.antidiagonal _ _ _ n,
          fourierFrameWord input posF (fun i j R => word (j • y) ((i : ℤ) - j) R)
            p.1 p.2 (cΛ p.1 p.2)) =
        ∑ n ∈ Finset.range k, ∑ q ∈ @Finset.HasAntidiagonal.antidiagonal _ _ _ n,
          word (q.2 • y) ((q.1 : ℤ) - q.2) (R' q.1 q.2) := by
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun p _ => ?_
      rw [fourierFrameWord_eq input posF _ hdet _ _ _ (hRΛ p.1 p.2) p.1 p.2, hRR p.1 p.2]
    refine ⟨hsumEq ▸ hv0, ?_⟩
    have hsub : (⟨_, hsumEq ▸ hv0⟩ : G.1 w) = ⟨_, hv0⟩ := Subtype.ext hsumEq
    rw [hsub]
    exact hvmem
  have hlevelD : ∀ (w : ℤ) (k : ℕ), ∀ v ∈ G.2.1 w k, ∀ (l : Λ) (m : M),
      (∀ i j : ℕ, k ≤ i + j → l - (i • Sgen + j • qgen) ∉ Ct) →
      (φ w v).val (l, 0) m = 0 :=
    fun w k v hv => masterFourierBlowupEquiv_level_zero X I r hr codimension g ω N b degree
      hbdeg P φ hφ hvaluesA hwtS hwtq w k v hv
  have hCapp : ∀ (w : ℤ) (k : ℕ),
      (∀ x : fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J
          (fun l => l.1 ∈ Ct ∧ l.2 = 0) (fun l => wt l.1) θ w,
        ∃ v : G.1 w, ∀ (l : Λ) (m : M), (∀ i j : ℕ, k ≤ i + j →
          l - (i • Sgen + j • qgen) ∉ Ct) → x.val (l, 0) m = (φ w v).val (l, 0) m) ∧
      ∀ v : G.1 w, (∀ (l : Λ) (m : M), (∀ i j : ℕ, k ≤ i + j →
          l - (i • Sgen + j • qgen) ∉ Ct) → (φ w v).val (l, 0) m = 0) → v ∈ G.2.1 w k := by
    intro w k
    exact fourierChamberWords_dense_reflect (F := ComplexPoint Xt.over) (K := K) (L := Λ)
      (J := J) (V := L → M → LocalizedBorelLoopCohomology F ℂ) Ct QW Sgen qgen
      hQle hsCt hqCt (by rw [show Sgen + qgen = (0, ![0, 1, 0]) from hsumQ]; exact hyQ)
      hdecomp hgdef (fun d hd => hgQ0 d hd)
      (by show ((0, ![0, 0, 1]) : Λ).2 2 = 1; rfl)
      (by show ((0, ![0, 1, -1]) : Λ).2 2 = -1; rfl)
      e hepos hefin wt θ β deg (fun i n hn => (hlift i n hn).2) a ha0
      (fun w => G.1 w) (fun w => G.2.1 w) φ
      (fun i j c => fourierFrameWord input posF (fun i j R => word (j • y) ((i : ℤ) - j) R) i j c)
      haddD hshiftD hwordD hlevelD hgenD w k
  have hdense : ∀ (w : ℤ) (k : ℕ) (x : fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J
        (fun l => l.1 ∈ Ct ∧ l.2 = 0) (fun l => wt l.1) θ w),
      ∃ v : G.1 w, ∀ (l : Λ) (m : M),
        (∀ i j : ℕ, k ≤ i + j → l - (i • Sgen + j • qgen) ∉ Ct) →
        x.val (l, 0) m = (φ w v).val (l, 0) m :=
    fun w k x => (hCapp w k).1 x
  have hreflect : ∀ (w : ℤ) (k : ℕ) (v : G.1 w),
      (∀ (l : Λ) (m : M), (∀ i j : ℕ, k ≤ i + j → l - (i • Sgen + j • qgen) ∉ Ct) →
        (φ w v).val (l, 0) m = 0) → v ∈ G.2.1 w k :=
    fun w k v => (hCapp w k).2 v
  have hE : ∀ w : ℤ, ∃ E : ℕ → Submodule ℂ (fourierTargetPositivePiece (ComplexPoint Xt.over)
        Λ J (fun l => l.1 ∈ Ct ∧ l.2 = 0) (fun l => wt l.1) θ w),
      (∀ k v, v ∈ E k ↔ ∀ (l : Λ × ℤ) (m : M),
        (∀ i j : ℕ, k ≤ i + j → l.1 - (i • Sgen + j • qgen) ∉ Ct) → v.val l m = 0) ∧
      Antitone E ∧ (∀ v, (∀ k, v ∈ E k) → v = 0) ∧
      ∀ x : ℕ → fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J
          (fun l => l.1 ∈ Ct ∧ l.2 = 0) (fun l => wt l.1) θ w,
        (∀ n, x (n + 1) - x n ∈ E n) →
          ∃ y : fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J
            (fun l => l.1 ∈ Ct ∧ l.2 = 0) (fun l => wt l.1) θ w, ∀ n, y - x n ∈ E n :=
    fun w => fourierChamberLevels_complete Ct Sgen qgen hsCt hqCt hCfinE wt θ w
  exact fourierBlowupEquiv_assembly (far := fun k l => ∀ i j : ℕ, k ≤ i + j →
      l - (i • Sgen + j • qgen) ∉ Ct) (fun l h => h.2) φ hφ hdense hreflect hlevelD hE

end HodgeAtoms
