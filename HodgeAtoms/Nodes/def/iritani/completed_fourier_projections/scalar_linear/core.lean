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
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.scalar_linear.energy
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.scalar_linear.hcutchoice
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.scalar_linear.assembly_targets
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.scalar_linear.lattice
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.projection
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.projection_rho_zero
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.substitution_finite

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

/-- The master blowup carries an ample real class. -/
private theorem completedFourierProjections_scalar_linear_masterBlowup_ample (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) :
    Nonempty (AmpleRealDivisorClass (W[X.over,I]).left) :=
  ⟨masterBlowup_left X.over I ▸ ω⟩

/-- The exponents of the two chamber generators lie in the blowup chamber cone. -/
private theorem completedFourierProjections_scalar_linear_shift_mem (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    ((0, ![0,0,1]) : N₁[X.over] × (Fin 3 → ℤ)) ∈
        (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.2 ∧
      ((0, ![0,1,-1]) : N₁[X.over] × (Fin 3 → ℤ)) ∈
        (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.2 :=
  (equivariantCurveLattice_chamber_generators ℂ X.over I r hr codimension _ g).2.2

open scoped Classical in
/-- The completed projections that follow the word rule, detect the filtration on the blowup and are
continuous are compatible with multiplication by chamber scalars. -/
@[blueprint "HodgeAtoms.completedFourierProjections_scalar_linear_core"]
theorem completedFourierProjections_scalar_linear_core (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
    exact ∀ (degree : Fin N → ℕ),
      let θ := bulk degree
      ∀ G : (Σ' (carrier : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (carrier w)),
        ∀ w, Antitone (levels w)),
      let tower (w : ℤ) : TauCeti.ModuleTower ℂ := TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
      let embed (w : ℤ) : (G.1 w) →ₗ[ℂ] (tower w).lim := TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
      let XT := fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree θ
      let XB := fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent lauDegree θ
      let ZB := fourierTargetPositivePiece (ComplexPoint Z.over) Λ J laurent lauDegree θ
      ∀ maps : FourierProjectionMaps G XT XB ZB r,
        let projT := maps.blowup
        let projB := maps.base
        let projZ := maps.center
        (∃ (K : ℕ) (β : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
          (deg : Fin K → ℕ) (v : ∀ i, G.1 (deg i)),
          (∀ i, (projT (deg i) (embed (deg i) (v i))).val (0, 0) 0 = Polynomial.C (β i)) ∧
          (∀ i n, n ≠ deg i → (β i) n = 0) ∧
            ∀ (w : ℤ) (y : G.1 w) (k : ℕ), ∃ y' : G.1 w, y - y' ∈ G.2.1 w k ∧
              ∃ c : Fin K → Λ → M → Polynomial ℂ,
                (∀ i, FourierChamberScalarWeight Ct wt θ (w - deg i) (c i)) ∧
                ∃ (cT cLa : Fin K → (Λ × ℤ) → M → Polynomial ℂ),
                  (∀ i, FourierCoefficientReindex incl (c i) (cT i) ∧
                    FourierCoefficientReindex la (c i) (cLa i)) ∧
                  (∃ value : Fin K → (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ),
                    (∀ i, FourierChamberScalarAction θ (cT i) (projT (deg i) (embed (deg i) (v i))).val (value i)) ∧
                    (projT w (embed w y')).val = ∑ i, value i) ∧
                  (∃ value : Fin K → (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ),
                    (∀ i, FourierChamberScalarAction θ (cLa i) (projB (deg i) (embed (deg i) (v i))).val (value i)) ∧
                    (projB w (embed w y')).val = ∑ i, value i) ∧
                  ∀ a, ∃ value : Fin K → (Λ × ℤ) → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
                    (∀ i, FourierChamberScalarAction θ (cLa i) (projZ a (deg i) (embed (deg i) (v i))).val (value i)) ∧
                    (projZ a w (embed w y')).val = ∑ i, value i) →
        (∀ (w : ℤ) (n : ℕ) (t : (tower w).lim) (v : G.1 w),
          TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) n v =
              (tower w).limπ n t ↔
            ∀ (l : Λ) (m : M), (∀ i j : ℕ, n ≤ i + j → l - (i • Sgen + j • qgen) ∉ Ct) →
              (projT w t).val (l, 0) m = (projT w (embed w v)).val (l, 0) m) →
        (∀ (w : ℤ) (n : ℕ), ∀ t : (tower w).lim, ∃ v : G.1 w,
          TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) n v =
              (tower w).limπ n t ∧
            ∀ (l : Λ) (m : M), (∀ u ∈ G.2.1 w n, ∀ k : ℤ, (projB w (embed w u)).val (l, k) m = 0) →
              ∀ k : ℤ, (projB w t).val (l, k) m = (projB w (embed w v)).val (l, k) m) →
        (∀ (a : Fin (r-1)) (w : ℤ) (n : ℕ), ∀ t : (tower w).lim, ∃ v : G.1 w,
          TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) n v =
              (tower w).limπ n t ∧
            ∀ (l : Λ) (m : M), (∀ u ∈ G.2.1 w n, ∀ k : ℤ, (projZ a w (embed w u)).val (l, k) m = 0) →
              ∀ k : ℤ, (projZ a w t).val (l, k) m = (projZ a w (embed w v)).val (l, k) m) →
        (∀ (ωcut : AmpleRealDivisorClass (W[X.over,I]).left)
            (e : Λ →+ ℝ), (∀ l ∈ Ct, l ≠ 0 → 0 < e l) →
          (∀ t : ℝ, {l : Λ | l ∈ Ct ∧ e l < t}.Finite) →
          let energy := masterEffectiveEnergy X.over I r hr codimension g
            (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g)
            (masterBlowup_left X.over I ▸ ωcut)
          ∀ w (cut : ℕ), ∃ k, ∀ v : G.1 w, v ∈ G.2.1 w k →
            (∀ l ∈ Ct, e l < cut → ∀ m, low cut m → (projT w (embed w v)).val (l,0) m = 0) ∧
            (∀ l : QW, energy l < cut → ∀ m, low cut m → ∀ t : ℤ,
              (projB w (embed w v)).val (l.val,t) m = 0 ∧
              ∀ j, (projZ j w (embed w v)).val (l.val,t) m = 0)) →
        (∀ u (c : Λ → M → Polynomial ℂ), FourierChamberScalarWeight Ct wt θ u c →
          ∃ cT cLa, FourierCoefficientReindex incl c cT ∧ FourierCoefficientReindex la c cLa ∧
            ∀ w (v : (tower w).lim), ∃ cv : (tower (u+w)).lim,
              FourierChamberScalarAction θ cT (projT w v).val (projT (u+w) cv).val ∧
              FourierChamberScalarAction θ cLa (projB w v).val (projB (u+w) cv).val ∧
              ∀ j, FourierChamberScalarAction θ cLa (projZ j w v).val (projZ j (u+w) cv).val) : Prop) := by
  intro F A H J bulk Λ L D lat QW Ct wt coord x y Sgen qgen s stride ampPower sub incl la Xt Z ex M pos rat
    V word slice chamber laurent chamberDegree lauDegree low degree θ G tower embed XT XB ZB maps projT projB
    projZ hframe hdetect hcontB hcontZ hcut u c hc
  have hgen := completedFourierProjections_scalar_linear_shift_mem X I r hr codimension g
  have hS1 : Sgen ∈ Ct := by with_reducible_and_instances exact hgen.1
  have hq1 : qgen ∈ Ct := by with_reducible_and_instances exact hgen.2
  have hs0 : Sgen ≠ 0 := (by with_reducible_and_instances exact (masterFourierShiftVectors_ne_zero _).1)
  have hq0 : qgen ≠ 0 := (by with_reducible_and_instances exact (masterFourierShiftVectors_ne_zero _).2)
  have hlam : ∀ l, wt (sub.1 l) + sub.2 l * (if Even (r : ℤ) then -2 else -1) = wt l :=
    (by with_reducible_and_instances exact masterFourierSubstitution_weight X I r hr codimension g)
  have hE : ∀ (l : Λ) (B : ℤ), {d | d ∈ Ct ∧ wt d ≤ B ∧ l - sub.1 d ∈ QW}.Finite :=
    (by with_reducible_and_instances exact masterFourierChamber_substitution_finite X I r hr codimension g)
  have hen : ∃ e : Λ →+ ℝ, (∀ l ∈ Ct, l ≠ 0 → 0 < e l) ∧
      ∀ t : ℝ, {l | l ∈ Ct ∧ e l < t}.Finite :=
    (by with_reducible_and_instances exact completedFourierProjections_scalar_linear_energy X I r hr codimension g ω)
  have hlow : ∃ energy : QW →+ ℝ,
      (∀ (l : QW) (m : M), ∃ cut : ℕ, energy l < (cut : ℝ) ∧ low cut m) ∧
      ∀ e : Λ →+ ℝ, (∀ l ∈ Ct, l ≠ 0 → 0 < e l) →
        (∀ t : ℝ, {l : Λ | l ∈ Ct ∧ e l < t}.Finite) →
        ∀ (w : ℤ) (cut : ℕ), ∃ k, ∀ v : G.1 w, v ∈ G.2.1 w k →
          (∀ l ∈ Ct, e l < cut → ∀ m, low cut m → (projT w (embed w v)).val (l,0) m = 0) ∧
          (∀ l : QW, energy l < cut → ∀ m, low cut m → ∀ t : ℤ,
            (projB w (embed w v)).val (l.val,t) m = 0 ∧
            ∀ j, (projZ j w (embed w v)).val (l.val,t) m = 0) :=
    (by
      obtain ⟨ω'⟩ := completedFourierProjections_scalar_linear_masterBlowup_ample X I ω
      refine ⟨_, ?_, hcut ω'⟩
      with_reducible_and_instances exact completedFourierProjections_scalar_linear_hcutchoice X I r hr codimension g _ N)
  obtain ⟨energy, hcutchoice, hcut'⟩ := hlow
  clear hcut hgen
  clear slice coord word ex x y stride ampPower rat pos
  have key := completedFourierProjections_scalar_linear_assembly_targets (instJ := inferInstanceAs (LinearOrder (Lex (Fin N × ℕ)))) (Ct := Ct) (QW := QW) (wt := wt)
    (theta := θ) (sub1 := sub.1) (sub2 := sub.2) (Sgen := Sgen) (qgen := qgen)
    (ε := if Even (r : ℤ) then -2 else -1) (XT := XT) (XB := XB) (ZB := ZB) rfl rfl rfl maps
    (by with_reducible_and_instances exact hframe) hen hS1 hq1 hs0 hq0 hlam hE (by with_reducible_and_instances exact hdetect)
    (by with_reducible_and_instances exact hcontB) (by with_reducible_and_instances exact hcontZ) energy low hcutchoice (by with_reducible_and_instances exact hcut') u c hc
  obtain ⟨cT, cLa, h1, h2, h3⟩ := key
  refine ⟨cT, cLa, ?_, ?_, ?_⟩
  · with_reducible_and_instances exact h1
  · with_reducible_and_instances exact h2
  · intro w v
    have h4 := h3 w v
    clear h3
    obtain ⟨cv, a, b, d⟩ := h4
    refine ⟨cv, ?_, ?_, ?_⟩
    · with_reducible_and_instances exact a
    · with_reducible_and_instances exact b
    · intro j
      have dj := d j
      clear d
      with_reducible_and_instances exact dj

end HodgeAtoms
