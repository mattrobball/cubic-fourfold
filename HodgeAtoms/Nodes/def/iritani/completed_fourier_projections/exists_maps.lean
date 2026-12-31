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
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.level_zero
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.chamber_level_bound
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.series_support
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_extension
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.center_extension
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.shift
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values
import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations.of_images
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.support
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api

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
/-- There are linear maps from the completed source filtration to the three targets that follow the
word rule, detect the filtration on the blowup and are continuous. -/
@[blueprint "completed_fourier_projections_exists_maps"]
theorem completedFourierProjections_exists_maps (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
      ∃ maps : FourierProjectionMaps G XT XB ZB r,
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
                  (projZ a total t).val) ∧
        (∀ (w : ℤ) (n : ℕ) (t : (tower w).lim) (v : G.1 w),
          TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) n v =
              (tower w).limπ n t ↔
            ∀ (l : Λ) (m : M), (∀ i j : ℕ, n ≤ i + j → l - (i • Sgen + j • qgen) ∉ Ct) →
              (projT w t).val (l, 0) m = (projT w (embed w v)).val (l, 0) m) ∧
        (∀ (w : ℤ) (n : ℕ), ∀ t : (tower w).lim, ∃ v : G.1 w,
          TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) n v =
              (tower w).limπ n t ∧
            ∀ (l : Λ) (m : M), (∀ u ∈ G.2.1 w n, ∀ k : ℤ, (projB w (embed w u)).val (l, k) m = 0) →
              ∀ k : ℤ, (projB w t).val (l, k) m = (projB w (embed w v)).val (l, k) m) ∧
        (∀ (a : Fin (r-1)) (w : ℤ) (n : ℕ), ∀ t : (tower w).lim, ∃ v : G.1 w,
          TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) n v =
              (tower w).limπ n t ∧
            ∀ (l : Λ) (m : M), (∀ u ∈ G.2.1 w n, ∀ k : ℤ, (projZ a w (embed w u)).val (l, k) m = 0) →
              ∀ k : ℤ, (projZ a w t).val (l, k) m = (projZ a w (embed w v)).val (l, k) m) ∧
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
              ∀ j, (projZ j w (embed w v)).val (l.val,t) m = 0)) : Prop) := by
  refine fun b one degree hone hdeg P hP => ?_
  have hT := masterFourierSourceFiltration_exists_blowup_equiv X I r hr codimension g ω N b one
    degree hone hdeg P hP
  have hB := masterFourierSourceFiltration_exists_base_extension X I r hr codimension g ω N b one
    degree hone hdeg P hP
  have hZ := masterFourierSourceFiltration_exists_center_extension X I r hr codimension g ω N b one
    degree hone hdeg P hP
  have hS := masterFourierHomogeneousInput_shift X I r hr codimension g ω N b degree hdeg
  have hV := masterFourierHomogeneousInput_values X I r hr codimension g ω N b one degree hone
    hdeg P hP
  have hanti := (masterFourierSourceFiltration X I r hr codimension g ω N b degree).2.2
  obtain ⟨ΦT, hTword, hTnear⟩ := hT
  obtain ⟨ΦB, hBword, hBcut, hBnear⟩ := hB
  choose ΦZ hZword hZcut hZnear using hZ
  refine ⟨⟨ΦT, ΦB, ΦZ⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- the word rule and the values of the inputs
    refine fun w p R hR => ?_
    obtain ⟨vx0, vt0, uz0, -, hval⟩ := hV
    obtain ⟨bx, bt, cz, vx, vt, uz, him, hsx, hst, hsz, hgx, hgt, hgz, -⟩ := hval w p R hR
    have hx := polynomialSeries_support_and_weight hgx
    have ht := polynomialSeries_support_and_weight hgt
    have hcone := masterFourierNovikovExponents_mem_cones X I r hr codimension g
    have hbx := ordinaryFourierSolutionValue_support X hcone.1
      (fun l m hl => (P.source.support l m (Or.inl hl)).1) hx.1 hsx
    have hbt := ordinaryFourierSolutionValue_support _ hcone.2.1
      (fun l m hl => (P.blowup.support l m (Or.inl hl)).1) ht.1 hst
    have hflat := masterFourierFlatEquations_of_images X I r hr codimension g h
      (fun a : Fin N ×ₗ ℕ => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)) w _ bx bt cz him
    have hshift := hS w p R hR
    refine ⟨hshift.1, hshift.2, bx, bt, cz, vx, vt, uz, ?_⟩
    with_reducible
      refine ⟨him, hflat, ?_, ?_, hsx, hst, hsz, fun i j => ?_⟩
    · exact hbx
    · exact hbt
    obtain ⟨hv, h1⟩ := hTword w p R bt vt hR ⟨⟨bx, cz, him⟩, hst, ht.1, ht.2⟩ i j
    obtain ⟨hv2, h2⟩ := hBword w p R bx vx hR ⟨⟨bt, cz, him⟩, hsx, hx.1, hx.2⟩ i j
    with_reducible refine ⟨hv, h1, h2, fun a => ?_⟩
    have hz := polynomialSeries_support_and_weight (hgz a).1
    obtain ⟨hv3, h3⟩ := hZword a w p R (cz a) (uz a) hR
      ⟨⟨bx, bt, cz, rfl, him⟩, hsz a, hz.1, (hgz a).2, hz.2⟩ i j
    with_reducible exact h3
  · with_reducible exact hTnear
  · with_reducible exact fun w n t => hBnear w t n
  · with_reducible exact fun a w n t => hZnear a w t n
  · -- continuity
    intro ωcut e he hfin energy w cut
    obtain ⟨kT, hkT⟩ := fourierChamber_level_bound _ _ _
      (equivariantCurveLattice_chamber_generators ℂ X.over I r hr codimension _ g).2.2.1
      (equivariantCurveLattice_chamber_generators ℂ X.over I r hr codimension _ g).2.2.2
      (fun h0 => by simpa using congrFun (congrArg Prod.snd h0) 2)
      (fun h0 => by simpa using congrFun (congrArg Prod.snd h0) 1) e he cut
    obtain ⟨kB, hkB⟩ := hBcut ωcut w cut
    choose kZ hkZ using fun a => hZcut a ωcut w cut
    refine ⟨max kT (max kB (Finset.univ.sup kZ)), fun v hv => ⟨fun l _ hl m _ => ?_,
      fun l hl m hm t => ⟨?_, fun a => ?_⟩⟩⟩
    · have hv0 := hanti w (le_max_left _ _) hv
      have hfar := hkT l hl
      let CtS := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.2
      with_reducible
        exact completedMap_value_eq_zero_of_mem_level
          (far := fun k l => ∀ i j : ℕ, k ≤ i + j →
            l - (i • ((0, ![0,0,1]) : N₁[X.over] × (Fin 3 → ℤ)) + j • (0, ![0,1,-1])) ∉ CtS)
          (hanti w) (ΦT w) (fun t v => hTnear w kT t v) hv0 l m hfar
    · have hv0 := hanti w ((le_max_left _ _).trans (le_max_right _ _)) hv
      with_reducible exact hkB v hv0 l hl m hm.1 hm.2 t
    · have hv0 := hanti w (((Finset.le_sup (Finset.mem_univ a)).trans
        (le_max_right _ _)).trans (le_max_right _ _)) hv
      with_reducible exact hkZ a v hv0 l hl m hm.1 hm.2 t

end HodgeAtoms
