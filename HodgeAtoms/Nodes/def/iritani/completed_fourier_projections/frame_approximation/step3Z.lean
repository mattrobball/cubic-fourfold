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
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.reindex
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import HodgeAtoms.Nodes.«def».iritani.fourier_degreewise_adic_tower.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations.of_images
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation.word_values
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation.reindex_support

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
/-- The Z step for the frame elements: the step3Z projection reindexing
of the unshifted word of each frame lift, from the step-one package and the
support, low-degree and odd-vanishing properties of the frame values. -/theorem completedFourierProjections_frame_approximation_frame_elements_step3Z (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
          ∀ (FVx : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
            (FVt : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
            (FVz : Fin K → Fin (r - 1) → (Λ × ℤ) → M →
              Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
            (R : Fin K → rat) (v : ∀ i, G.1 (deg i))
            (bx : ∀ i, Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
            (bt : ∀ i, Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
            (cz : ∀ i, Fin (r - 1) → (Λ × ℤ) → M → ℤ →
              OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
            (∀ i, input (deg i) (p i) (R i) ∧ (v i).val = word 0 0 (R i) ∧
              MasterFourierImages X I r hr codimension g M (slice (R i)) (bx i) (bt i)
                (cz i) ∧
              MasterFourierFlatEquations X I r hr codimension g h θ (deg i) (slice (R i))
                (bx i) (bt i) (cz i) ∧
              (∀ l m, l ∉ lat.2.1.2.1 → FVx i l m = 0) ∧
              (∀ l m, l ∉ Ct → FVt i l m = 0) ∧
              OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary
                (FVx i) (bx i) ∧
              OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary
                (FVt i) (bt i) ∧
              ∀ j, OrdinaryFourierSolutionValue Z θ ex.2.2
                (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
                (P.center j).primary (FVz i j) (cz i j)) →
            (∀ i (j : Fin (r - 1)) (l : Λ × ℤ) (m : M), l.1 ∉ QW → FVz i j l m = 0) →
            (∀ i (j : Fin (r - 1)) (l : Λ) (m : M),
              ∃ low : ℤ, ∀ kk < low, FVz i j (l, kk) m = 0) →
            (∀ i l m, (∃ j, Odd (θ j) ∧ 1 < m j) → FVx i l m = 0) →
            (∀ i l m, (∃ j, Odd (θ j) ∧ 1 < m j) → FVt i l m = 0) →
            (∀ i (j : Fin (r - 1)) (l : Λ × ℤ) (m : M),
              (∃ a, Odd (θ a) ∧ 1 < m a) → FVz i j l m = 0) →
          ∀ i, ∀ a, FourierCoefficientReindex
          (fun l : Λ × ℤ => (l.1, stride * l.2 + ampPower))
          (fun l m => ((qAmplitude r : ℂ) * qPhase r a.val) • FVz i a l m)
          (projZ a (deg i) (embed (deg i) (v i))).val : Prop) := by
  intro F A H J bulk Λ L D lat QW Ct wt coord x y Sgen qgen s stride ampPower sub
    incl la Xt Z ex M pos rat V word slice chamber laurent chamberDegree lauDegree
    low b one degree hb1 hbdeg P hP θ input G tower embed XT XB ZB maps projT
    projB projZ hmaps K β lifts deg hlifts hkir p FVx FVt FVz R v bx bt cz hR houtZall
    hlowZall hoddXall hoddTall hoddZall i
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  obtain ⟨hinput, hval, himages, hflat, hsuppX, hsuppT, hsolX, hsolT, hsolZ⟩ := hR i
  have hsolXw : OrdinaryFourierSolutionValue X
      (fun a : J => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ))
      (masterFourierNovikovExponents X I r hr codimension g).1 (fun _ => 1)
      P.source.primary (FVx i) (bx i) := by
    exact hsolX
  have hsolTw : OrdinaryFourierSolutionValue Xt
      (fun a : J => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ))
      (masterFourierNovikovExponents X I r hr codimension g).2.1 (fun _ => 1)
      P.blowup.primary (FVt i) (bt i) := by
    exact hsolT
  have hsolZw : ∀ jj, OrdinaryFourierSolutionValue Z
      (fun a : J => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ))
      (masterFourierNovikovExponents X I r hr codimension g).2.2
      (fun d => Complex.exp (hScalar r jj.val *
        (((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 : ℂ)))
      (P.center jj).primary (FVz i jj) (cz i jj) := by
    exact hsolZ
  have houtZ := houtZall i
  have hlowZ := hlowZall i
  have hoddFVx_i := hoddXall i
  have hoddFVt_i := hoddTall i
  have hoddFVz_i := hoddZall i
  obtain ⟨hv, hT, hB, hZ⟩ := by
    with_reducible
    exact completedFourierProjections_frame_approximation_word_values X I r hr codimension g ω h N
      b one degree hb1 hbdeg P hP maps hmaps (deg i) (p i) (R i) hinput (bx i)
      (bt i) (cz i) (FVx i) (FVt i) (FVz i) himages hflat hsuppX hsuppT houtZ hlowZ
      hoddFVx_i hoddFVt_i hoddFVz_i hsolXw hsolTw hsolZw 0 0
  simp (zeta := false) only [zero_smul, zero_nsmul, zero_add, sub_self, map_zero, add_zero] at hv hZ
  have hsub : (⟨word 0 0 (R i), hv⟩ : G.1 (deg i)) = v i :=
    Subtype.ext hval.symm
  intro a
  have proj_embed_congr : ∀ {w w' : ℤ} (hw : w = w') (x : G.1 w) (y : G.1 w'),
      x.val = y.val → projZ a w (embed w x) ≍ projZ a w' (embed w' y) := by
    intro w w' hw x y hxy
    subst hw
    have hxy' : x = y := Subtype.ext hxy
    subst hxy'
    exact HEq.rfl
  rw [← hsub]
  convert hZ a using 2
  · simp only [zero_nsmul, zero_add, map_zero, add_zero]
    rfl
  · exact proj_embed_congr (by simp) _ _ rfl

end HodgeAtoms
