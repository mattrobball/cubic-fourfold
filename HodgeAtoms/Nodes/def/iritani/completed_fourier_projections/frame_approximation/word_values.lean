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
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.reindex
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.injective_maximal
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_rho
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_rho.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear


import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_unique
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.center_unique
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_rho.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.primary_zero
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.injective
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation.images_unique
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

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials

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


/-- Two solution values with the same output and the same primary parameter agree,
given an energy functional with the maximal-variant hypotheses. -/
@[blueprint "completed_fourier_projections_frame_approximation_sol_inj"]
theorem completedFourierProjections_frame_approximation_sol_inj
    {Y : SmoothProjectiveComplexVariety} {L J : Type} [AddCommGroup L] [LinearOrder J]
    (bulk : J → ℤ) (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (ρ : L × (J →₀ ℕ) →+ ℝ) (h0 : exponent 0 = 0)
    (hexp : ∀ d, d ≠ 0 → 0 < ρ (exponent d, 0))
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ) (hc : character 0 = 1)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ : ∀ l m, τ l m ≠ 0 → (l = 0 ∧ m = 0) ∨ 0 < ρ (l, m))
    (v₁ v₂ : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (o₁ o₂ : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hodd : ∀ l m, (∃ j, Odd (bulk j) ∧ 1 < m j) → (v₁ - v₂) l m = 0)
    (hmin : ∀ l m, (v₁ - v₂) l m ≠ 0 → ∃ l₀ m₀, (v₁ - v₂) l₀ m₀ ≠ 0 ∧
      ∀ l' m', (v₁ - v₂) l' m' ≠ 0 → ρ (l₀, m₀) ≤ ρ (l', m'))
    (hsol₁ : OrdinaryFourierSolutionValue Y bulk exponent character τ v₁ o₁)
    (hsol₂ : OrdinaryFourierSolutionValue Y bulk exponent character τ v₂ o₂)
    (hout : o₁ = o₂) :
    v₁ = v₂ := by
  classical
  have hdiff : OrdinaryFourierSolutionValue Y bulk exponent character τ (v₁ - v₂)
      (fun _ _ _ => 0) := by
    have h := ordinaryFourierSolutionValue_add Y bulk exponent character τ hsol₁
      (ordinaryFourierSolutionValue_smul Y bulk exponent character τ (-1) hsol₂)
    have e1 : v₁ + (-1 : ℂ) • v₂ = v₁ - v₂ := by
      funext l m
      simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, sub_eq_add_neg]
    have e2 : o₁ + (-1 : ℂ) • o₂ = (fun _ _ _ => 0) := by
      funext l m z
      simp [hout, Pi.add_apply, Pi.smul_apply]
    rwa [e1, e2] at h
  by_cases hne : ∃ l m, (v₁ - v₂) l m ≠ 0
  · obtain ⟨Nb, bB, degB, hdegB⟩ := exists_homogeneousBasis_ordinaryCohomologyRing Y
    have hzero := ordinaryFourierSolutionValue_eq_zero_of_order_maximal Y ρ bulk exponent
      h0 hexp character hc Nb bB degB hdegB τ hτ (v₁ - v₂) hodd hmin hdiff
    exact sub_eq_zero.mp hzero
  · push_neg at hne
    exact sub_eq_zero.mp (funext fun l => funext fun m => hne l m)

/-- Given any homogeneous input and any good values of its Fourier images, the word rule of
the completed projections holds with those values. -/
@[blueprint "completed_fourier_projections_frame_approximation_word_values"]
theorem completedFourierProjections_frame_approximation_word_values (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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

      ∀ (w : ℤ) (p : pos) (R : rat), input w p R →
      ∀ (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
        (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
        (cz : Fin (r-1) → (Λ × ℤ) → M → ℤ →
          OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
        (vx : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
        (vt : Λ → M → Polynomial
          (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
        (uz : Fin (r-1) → (Λ × ℤ) → M →
          Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
        MasterFourierImages X I r hr codimension g M (slice R) bx bt cz →
        MasterFourierFlatEquations X I r hr codimension g h θ w (slice R) bx bt cz →
        (∀ l m, l ∉ lat.2.1.2.1 → vx l m = 0) →
        (∀ l m, l ∉ Ct → vt l m = 0) →
        (∀ (j : Fin (r-1)) (l : Λ × ℤ) (m : M), l.1 ∉ QW → uz j l m = 0) →
        (∀ (j : Fin (r-1)) (l : Λ) (m : M), ∃ low : ℤ, ∀ kk < low, uz j (l, kk) m = 0) →
        (∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) → vx l m = 0) →
        (∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) → vt l m = 0) →
        (∀ (j : Fin (r-1)) (l : Λ × ℤ) (m : M),
          (∃ a, Odd (θ a) ∧ 1 < m a) → uz j l m = 0) →
        OrdinaryFourierSolutionValue X θ ex.1 (fun _ => 1) P.source.primary vx bx →
        OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary vt bt →
        (∀ j, OrdinaryFourierSolutionValue Z θ ex.2.2
          (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
          (P.center j).primary (uz j) (cz j)) →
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
              (projZ a total t).val) := by
  intro F A H J bulk Λ L D lat QW Ct wt coord x y Sgen qgen s stride ampPower sub
    incl la Xt Z ex M pos rat V word slice chamber laurent chamberDegree lauDegree
    low b one degree hb1 hbdeg P hP θ input G tower embed XT XB ZB maps projT
    projB projZ hmaps w p R hinput bx bt cz vx vt uz himages hflat hsuppX hsuppT houtZ hlowZ
    hoddXv hoddTv hoddZv hsolX hsolT hsolZ
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  have hstride_all := frameApprox_stride_eq (r := (r : ℤ)) (by exact_mod_cast hr)
  have hstride_ne : stride ≠ 0 := hstride_all.2.1
  have hstride_ge : 1 ≤ stride := hstride_all.2.2.1
  have hs0 : ((s : ℕ) : ℤ) ≠ 0 := hstride_all.2.2.2.2
  have hla_inj : Function.Injective la := blowupSubstitution_pair_injective s hs0
  have hincl_inj : Function.Injective incl := fun a b hab => congrArg Prod.fst hab
  have hκ : ∀ a : Fin (r - 1), ((qAmplitude r : ℂ) * qPhase r a.val) ≠ 0 := by
    intro a
    apply mul_ne_zero
    · have hpos : (0 : ℝ) < Real.sqrt ((r : ℝ) - 1) := by
        apply Real.sqrt_pos.mpr
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      rw [qAmplitude_def]
      exact_mod_cast inv_ne_zero (ne_of_gt hpos)
    · rw [qPhase_def]
      exact Complex.exp_ne_zero _
  obtain ⟨-, -, bx0, bt0, cz0, vx0, vt0, uz0, himages0, -, hsuppX0, hsuppT0, hsolX0,
    hsolT0, hsolZ0, hword0⟩ := hmaps w p R hinput
  obtain ⟨hbxeq, hbteq, hczeq⟩ :=
    completedFourierProjections_frame_approximation_images_unique X I r hr codimension g
      M (slice R) bx bt cz bx0 bt0 cz0 himages himages0
  obtain ⟨hv00, hT00, hB00, hZ00⟩ := hword0 0 0
  let δ0 : Λ := (0 : ℕ) • Sgen + (0 : ℕ) • qgen
  have hδ0 : δ0 = (0 : Λ) := by
    show ((0 : ℕ) • Sgen + (0 : ℕ) • qgen) = (0 : Λ)
    simp
  have hinclδ0_inj : Function.Injective (fun l : Λ => incl (l + δ0)) :=
    hincl_inj.comp (fun a b hab => add_right_cancel hab)
  have hlaδ0_inj : Function.Injective (fun l : Λ => la (l + δ0)) :=
    hla_inj.comp (fun a b hab => add_right_cancel hab)
  have hmemT := (mem_fourierTargetPositivePiece_iff.mp (projT _ (embed _ ⟨_, hv00⟩)).property).1
  have hmemB := (mem_fourierTargetPositivePiece_iff.mp (projB _ (embed _ ⟨_, hv00⟩)).property).1
  have hoddvt0 : ∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) → vt0 l m = 0 := by
    intro l m hm
    exact frameApprox_eq_zero_of_reindex_apply_eq_zero hinclδ0_inj hT00
      (hmemT (incl (l + δ0)) m (Or.inr hm))
  have hoddvx0 : ∀ l m, (∃ j, Odd (θ j) ∧ 1 < m j) → vx0 l m = 0 := by
    intro l m hm
    exact frameApprox_eq_zero_of_reindex_apply_eq_zero hlaδ0_inj hB00
      (hmemB _ m (Or.inr hm))
  have hinjZ0δ : Function.Injective (fun l : Λ × ℤ =>
      (l.1 + sub.1 δ0,
        stride * l.2 + ampPower + sub.2 δ0)) := by
    rintro ⟨l1, k1⟩ ⟨l2, k2⟩ h
    exact Prod.ext (add_right_cancel (congrArg Prod.fst h))
      (mul_left_cancel₀ hstride_ne
        (add_right_cancel (add_right_cancel (congrArg Prod.snd h))))
  have houtuz0 : ∀ (a : Fin (r - 1)) (l : Λ × ℤ) (m : M), l.1 ∉ QW → uz0 a l m = 0 := by
    intro a l m hl
    refine frameApprox_smul_eq_zero_of_reindex_apply_eq_zero hinjZ0δ (hκ a) (hZ00 a) ?_
    refine (mem_fourierTargetPositivePiece_iff.mp (projZ a _ (embed _ ⟨_, hv00⟩)).property).1 _ m (Or.inl ?_)
    show ¬(l.1 + sub.1 δ0 ∈ QW)
    rw [hδ0]
    simp only [map_zero, add_zero]
    exact hl
  have hoddvuz0 : ∀ (a : Fin (r - 1)) (l : Λ × ℤ) (m : M),
      (∃ j, Odd (θ j) ∧ 1 < m j) → uz0 a l m = 0 := by
    intro a l m hm
    exact frameApprox_smul_eq_zero_of_reindex_apply_eq_zero hinjZ0δ (hκ a) (hZ00 a)
      ((mem_fourierTargetPositivePiece_iff.mp (projZ a _ (embed _ ⟨_, hv00⟩)).property).1 _ m (Or.inr hm))
  have hlowuz0 : ∀ (a : Fin (r - 1)) (l : Λ) (m : M),
      ∃ low : ℤ, ∀ kk < low, uz0 a (l, kk) m = 0 := by
    intro a l m
    obtain ⟨b, hb⟩ := (mem_fourierTargetPositivePiece_iff.mp (projZ a _ (embed _ ⟨_, hv00⟩)).property).2.1 (l + sub.1 δ0) m
    refine ⟨min 0 (b - ampPower - sub.2 δ0), fun kk hk => ?_⟩
    have hk0 : kk < 0 := lt_of_lt_of_le hk (min_le_left _ _)
    have hkb : kk < b - ampPower - sub.2 δ0 :=
      lt_of_lt_of_le hk (min_le_right _ _)
    have hle : stride * kk ≤ kk := by
      have hprod : 0 ≤ (stride - 1) * (-kk) := mul_nonneg (by omega) (by omega)
      nlinarith [hprod]
    have hlt : stride * kk + ampPower + sub.2 δ0 < b := by
      omega
    exact frameApprox_smul_eq_zero_of_reindex_apply_eq_zero hinjZ0δ (hκ a) (hZ00 a) (hb _ hlt)
  have hvt_eq : vt0 = vt := by
    have hdiff : OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary
        (vt0 - vt) (fun _ _ _ => 0) := by
      have h := ordinaryFourierSolutionValue_add Xt θ ex.2.1 (fun _ => 1) P.blowup.primary
        hsolT0 (ordinaryFourierSolutionValue_smul Xt θ ex.2.1 (fun _ => 1) P.blowup.primary
          (-1) hsolT)
      have e1 : vt0 + (-1 : ℂ) • vt = vt0 - vt := by
        funext l m
        simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, sub_eq_add_neg]
      have e2 : bt0 + (-1 : ℂ) • bt = (fun _ _ _ => 0) := by
        funext l m z
        simp [Pi.add_apply, Pi.smul_apply, hbteq]
      rwa [e1, e2] at h
    have hzero : vt0 - vt = fun _ _ => 0 := by
      exact masterFourierBlowupValue_eq_zero X I r hr codimension g ω N θ P (vt0 - vt)
        (fun l m hl => by
          rw [Pi.sub_apply, Pi.sub_apply]
          rcases hl with hl | hl
          · rw [(hsuppT0 l m hl).1, hsuppT l m hl, sub_self]
          · rw [hoddvt0 l m hl, hoddTv l m hl, sub_self]) hdiff
    exact sub_eq_zero.mp hzero
  have hframe : GeometricFourierUnitFactorization X I r hr codimension g N
      (⟨b, degree, hbdeg⟩ : MasterEquivariantFrame X I g N).basis one
      (⟨b, degree, hbdeg⟩ : MasterEquivariantFrame X I g N).degree P := hP
  have hPcen : ∀ (a : Fin (r - 1)) (k : ℤ), k ≤ 0 → (P.center a).primary (0, k) 0 = 0 :=
    fun a k hk => GeometricFourierUnitFactorization.center_primary_eq_zero_of_nonpos
      X I r hr codimension g ⟨b, degree, hbdeg⟩ one P hframe a k hk
  have huz_eq : ∀ a, uz0 a = uz a := by
    intro a
    have hdiff : OrdinaryFourierSolutionValue Z θ ex.2.2
        (fun d => Complex.exp (hScalar r a.val * ((ex.2.2 d).2 : ℂ))) (P.center a).primary
        (uz0 a - uz a) (fun _ _ _ => 0) := by
      have h := ordinaryFourierSolutionValue_add Z θ ex.2.2
        (fun d => Complex.exp (hScalar r a.val * ((ex.2.2 d).2 : ℂ))) (P.center a).primary
        (hsolZ0 a)
        (ordinaryFourierSolutionValue_smul Z θ ex.2.2
          (fun d => Complex.exp (hScalar r a.val * ((ex.2.2 d).2 : ℂ))) (P.center a).primary
          (-1) (hsolZ a))
      have e1 : uz0 a + (-1 : ℂ) • uz a = uz0 a - uz a := by
        funext l m
        simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, sub_eq_add_neg]
      have e2 : cz0 a + (-1 : ℂ) • cz a = (fun _ _ _ => 0) := by
        funext l m z
        have hca : cz a = cz0 a := by rw [hczeq]
        simp [Pi.add_apply, Pi.smul_apply, hca]
      rwa [e1, e2] at h
    have hchar : (fun d => Complex.exp (hScalar r a.val * ((ex.2.2 d).2 : ℂ))) 0 = 1 := by
      have hex0 : ex.2.2 0 = 0 := (masterFourierCenterExponent_ne_zero X I r hr codimension g).2
      show Complex.exp (hScalar r a.val * ((ex.2.2 0).2 : ℂ)) = 1
      rw [hex0]
      simp only [Prod.snd_zero, Int.cast_zero, mul_zero, Complex.exp_zero]
    have hzero : uz0 a - uz a = fun _ _ => 0 := by
      exact masterFourierCenterValue_eq_zero X I r hr codimension g ω N θ P a
        (hPcen a) _ hchar (uz0 a - uz a)
        (fun l m hl => by
          rw [Pi.sub_apply, Pi.sub_apply]
          rcases hl with hl | hl
          · rw [houtuz0 a l m hl, houtZ a l m hl, sub_self]
          · rw [hoddvuz0 a l m hl, hoddZv a l m hl, sub_self])
        (fun l m => by
          obtain ⟨low1, hl1⟩ := hlowuz0 a l m
          obtain ⟨low2, hl2⟩ := hlowZ a l m
          refine ⟨min low1 low2, fun kk hk => ?_⟩
          rw [Pi.sub_apply, Pi.sub_apply, hl1 kk (lt_of_lt_of_le hk (min_le_left _ _)),
            hl2 kk (lt_of_lt_of_le hk (min_le_right _ _)), sub_self]) hdiff
    exact sub_eq_zero.mp hzero
  have hvx_eq : vx0 = vx := by
    have hP0 : P.source.primary 0 0 = 0 :=
      (geometricFourierUnitFactorization_primary_zero X I r hr codimension g ω N
        b one degree hbdeg P hP).1
    obtain ⟨ρ, hρexp, hρτ, hρmin, -⟩ :=
      exists_masterFourierBaseOrder X I r hr codimension g ω N θ P hP0
    have hexp1 : ∀ d : effectiveNumericalCurveClasses X.structureMap,
        ex.1 d = (d.val, (0 : Fin 3 → ℤ)) :=
      fun d => masterFourierNovikovExponents_fst_apply X I r hr codimension g d
    refine completedFourierProjections_frame_approximation_sol_inj θ ex.1 ρ ?_ ?_
      (fun _ => 1) rfl P.source.primary ?_ vx0 vx bx0 bx ?_ ?_ hsolX0 hsolX hbxeq.symm
    · rw [hexp1]
      rfl
    · intro d hd
      rw [hexp1]
      exact hρexp d hd
    · intro l m hlm
      exact Or.inr (hρτ l m hlm)
    · intro l m hm
      rw [Pi.sub_apply, Pi.sub_apply, hoddvx0 l m hm, hoddXv l m hm, sub_self]
    · intro l m hlm
      exact hρmin _ (fun l' m' hl' => by
        rw [Pi.sub_apply, Pi.sub_apply, (hsuppX0 l' m' hl').1, hsuppX l' m' hl', sub_self]) l m hlm
  intro i j
  obtain ⟨hv, hT, hB, hZ⟩ := hword0 i j
  refine ⟨hv, ?_, ?_, ?_⟩
  · rw [hvt_eq] at hT
    exact hT
  · rw [hvx_eq] at hB
    exact hB
  · intro a
    have hZa := hZ a
    rw [huz_eq a] at hZa
    exact hZa

end HodgeAtoms
