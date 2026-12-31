module

public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.bulk_derivative
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.bulk_derivative.input_derivative
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.carrier_words

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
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
/-- The three bulk covariant derivatives of a homogeneous word are projections
of the same source element, without a choice of approximating sequence. -/
theorem finiteSlice_bulk_projected_derivative (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let stride : ℤ := (s : ℤ) / ((r : ℤ)-1)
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
    let chamber (l : Λ × ℤ) := l.1 ∈ Ct ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ QW
    let chamberDegree (l : Λ × ℤ) := wt l.1
    let lauDegree (l : Λ × ℤ) := wt l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    exact ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
      GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
      let θ := bulk degree
      let input : ℤ → pos → rat → Prop := MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
      let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
      let XT := fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree θ
      let XB := fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent lauDegree θ
      let ZB := fourierTargetPositivePiece (ComplexPoint Z.over) Λ J laurent lauDegree θ
      ∀ maps : FourierProjectionMaps G XT XB ZB r,
        CompletedFourierProjections X I r hr codimension g ω h N b degree P maps →
        ∀ (w : ℤ) (p : pos) (R : rat) (a : J), input w p R →
          ∀ (t : G.1 w), t.val = word 0 0 R →
          ∃ t' : G.1 (w + 2 - θ a),
          (∀ {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
            (deg : Fin K → ℕ), (∀ i, ∃ e, c i = DirectSum.of _ (deg i) e) →
            ∀ B cor, OrdinaryFundamentalSolutionInputs X B cor →
            ∀ τ, FourierCoefficientReindex la P.source.primary τ →
              (maps.baseValue _ t') =
                bulkVPrime X θ (fun d => la (ex.1 d)) (fun _ => 1) c deg B cor τ
                  (maps.baseValue w t) a) ∧
          (∀ {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
            (deg : Fin K → ℕ), (∀ i, ∃ e, c i = DirectSum.of _ (deg i) e) →
            ∀ B cor, OrdinaryFundamentalSolutionInputs Xt B cor →
            ∀ τ, FourierCoefficientReindex incl P.blowup.primary τ →
              (maps.blowupValue _ t') =
                bulkVPrime Xt θ (fun d => incl (ex.2.1 d)) (fun _ => 1) c deg B cor τ
                  (maps.blowupValue w t) a) ∧
          ∀ j : Fin (r - 1), let scale (l : Λ × ℤ) : Λ × ℤ := (l.1, stride * l.2)
          (∀ {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
            (deg : Fin K → ℕ), (∀ i, ∃ e, c i = DirectSum.of _ (deg i) e) →
            ∀ B cor, OrdinaryFundamentalSolutionInputs Z B cor →
            ∀ τ, FourierCoefficientReindex scale (P.center j).primary τ →
              (maps.centerValue j _ t') =
                bulkVPrime Z θ (fun d => scale (ex.2.2 d)) (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ))) c deg B cor τ
                  (maps.centerValue j w t) a)) := by
  intro F A H J bulk Λ L D lat QW Ct wt s stride sub incl la Xt Z ex M pos rat V word
    chamber laurent chamberDegree lauDegree b one degree hone hdeg P hP θ input G XT XB ZB
    maps hmaps w p R a hR t ht
  have hb := masterFourierHomogeneousInput_bulk_derivative X I r hr codimension g ω N
  extract_lets +merge +useContext -descend at hb
  obtain ⟨p', R', hR', hs⟩ := hb b degree hdeg w p R a hR
  have hm : word 0 0 R' ∈ G.1 (w + 2 - θ a) := by
    refine (mem_masterFourierSourceFiltration_carrier X I r hr codimension g ω N
      b degree (w + 2 - θ a) _).mpr (Submodule.subset_span ?_)
    refine ⟨0, R', ⟨p', ?_⟩, by simp [word]⟩
    simpa only [Nat.cast_zero, mul_zero, sub_zero] using hR'
  let t' : G.1 (w + 2 - θ a) := ⟨word 0 0 R', hm⟩
  refine ⟨t', ?_⟩
  have hproj := completedFourierProjections_bulk_derivative X I r hr codimension g ω h N
  extract_lets +merge +useContext -descend at hproj
  exact hproj b one degree hone hdeg P hP maps hmaps w p p' R R' a hR hR' hs t t' ht rfl

end HodgeAtoms
