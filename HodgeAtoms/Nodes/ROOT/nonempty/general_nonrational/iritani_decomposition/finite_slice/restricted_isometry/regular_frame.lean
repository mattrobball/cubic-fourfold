module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.basis.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.frame_expansion
public import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns.homogeneous_input_repr
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.carrier_words

public noncomputable section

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
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- The zero-shift words of homogeneous Kirwan lifts span the blowup projection
over the chamber scalars. The same words give the homogeneous input witnesses. -/
theorem finiteSlice_regular_frame
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g) (N : ℕ) :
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
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let Ct := lat.2.1.2.2
    let wt := lat.1.2.2.2
    let incl (l : Λ) : Λ × ℤ := (l,0)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let chamber (l : Λ × ℤ) := l.1 ∈ Ct ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ QW
    let chamberDegree (l : Λ × ℤ) := wt l.1
    let lauDegree (l : Λ × ℤ) := wt l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ)
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
      let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
      let tower (w : ℤ) : TauCeti.ModuleTower ℂ := TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
      ∀ (maps : FourierProjectionMaps G
        (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (bulk degree))
        (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent lauDegree (bulk degree))
        (fourierTargetPositivePiece (ComplexPoint Z.over) Λ J laurent lauDegree (bulk degree)) r),
      CompletedFourierProjections X I r hr codimension g ω h N b degree P maps →
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (K : Type) [Fintype K] (β : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
        (lifts : K → H) (deg : K → ℕ),
        (∀ i, lifts i = DirectSum.of _ (deg i) ((lifts i) (deg i))) →
        (∀ i, β i = DirectSum.of _ (deg i)
          (ConcreteCategory.hom (kirwanMapXTilde h (deg i)) ((lifts i) (deg i)))) →
        let embed (w : ℤ) : (G.1 w) →ₗ[ℂ] (tower w).lim :=
          TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
        ∃ word : ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → G.1 d,
          (∀ d v, ∃ R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ω,
            let p (δ : D) (m : J →₀ ℕ) :=
              if δ = 0 ∧ m = 0 then
                Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (b.repr (DirectSum.of _ d v))
              else 0
            MasterFourierHomogeneousInput X I r hr codimension g ω N b degree d p R ∧
              (word d v).val = masterShiftedFourierWord X I r hr codimension g ω 0 0 R) ∧
          ∀ w (t : (tower w).lim),
            ∃ c : K → Λ → (J →₀ ℕ) → Polynomial ℂ,
              (∀ i, FourierChamberScalarWeight Ct wt (bulk degree) (w - deg i) (c i)) ∧
              ∃ value : K → (Λ × ℤ) → (J →₀ ℕ) →
                  Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ),
                (∀ i, ∃ scalar, FourierCoefficientReindex incl (c i) scalar ∧
                  FourierChamberScalarAction (bulk degree) scalar
                    (maps.blowup (deg i) (embed (deg i) (word (deg i) ((lifts i) (deg i))))).val (value i)) ∧
                (maps.blowup w t).val = ∑ i, value i := by
  intro F A H J bulk Λ D lat QW Ct wt incl Xt Z chamber laurent chamberDegree lauDegree
  intro b degree P G tower maps hMaps hb K instK β lifts deg hl hk embed
  let _ : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let _ : ModObj (T).X W[X.over,I] := g.action
  let _ : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let _ : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  let frame : MasterEquivariantFrame X I g N := ⟨b, degree, hb⟩
  choose R hRinput using fun (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)) =>
    exists_masterFourierHomogeneousInput_of_repr X I r hr codimension g ω frame d v
  have hmem : ∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)),
      masterShiftedFourierWord X I r hr codimension g ω 0 0 (R d v) ∈ G.1 d := by
    intro d v
    refine (mem_masterFourierSourceFiltration_carrier X I r hr codimension g ω N
      frame.basis frame.degree (d : ℤ) _).mpr (Submodule.subset_span ?_)
    refine ⟨0, R d v, ⟨fourierInputOfReprHomogeneous frame.basis v, ?_⟩, by simp⟩
    rw [show (d : ℤ) - 2 * ((r : ℤ) - 1) * ((0 : ℕ) : ℤ) = (d : ℤ) by push_cast; ring]
    exact hRinput d v
  let word : ∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)), G.1 d :=
    fun d v => ⟨masterShiftedFourierWord X I r hr codimension g ω 0 0 (R d v), hmem d v⟩
  have hw : ∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)),
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree d
        (fun (δ : D) (m : J →₀ ℕ) => if δ = 0 ∧ m = 0 then
          Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (b.repr (DirectSum.of _ d v))
          else 0) (R d v) := by
    intro d v
    let D0 := effectiveNumericalCurveClasses (W[X.over, I]).hom
    have hpEq : fourierInputOfReprHomogeneous (D := D0) (J := Fin N ×ₗ ℕ) frame.basis v =
        (fun (δ : D0) (m : (Fin N ×ₗ ℕ) →₀ ℕ) => if δ = 0 ∧ m = 0 then
          Finsupp.mapDomain (fun i => (i, (0 : ℕ)))
            (frame.basis.repr (DirectSum.of _ d v)) else 0) := by
      funext δ m
      unfold fourierInputOfReprHomogeneous
      by_cases h : δ = 0 ∧ m = 0 <;> simp [h]
    exact hpEq ▸ hRinput d v
  refine ⟨word, fun d v => ⟨R d v, hw d v, rfl⟩, ?_⟩
  refine finiteSlice_frame_expansion X I r hr codimension g ω h N b degree P maps hMaps
    K β lifts deg ?_ ?_ (fun i => R (deg i) ((lifts i) (deg i)))
      (fun i => word (deg i) ((lifts i) (deg i))) ?_
  · intro i n hn
    constructor
    · conv_lhs => rw [hl i]
      exact DirectSum.of_eq_of_ne _ _ _ hn
    · rw [hk i]
      exact DirectSum.of_eq_of_ne _ _ _ hn
  · intro i
    rw [hk i]
    symm
    exact DirectSum.of_eq_same (β := fun q =>
      ↥(TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
        (TopCat.of (ComplexPoint Xt.over)) q)) (deg i)
      (ConcreteCategory.hom (kirwanMapXTilde h (deg i)) ((lifts i) (deg i)))
  · intro i
    refine ⟨?_, rfl⟩
    have hv := hw (deg i) ((lifts i) (deg i))
    rw [← hl i] at hv
    exact hv

end HodgeAtoms
