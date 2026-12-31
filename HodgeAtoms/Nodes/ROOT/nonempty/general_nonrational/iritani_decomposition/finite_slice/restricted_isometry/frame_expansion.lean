module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.basis.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.determined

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
/-- The blowup projection expands in the specified homogeneous frame over
any finite index type, independently of the choice in the basis theorem. -/
theorem finiteSlice_frame_expansion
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
      ∀ (K : Type) [Fintype K] (β : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
        (lifts : K → H) (deg : K → ℕ),
        (∀ i n, n ≠ deg i → (lifts i) n = 0 ∧ (β i) n = 0) →
        (∀ i, ConcreteCategory.hom (kirwanMapXTilde h (deg i)) ((lifts i) (deg i)) =
          (β i) (deg i)) →
        let embed (w : ℤ) : (G.1 w) →ₗ[ℂ] (tower w).lim :=
          TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
        let p (i : K) (d : D) (m : J →₀ ℕ) : (Fin N × ℕ) →₀ A :=
          if d = 0 ∧ m = 0 then Finsupp.mapDomain (fun a => (a, 0)) (b.repr (lifts i)) else 0
        ∀ (R : K → (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ω)
          (v : ∀ i, G.1 (deg i)),
          (∀ i, MasterFourierHomogeneousInput X I r hr codimension g ω N b degree (deg i) (p i)
              (R i) ∧
            (v i).val = masterShiftedFourierWord X I r hr codimension g ω 0 0 (R i)) →
          ∀ w (t : (tower w).lim),
            ∃ c : K → Λ → (J →₀ ℕ) → Polynomial ℂ,
              (∀ i, FourierChamberScalarWeight Ct wt (bulk degree) (w - deg i) (c i)) ∧
              ∃ value : K → (Λ × ℤ) → (J →₀ ℕ) →
                  Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ),
                (∀ i, ∃ scalar, FourierCoefficientReindex incl (c i) scalar ∧
                  FourierChamberScalarAction (bulk degree) scalar
                    (maps.blowup (deg i) (embed (deg i) (v i))).val (value i)) ∧
                (maps.blowup w t).val = ∑ i, value i := by
  intro F A H J bulk Λ D lat QW Ct wt incl Xt Z chamber laurent chamberDegree lauDegree
  intro b degree P G tower maps hMaps K instK β lifts deg hdeg hkir embed p R v hv w t
  let e := Fintype.equivFin K
  obtain ⟨R',v',hv',hex⟩ := completedFourierProjections_basis X I r hr codimension g ω h N
    b degree P maps hMaps (Fintype.card K) (β.reindex e) (lifts ∘ e.symm) (deg ∘ e.symm)
    (by simpa only [Function.comp_apply, Module.Basis.reindex_apply] using
      fun i => hdeg (e.symm i))
    (by simpa only [Function.comp_apply, Module.Basis.reindex_apply] using
      fun i => hkir (e.symm i))
  have he (i : Fin (Fintype.card K)) : v' i = v (e.symm i) := by
    have hR := masterFourierHomogeneousInput_determined X I r hr codimension g ω N
      b degree _ _ _ _ _ (hv' i).1 (hv (e.symm i)).1
    apply Subtype.ext
    exact (hv' i).2.trans ((congrArg (masterShiftedFourierWord X I r hr codimension g ω 0 0)
      hR).trans (hv (e.symm i)).2.symm)
  obtain ⟨c,⟨hc,value,hval,hsum⟩,-⟩ := hex w t
  refine ⟨fun i => c (e i), ?_, fun i => value (e i), ?_, ?_⟩
  · intro i
    simpa only [Function.comp_apply, e.symm_apply_apply] using hc (e i)
  · intro i
    have hvi := hval (e i)
    rw [he] at hvi
    exact Eq.mp (congrArg (fun j : K =>
      ∃ scalar, FourierCoefficientReindex incl (c (e i)) scalar ∧
        FourierChamberScalarAction (bulk degree) scalar
          (maps.blowup (deg j) (embed (deg j) (v j))).val (value (e i)))
      (e.symm_apply_apply i)) hvi
  · exact hsum.trans (Equiv.sum_comp e value).symm

end HodgeAtoms
