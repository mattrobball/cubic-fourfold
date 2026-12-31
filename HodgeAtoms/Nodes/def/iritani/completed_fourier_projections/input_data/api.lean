module

public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
import all HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections

public noncomputable section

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
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- From `CompletedFourierProjections`, every homogeneous dressed input `R` admits shifted inputs,
Fourier images, ordinary solution values, and coefficient reindexing for the completed projections. -/
theorem completedFourierProjections_input_data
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
    let word : L → ℤ → rat → (L → M → LocalizedBorelLoopCohomology F ℂ) :=
      @masterShiftedFourierWord X I _ _ r hr codimension g ω M
    let slice (R : rat) (d : D) (m : M) : LocalizedBorelLoopCohomology F ℂ :=
      (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff (coord d)
    let chamber (l : Λ × ℤ) := l.1 ∈ Ct ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ QW
    let chamberDegree (l : Λ × ℤ) := wt l.1
    let lauDegree (l : Λ × ℤ) := wt l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ)
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
      let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
      let tower (w : ℤ) : TauCeti.ModuleTower ℂ := TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
      let embed (w : ℤ) : (G.1 w) →ₗ[ℂ] (tower w).lim := TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
      ∀ (maps : FourierProjectionMaps G
        (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (bulk degree))
        (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent lauDegree (bulk degree))
        (fourierTargetPositivePiece (ComplexPoint Z.over) Λ J laurent lauDegree (bulk degree)) r),
      CompletedFourierProjections X I r hr codimension g ω h N b degree P maps →
      ∀ (w : ℤ) (p : pos) (R : rat),
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
        (∃ p' R', MasterFourierHomogeneousInput X I r hr codimension g ω N b degree (w+2) p' R' ∧
          word 0 1 R = word 0 0 R') ∧
        (∃ p' R', MasterFourierHomogeneousInput X I r hr codimension g ω N b degree (w+2) p' R' ∧
          word x (-1) R = word 0 0 R') ∧
        ∃ bx bt cz vx vt, ∃ uz : Fin (r-1) → (Λ × ℤ) → M →
            Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
          MasterFourierImages X I r hr codimension g M (slice R) bx bt cz ∧
          MasterFourierFlatEquations X I r hr codimension g h (bulk degree) w (slice R) bx bt cz ∧
          (∀ l m, l ∉ lat.2.1.2.1 → vx l m = 0 ∧ ∀ z, bx l m z = 0) ∧
          (∀ l m, l ∉ Ct → vt l m = 0 ∧ ∀ z, bt l m z = 0) ∧
          OrdinaryFourierSolutionValue X (bulk degree) ex.1 (fun _ => 1) P.source.primary vx bx ∧
          OrdinaryFourierSolutionValue Xt (bulk degree) ex.2.1 (fun _ => 1) P.blowup.primary vt bt ∧
          (∀ j, OrdinaryFourierSolutionValue Z (bulk degree) ex.2.2
            (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
            (P.center j).primary (uz j) (cz j)) ∧
          ∀ i j : ℕ,
            let δ := i • Sgen + j • qgen
            let total := w + wt δ
            let v := word (j • y) ((i : ℤ)-j) R
            ∃ hv : v ∈ G.1 total,
              let t := embed total ⟨v,hv⟩
              FourierCoefficientReindex (fun l => incl (l+δ)) vt (maps.blowup total t).val ∧
              FourierCoefficientReindex (fun l => la (l+δ)) vx (maps.base total t).val ∧
              ∀ a, FourierCoefficientReindex
                (fun l : Λ × ℤ => (l.1 + sub.1 δ, stride * l.2 + ampPower + sub.2 δ))
                (fun l m => ((qAmplitude r : ℂ) * qPhase r a.val) • uz a l m)
                (maps.center a total t).val := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b degree P _ _ _ maps hMaps w p R hIn
  have hreindex : ∀ {D L M A : Type} [AddCommMonoid A]
      {e₁ e₂ : D → L} {v₁ v₂ : D → M → A} {o₁ o₂ : L → M → A},
      FourierCoefficientReindex e₁ v₁ o₁ → e₁ = e₂ → v₁ = v₂ → o₁ = o₂ →
      FourierCoefficientReindex e₂ v₂ o₂ := by
    rintro _ _ _ _ _ _ _ _ _ _ _ h rfl rfl rfl
    exact h
  obtain ⟨h1, h2, bx, bt, cz, vx, vt, uz, hImg, hFlat, hvx, hvt, hX, hXt, hZ, hRe⟩ := hMaps.2.1 w p R hIn
  refine ⟨h1, h2, bx, bt, cz, vx, vt, uz, hImg, hFlat, hvx, hvt, hX, hXt, hZ, fun i j => ?_⟩
  obtain ⟨hv, hB, hX', hZ'⟩ := hRe i j
  refine ⟨hv, ?_, ?_, fun a => ?_⟩
  · exact hreindex hB rfl rfl (by congr 1)
  · exact hreindex hX' rfl rfl (by congr 1)
  · exact hreindex (hZ' a) rfl rfl (by congr 1)
end HodgeAtoms
