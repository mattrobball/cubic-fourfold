module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.exists_maps
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.scalar_linear
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.basis_clause
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading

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
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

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

private theorem exists_transport_eq {α : Type*} {β : α → Type*} {a b : α} (h : a = b) (y : β b) :
    ∃ x : β a, h ▸ x = y := by
  subst h
  exact ⟨y, rfl⟩

/-- For the actual modules, coefficient rings and transforms of `master_data`
and the normalized factors of `normalized_cone_factorization`, with
`M = ℂ[𝔮]M₀`, `m = (S, yS⁻¹)` and `M̂ = ⊕_w lim_n (M / m^n M)_w` as in the
parent `fourier_construction`: at each total degree `w` and target cutoff
`cut` in ample energy (`ω`, `e`), chamber mode (`Ct`) and bulk length
(`low cut`), there is a source cutoff `k` such that the images of
`(m^k M)_w` — the level `G.2.1 w k` of `masterFourierSourceFiltration`,
embedded in the degreewise quotient tower — under
`A = M_X̃(T)⁻¹F_X̃M_W` (`maps.blowup`), `B = M_X(t)⁻¹F_XM_W` (`maps.base`)
and `C_j = M_Z(σ_j)⁻¹𝔮^{ρ/((r−1)z)}𝓕_jM_W` (`maps.center j`) lie in the
target cutoff: every chamber coefficient of `A` with `e l < cut` and bulk
index `m` of length `< cut`, and every Laurent coefficient of `B` and each
`C_j` with `energy l < cut` and bulk index `m` of length `< cut`, vanishes.
Thus `A`, `B`, `C_j`, already maps out of the degreewise completion
`tower w |>.lim` into their stated `fourierTargetPositivePiece` coefficient
rings, extend continuously to `M̂`; the `low cut` bulk-length bound and the
finite-sublevel condition on `e` are the coefficient finiteness before any
rearrangement of the stationary sums, at fixed total degree `w`, not
ungraded `m`-adic continuity after `𝔮`-inversion. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.degreewise_completion_continuity"]
theorem degreewiseCompletionContinuity (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (h : DegenerationHyperplaneClasses g)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) :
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
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let Ct := lat.2.1.2.2
    let wt := lat.1.2.2.2
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Zv := (masterCenterNormalData X I r hr codimension).1
    let chamber (l : Λ × ℤ) := l.1 ∈ Ct ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ QW
    let chamberDegree (l : Λ × ℤ) := wt l.1
    let lauDegree (l : Λ × ℤ) := wt l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
        GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
        (∃ maps : FourierProjectionMaps (masterFourierSourceFiltration X I r hr codimension g ω N b degree)
            (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (bulk degree))
            (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent lauDegree (bulk degree))
            (fourierTargetPositivePiece (ComplexPoint Zv.over) Λ J laurent lauDegree (bulk degree)) r,
          CompletedFourierProjections X I r hr codimension g ω h N b degree P maps) ∧
        ∀ (maps : FourierProjectionMaps (masterFourierSourceFiltration X I r hr codimension g ω N b degree)
            (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (bulk degree))
            (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent lauDegree (bulk degree))
            (fourierTargetPositivePiece (ComplexPoint Zv.over) Λ J laurent lauDegree (bulk degree)) r),
          CompletedFourierProjections X I r hr codimension g ω h N b degree P maps →
          let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
          let tower (w : ℤ) : TauCeti.ModuleTower ℂ :=
            TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
          let embed (w : ℤ) : (G.1 w) →ₗ[ℂ] (tower w).lim :=
            TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
          let projT := maps.blowup
          let projB := maps.base
          let projZ := maps.center
          let low (cut : ℕ) (m : J →₀ ℕ) := m.sum (fun _ a => a) < cut ∧ ∀ j ∈ m.support, j.2 < cut
          ∀ (e : Λ →+ ℝ), (∀ l ∈ Ct, l ≠ 0 → 0 < e l) →
            (∀ t : ℝ, {l : Λ | l ∈ Ct ∧ e l < t}.Finite) →
            let energy := masterEffectiveEnergy X.over I r hr codimension g
              (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
            ∀ w (cut : ℕ), ∃ k, ∀ v : G.1 w, v ∈ G.2.1 w k →
              (∀ l ∈ Ct, e l < cut → ∀ m, low cut m → (projT w (embed w v)).val (l, 0) m = 0) ∧
              (∀ l : QW, energy l < cut → ∀ m, low cut m → ∀ t : ℤ,
                (projB w (embed w v)).val (l.val, t) m = 0 ∧
                ∀ j, (projZ j w (embed w v)).val (l.val, t) m = 0) := by
  refine fun b one degree hone hdeg P hP => ⟨?_, fun maps hmaps => ?_⟩
  · obtain ⟨maps, h2, h3, h4, h5, h6⟩ := completedFourierProjections_exists_maps X I r hr
      codimension g ω h N b one degree hone hdeg P hP
    refine ⟨maps, ?_, ?_, ?_, ?_, ?_⟩
    · with_reducible
        exact exists_masterFourierHomogeneousInput X I r hr codimension g ω N b degree hdeg
    · -- `(h2 :)` compares the two large types once instead of twice.
      with_reducible exact (h2 :)
    · with_reducible
        exact completedFourierProjections_scalar_linear X I r hr codimension g ω h N b
          one degree hone hdeg P hP maps h2 h3 h4 h5 h6
    · with_reducible exact h6
    · with_reducible
        exact completedFourierProjections_basis_expansion X I r hr codimension g ω h N
          b one degree hone hdeg P hP maps h2 h3
  · refine fun e he hfin => ?_
    obtain ⟨ωcut, hω⟩ := exists_transport_eq
      (β := fun Y : Scheme => AmpleRealDivisorClass Y) (masterBlowup_left X.over I) ω
    subst hω
    obtain ⟨-, -, -, h4, -⟩ := hmaps
    have h5 := h4 ωcut e he hfin
    clear h4
    -- Reduce applied functions first: then the two sides agree without unfolding.
    beta_reduce at h5 ⊢
    exact h5

end HodgeAtoms
