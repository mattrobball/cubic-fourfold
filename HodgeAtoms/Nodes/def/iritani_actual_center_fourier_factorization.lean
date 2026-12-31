module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_center_fourier_identity
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
public import Mathlib.Topology.Instances.ZMod

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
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
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- An actual-center Fourier factorization datum. On branch `j` the factor pair consists of
`σ_j` and `u_j / q_j`, with coefficients in the Novikov and bulk variables and in powers of
`t_Z`. The branch identity is `𝔮^(ρ/((r-1)z)) F_j(J_W) = M_Z(σ_j) u_j`, in powers of
`𝔮^(-1/𝔰)`; the constant coefficient `h_j` of `σ_j` enters `M_Z` by a convergent sum. -/
@[blueprint "def.iritani_actual_center_fourier_factorization"]
structure IritaniActualCenterFourierFactorization (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) {N : ℕ}
    (frame : MasterEquivariantFrame X I g N) where
  /-- The pair `(σ_j, u_j / q_j)` on each branch, homogeneous of degrees two and zero. -/
  factors :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    Fin (r - 1) → FourierChartFactors (ComplexPoint Zover[X.over,I])
      ((N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (Fin N ×ₗ ℕ)
      ((lat.2.1.1 : Set _) ×ˢ (Set.univ : Set ℤ)) (fun d => lat.1.2.2.2 d.1 - 2 * d.2)
      (fun a => 2 - (frame.degree (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ))
  /-- At `Q_W = θ = 0`, `σ_j = h_j + O(t_Z)`. -/
  primary_initial : ∀ j (k : ℤ), k ≤ 0 →
    (factors j).primary (0, k) 0 =
      if k = 0 then masterCenterBranchShift X I r hr codimension j else 0
  /-- At `Q_W = θ = 0`, `u_j = q_j (1 + O(t_Z))`. -/
  regular_initial : ∀ j (k : ℤ), k ≤ 0 →
    (factors j).regular (0, k) 0 = if k = 0 then 1 else 0
  /-- The factorization of the full branch transform of the actual equivariant J-function. -/
  factorization : MasterCenterFourierIdentity X I r hr codimension g frame
    (fun j => centerRamifiedReindex r hr 0 (factors j).primary)
    (fun j => centerRamifiedReindex r hr (centerAmplitudePower r hr) (fun x m =>
      (Complex.ofReal (qAmplitude r) * qPhase r j.val) • (factors j).regular x m))

end HodgeAtoms
