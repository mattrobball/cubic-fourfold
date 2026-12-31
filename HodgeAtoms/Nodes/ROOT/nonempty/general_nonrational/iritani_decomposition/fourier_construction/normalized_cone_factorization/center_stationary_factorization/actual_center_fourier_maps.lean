module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_center_fourier_factorization
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_datum

public section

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

/-- For every actual `X, Z, r, W` and center coefficient homomorphism of the master
data, with `r ≥ 2`, there exists an actual-center Fourier factorization datum `data`
(the pair `(σ_j, u_j / q_j)` on each branch `j : Fin (r - 1)`, `0 ≤ j ≤ r - 2`, with
`J_W = M_W(θ) 1` and `𝓕_j` the actual formal stationary transform
of its fixed-center restriction, through the normalized center transform and the
branch transform of `MasterCenterFourierIdentity`) such that for each `j`, `σ_j` is homogeneous of
degree two and `z`-independent (its `primary` coefficients carry no polynomial
`z` variable), `u_j / q_j` homogeneous of degree zero (the `regular` coefficients),
with `u_j` itself the `q_j`-scaled, amplitude-reindexed regular factor fed to
`MasterCenterFourierIdentity` (homogeneously of degree `-r`, as in the datum),
satisfies `𝔮^(ρ/((r-1)z)) 𝓕_j(J_W) = M_Z(σ_j) u_j` there (with `M_Z` the actual
fundamental solution after the center coefficient homomorphism), and at
`Q_W = θ = 0` has `σ_j = h_j + O(𝔮^(-1/(r-1)))` and
`u_j = q_j (1 + O(𝔮^(-1/(r-1))))`, coefficientwise in the nonpositive ramified
powers. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.actual_center_fourier_maps"]
theorem actualCenterFourierMaps
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) {N : ℕ}
    (frame : MasterEquivariantFrame X I g N) :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    ∃ (data : IritaniActualCenterFourierFactorization X I r hr codimension g frame),
      ∀ (j : Fin (r - 1)),
      (∀ d m n, ((data.factors j).primary d m) n ≠ 0 →
        (n : ℤ) + (lat.1.2.2.2 d.1 - 2 * d.2) +
          m.sum (fun a e => (e : ℤ) * (2 - (frame.degree (ofLex a).1 : ℤ) -
            2 * ((ofLex a).2 : ℤ))) = 2) ∧
      (∀ d m k n, ((data.factors j).regular d m).coeff k n ≠ 0 →
        (n : ℤ) + 2 * (k : ℤ) + (lat.1.2.2.2 d.1 - 2 * d.2) +
          m.sum (fun a e => (e : ℤ) * (2 - (frame.degree (ofLex a).1 : ℤ) -
            2 * ((ofLex a).2 : ℤ))) = 0) ∧
      (∀ k : ℤ, k ≤ 0 → (data.factors j).primary (0, k) 0 =
        if k = 0 then masterCenterBranchShift X I r hr codimension j else 0) ∧
      (∀ k : ℤ, k ≤ 0 → (data.factors j).regular (0, k) 0 =
        if k = 0 then 1 else 0) ∧
      MasterCenterFourierIdentity X I r hr codimension g frame
        (fun j => centerRamifiedReindex r hr 0 (data.factors j).primary)
        (fun j => centerRamifiedReindex r hr (centerAmplitudePower r hr) (fun x m =>
          (Complex.ofReal (qAmplitude r) * qPhase r j.val) •
            (data.factors j).regular x m)) := by
  obtain ⟨data⟩ := nonempty_iritaniActualCenterFourierFactorization X I r hr codimension g frame
  exact ⟨data, fun j => ⟨(data.factors j).primary_degree, (data.factors j).regular_degree,
    data.primary_initial j, data.regular_initial j, data.factorization⟩⟩

end HodgeAtoms
