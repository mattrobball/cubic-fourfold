module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.normalized_center_cone_membership
public import HodgeAtoms.Nodes.«def».iritani_actual_center_fourier_factorization
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_laurent_series_substitution_public.centerLaurentSeriesSubstitutionSpec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.actual_center_fourier_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.center_pole_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.dressed_unit_fourier_images
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.solution_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.normalized_center_cone_membership.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Synonym
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.Order.CompleteLattice.PiLex
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Order.Completion

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct DirectSum
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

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

open scoped Classical in
/-- For every actual `X, Z, r, W` of the master data with `r ≥ 2`, the
coefficientwise `j`-th formal stationary transform `𝔽_j` of `J_W = M_W(θ)1`,
with the branch conventions of `def.iritani_center_monodromy_ramified_support`
and the compatible finite truncations, factors through the ordinary fundamental
solution of the center: `𝔮^(ρ/((r-1)z)) 𝔽_j(J_W) = M_Z(σ_j) u_j`, with `σ_j`
z-independent homogeneous of degree two, `u_j/q_j` homogeneous of degree zero,
`u_j` homogeneous of degree `-r`, and `σ_j = h_j + O(w)`,
`u_j = q_j (1 + O(w))` at `Q_W = θ = 0` (`w = 𝔮^(-1/(r-1))`; this is the datum
`IritaniActualCenterFourierFactorization`, whose `factorization` field is the
identity above for the actual fundamental solution `M_Z` read through the
center coefficient extension `Q_Z^d ↦ Q^(ι_*d) 𝔮^(-ρ·d/(r-1))`). The coefficient
family `cz` is the image family of the dressed unit series `f` in the frame (the
unit input at the basis vector `one` with `frame.basis one = 1`):
`MasterFourierImages ... f bx bt cz` for its two chamber images `bx, bt` — one
`cz` for every branch `j`, the coefficients of the same stationary transform
`𝔽_j(J_W)` (Iritani, Corollary Fourier_transform_JW and equation
Fourier_JW_for_Z, qcoh_monoidal.tex lines 1957-1965 and 2512-2524). The pole orders in `w` of `σ_j - h_j`, of
`u_j/q_j` and of the images of the curve classes of `Z` are bounded, at each curve class `l` and
bulk monomial `m`, by a function `bound l m` that vanishes at the origin and is superadditive on the
effective curve classes of `W` (not on the whole lattice: `ρ·d` can be negative). By the divisor
equation, with `η_j = σ_j - (r-1)λ_j·1` and `M_Z^[h_j]` the fundamental solution
after the substitution `Q_Z^d ↦ e^(h_j·d) Q_Z^d`, the normalized point
`z M_Z^[h_j](σ_j - h_j) (u_j/q_j)` is the value of the substituted fundamental
solution at the shifted pair. Normalized cone membership: for every actual
center frame, ample class, weight and bijective bulk enumeration
`jframe : Fin N ×ₗ ℕ → {a : ℕ // 0 < a}` with
`dseq (jframe idx) = frame.degree idx.1 + 2 * idx.2`, and for every
correlator/potential datum meeting the actual-input specifications of
`ordinaryGiventalConeRuling`, there is a coefficient extension `R'` of the
Novikov ring of `Z` (graded supercommutative, separated and complete in each
degree for a homogeneous ideal topology, with a cofinal filtration `Filt`),
a continuous degree-preserving extension `ext` of the Novikov ring to `R'`,
and a continuous degree- and parity-preserving injective map `φ` from `R'` into
`ℂ((w))[[Q_W,θ]]` (the cone-bulk graded completion over the Laurent graded
completion in `w = 𝔮^(-1/(r-1))`, with the degreewise Laurent topology: continuity
in each degree and at each level separately),
such that the `j`-twisted substituted center extension factors through `R'`:
`Q_Z^d ↦ exp(h_j·d) Q^(ι_*d) 𝔮^(-ρ·d/(r-1))`, with
`h_j·d = hScalar r j * (ρ·d)` cast to `ℂ` (the divisor-equation twist defining
`M_Z^[h_j]`; notes_decomposition.tex lines 409-417:
`M_Z(τ+h; Q_Z) = e^(h/z) M_Z(τ, Q_Z e^h)`), the coefficients of
`σ_j - h_j` and `u_j/q_j` (the families `τ'`, `v'` over `R'`, read at every
degree and quotient level against the monomials of the completion) lie in
`R'`, the coefficients of `σ_j - h_j` and of `u_j/q_j - 1` are topologically
nilpotent in `R'`, and the loop `pt` of `z M_Z^[h_j](σ_j - h_j)(u_j/q_j)`
(for `n ≥ 0` its coefficient of `z ^ n` is the coefficient of `z ^ (n - 1)` in
the solution value `cz` above) lies on the formal germ graph over `R'` for the transported potential
and in the second component of `actualGenusZeroGiventalCone` for `Z`
extended along `ext` with filtration `Filt`, with
`OrdinaryRulingAtCoefficients` over `R'` for the transported potential and
with `τ'`, `v'` of primary/unit shape, so `pt` lies on the ruling through
`z M_Z^[h_j](σ_j - h_j) 1`. The untranslated element `z M_Z(σ_j) u_j` is
the image under multiplication by `q_j e^(h_j/z)`; no membership of it in the
formal graph centred at `z·1` is asserted. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization"]
theorem centerStationaryFactorization (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N)
    (hone : frame.basis one = 1) :
    ∃ D : IritaniActualCenterFourierFactorization X I r hr codimension g frame,
      ∃ f bx bt cz,
        MasterFourierDressedSeries X I g N frame.basis frame.degree
          (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) (1 : Polynomial ℂ)
            else 0) f ∧
        MasterFourierImages X I r hr codimension g ((Fin N ×ₗ ℕ) →₀ ℕ) f bx bt cz ∧
      (∀ j : Fin (r - 1),
        ∃ bound : (N₁[X.over] × (Fin 3 → ℤ)) → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℕ,
          bound 0 0 = 0 ∧
          (∀ l ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
            ∀ l' ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
            ∀ m m', bound l m + bound l' m' ≤ bound (l + l') (m + m')) ∧
          (∀ l m k, k < -(bound l m : ℤ) →
            ((D.factors j).primary (l, k) m -
              (if (l, k) = (0, 0) ∧ m = 0 then
                masterCenterBranchShift X I r hr codimension j else 0)) = 0 ∧
            (D.factors j).regular (l, k) m = 0) ∧
          (∀ d, -(bound ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).1 0 : ℤ) ≤
            ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2) ∧
          (∀ k : ℤ, k ≤ 0 →
            ((D.factors j).primary (0, k) 0 -
              (if (0, k) = (0, 0) ∧ (0 : (Fin N ×ₗ ℕ) →₀ ℕ) = 0 then
                masterCenterBranchShift X I r hr codimension j else 0)) = 0 ∧
            (D.factors j).regular (0, k) 0 = if k = 0 then 1 else 0)) ∧
      (∀ j : Fin (r - 1),
        OrdinaryFourierSolutionValue
          (masterCenterNormalData X I r hr codimension).1
          (fun a => 2 - (frame.degree (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ))
          (masterFourierNovikovExponents X I r hr codimension g).2.2
          (fun d => Complex.exp
            (hScalar r j.val *
              (((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 : ℂ)))
          (fun x m => (D.factors j).primary x m -
            (if x = 0 ∧ m = 0 then
              masterCenterBranchShift X I r hr codimension j else 0))
          (D.factors j).regular (cz j)) ∧
      normalizedCenterConeMembership X I r hr codimension g frame.degree
        (fun j x m => (D.factors j).primary x m -
          (if x = 0 ∧ m = 0 then
            masterCenterBranchShift X I r hr codimension j else 0))
        (fun j => (D.factors j).regular) cz := by
  obtain ⟨D, -⟩ := actualCenterFourierMaps X I r hr codimension g frame
  obtain ⟨f, bx, bt, cz, hf, himages⟩ :=
    exists_centerStationaryDressedImages X I r hr codimension g frame one hone
  refine ⟨D, f, bx, bt, cz, hf, himages,
    exists_centerStationaryPoleBound X I r hr codimension g frame D,
    centerStationary_solutionValue X I r hr codimension g frame one hone D hf himages, ?_⟩
  exact normalizedCenterConeMembership_of_bound X I r hr codimension g frame D cz
    (exists_centerStationaryPoleBound X I r hr codimension g frame D)
    (centerStationary_solutionValue X I r hr codimension g frame one hone D hf himages)

end HodgeAtoms
