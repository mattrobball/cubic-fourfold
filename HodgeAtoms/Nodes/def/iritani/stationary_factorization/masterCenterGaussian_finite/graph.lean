module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.moments

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist_public.qrrNormalizedTwist
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class
public import Mathlib.RingTheory.LaurentSeries

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.geometric
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.factors
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.value
public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped Classical DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms
open QRR

section

variable (Z : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom]
    (𝒜 : InvertibleSheaf Z.over.left) (h𝒜 : IsAmple Z.over.left 𝒜)
    {J : Type} [Fintype J] [LinearOrder J]
    (degree : J → ℕ)
    (U : Finset (J ×ₗ (ℕ ×ₗ ℤ)))

local notation "D" => (effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Z))
local notation "H" => (CohomologyRing Z)
local notation "ω" => (energyOnEffectiveNumericalClasses (SmoothProjectiveComplexVariety.structureMap Z) 𝒜)
local notation "wt" => (bulkWeightOfFinset degree U)
local notation "pos" => (bulkPos (U := U))

/-- Read the coefficients of a point of the actual ordinary cone over the
QRR completion, in a homogeneous frame containing the unit. -/
theorem masterCenterGaussian_graph
    {M : ℕ} [NeZero M] (φ : Module.Basis (Fin M) ℂ H)
    (deg : Fin M → ℕ) (cls : ∀ i, cohomologyPart Z (deg i))
    (hcls : ∀ i, φ i = DirectSum.lof ℂ ℕ (cohomologyPart Z) (deg i) (cls i))
    (u : Fin M) (hu : deg u = 0) (hone : φ u = 1) :
    letI := qrrRingSupercommutative Z 𝒜 pos wt
    letI := qrrRingUniformSpace Z 𝒜 pos wt
    letI := qrrRingIsUniformAddGroup Z 𝒜 pos wt
    letI := qrrRingIsTopologicalRing Z 𝒜 pos wt
    ∀ (c : ℤ → Fin M → variableRing Z 𝒜 pos wt),
      c ∈ (actualGenusZeroGiventalCone Z 𝒜 h𝒜 φ deg cls hcls u hu hone).2
        (variableRing Z 𝒜 pos wt) (qrrRingFiltration Z 𝒜 pos wt)
        (qrrRing_topologyConditions Z 𝒜 pos wt)
        (qrrNovikovExtension Z 𝒜 h𝒜 pos wt)
        (qrrNovikovExtension Z 𝒜 h𝒜 pos wt).continuous
        (qrrNovikovExtension_grading Z 𝒜 h𝒜 pos wt) →
      ∀ (y : D × ℤ → (↥U →₀ ℕ) → ℤ → H),
        (∀ (x : D × ℤ) (m : ↥U →₀ ℕ), x.2 < 0 ∨ (∃ b : ↥U, Odd ((degree (ofLex b.1).1 : ℤ)) ∧ 1 < m b) → ∀ p, y x m p = 0) →
        (∀ (d : D) (L : ℕ) (p : ℤ) (b : Fin M)
          (m : ↥U →₀ ℕ) (a : {u // Even (wt u)} →₀ ℕ) (s : Finset {u // Odd (wt u)}),
          (∀ u h, a ⟨u,h⟩ = m u) →
          (∀ u h, m u = if (⟨u,h⟩ : {u // Odd (wt u)}) ∈ s then 1 else 0) →
          ∃ N : ℕ, ∀ n ≥ N, ∀ v : Poly D wt,
            Ideal.Quotient.mk (filtration ω wt pos n) v =
              stageProjection (novikovDegree Z) ω wt pos n (c (p+1) b) →
            (polyBasis D wt).repr v ((L,d),(a,s)) = φ.repr (y (d,L) m p) b) →
        ∃ (t : D × ℤ → (↥U →₀ ℕ) → H) (v : D × ℤ → (↥U →₀ ℕ) → Polynomial H),
        t 0 0 = 0 ∧ v 0 0 = Polynomial.C (1 : H) ∧
        (∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd ((degree (ofLex b.1).1 : ℤ)) ∧ 1 < m b) →
          t x m = 0 ∧ v x m = 0) ∧
        (∀ x m,
          let total := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
            Z.over (TopologicalSpace.dim Z.over.left) x.1 - 2 * x.2 +
            (m.embDomain (Function.Embedding.subtype _)).sum (fun b count => (count : ℤ) *
              (2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ)))
          (∀ a : ℕ, (a : ℤ) + total ≠ 2 → (t x m) a = 0) ∧
          (∀ n a : ℕ, (a : ℤ) + 2 * (n : ℤ) + total ≠ 0 → ((v x m).coeff n) a = 0)) ∧
        OrdinaryFourierSolutionValue Z (fun b : ↥U => (degree (ofLex b.1).1 : ℤ)) (fun d => (d, 0)) (fun _ => 1) t v
          y := by
  intro c hc y hy hcy
  obtain ⟨B,cor,F,dual,x,w,hin,hS,hx,hn,hw,hwn,hfin,hval⟩ :=
    masterCenterGaussian_ruling Z 𝒜 h𝒜 degree U φ deg cls hcls u hu hone c hc
  obtain ⟨t,v,ht,hv,hs,hd,he⟩ :=
    masterCenterGaussian_factors Z 𝒜 h𝒜 degree U φ deg cls hcls u hu hone x w
      ⟨hx,hn,hw,hwn,hfin⟩
  exact ⟨t,v,ht,hv,hs,hd,masterCenterGaussian_value Z 𝒜 h𝒜 degree U φ deg cls hcls u hu hone
    c B cor F dual x w hin hS hval y hy hcy t v ⟨ht,hv,hs,hd⟩ he⟩

end
end HodgeAtoms
