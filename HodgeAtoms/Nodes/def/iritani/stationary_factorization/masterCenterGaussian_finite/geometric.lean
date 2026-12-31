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
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.ruling
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.admissible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.ordinary_givental_cone_ruling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.center_cone_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.ordinary_cone_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.hessian_solution_coefficient
public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open scoped Classical DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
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

local notation "Coeff" => (variableRing Z 𝒜 pos wt)
set_option quotPrecheck false
local notation "Nov" => ↥(novikovRing ℂ Z.over (TopologicalSpace.dim Z.over.left) 𝒜 h𝒜)

/-- Apply the geometric ruling to the specified point after extension
to the QRR completion, retaining the coefficient formula for the solution. -/
theorem masterCenterGaussian_ruling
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
      ∃ (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H)
        (F : ((ℕ ×ₗ Fin M) →₀ ℕ) → Nov) (dual : (Fin M → ℂ) ≃ₗ[ℂ] (Fin M → ℂ))
        (x : Fin M → Coeff) (w : ℕ → Fin M → Coeff),
        OrdinaryFundamentalSolutionInputs Z B cor ∧
        (∀ t a P n b, φ.repr (basisSolution Z B cor φ deg t (a,P) (n+1)) b =
          ∑ b', dual (Pi.single b' 1) b * (-1 : ℂ) ^ (n + deg b') *
            coordinateLeftDerivative (fun j : ℕ ×ₗ Fin M => (deg (ofLex j).2 : ℤ)) (toLex (0,t))
              (coordinateLeftDerivative (fun j : ℕ ×ₗ Fin M => (deg (ofLex j).2 : ℤ))
                (toLex (n,b')) fun m => (F m).val.coeff a) (P.mapDomain fun i => toLex (0,i))) ∧
      (∀ a, x a ∈ SupercommutativeRing.grading (A := Coeff)
        (2 - (deg a : ℤ), -(deg a : ZMod 2))) ∧
      (∀ a, IsTopologicallyNilpotent (x a)) ∧
      (∀ (k : ℕ) a, w k a ∈ SupercommutativeRing.grading (A := Coeff)
        (-(deg a : ℤ) - 2 * (k : ℤ), -(deg a : ZMod 2))) ∧
      (∀ k a, IsTopologicallyNilpotent (w k a - (if k = 0 ∧ a = u then 1 else 0))) ∧
      (∀ V ∈ nhds (0 : Coeff), {j : ℕ × Fin M | w j.1 j.2 ∉ V}.Finite) ∧
      let θ : ℕ ×ₗ Fin M → ℤ := fun j => (deg (ofLex j).2 : ℤ)
      let hess (a b : Fin M) (k : ℕ) (P : Fin M →₀ ℕ) : Coeff :=
        coordinateLeftDerivative θ (toLex (0,a)) (coordinateLeftDerivative θ (toLex (k,b))
          (fun m => qrrNovikovExtension Z 𝒜 h𝒜 pos wt (F m))) (P.mapDomain fun i => toLex (0,i))
      (∀ a b k, Summable fun P => hess a b k P * superMonomial x P) ∧
      ∀ n a, HasSum
        (fun l : ℕ × Fin M => w l.1 l.2 *
          (if n ≤ (l.1 : ℤ) then
            ∑ b, algebraMap ℂ Coeff (dual (Pi.single b 1) a) *
              (-1 : Coeff) ^ (((l.1 : ℤ) - n).toNat + deg b) *
              ∑' P, hess l.2 b ((l.1 : ℤ) - n).toNat P * superMonomial x P
          else 0))
        (c n a - (if 1 ≤ n then w (n - 1).toNat a else 0)) := by
  let g := qrrRingSupercommutative Z 𝒜 pos wt
  let _ := qrrRingUniformSpace Z 𝒜 pos wt
  let _ := qrrRingIsUniformAddGroup Z 𝒜 pos wt
  let _ := qrrRingIsTopologicalRing Z 𝒜 pos wt
  intro c hc
  let _ : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.structureMap :=
    smoothOfRelativeDimension_dim Z
  let _ : IsProper (Z.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Z.over.hom)
  let _ : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left)
    (Z.over.left ↘ Spec (.of ℂ)) := smoothOfRelativeDimension_dim Z
  let _ : IsUniformAddGroup Nov :=
    (novikovRing ℂ Z.over (TopologicalSpace.dim Z.over.left) 𝒜 h𝒜).toSubring.toAddSubgroup.isUniformAddGroup
  let _ : IsTopologicalRing Nov :=
    (novikovRing ℂ Z.over (TopologicalSpace.dim Z.over.left) 𝒜 h𝒜).toSubring.instIsTopologicalRing
  obtain ⟨G,F,gR,dual,B,cor,hG,hF,hgR,hin,hdual,hess,hrul⟩ :=
    ordinaryGiventalConeRuling Z (TopologicalSpace.dim Z.over.left) 𝒜 h𝒜 φ u hone deg
      (fun i => ⟨cls i, hcls i⟩)
  let _ : SupercommutativeRing Nov := gR
  have hd := ordinaryRulingOnFormalGerm_dual u deg _ dual F hrul
  let κ := qrrNovikovExtension Z 𝒜 h𝒜 pos wt
  have hat : OrdinaryRulingAtCoefficients u deg (TopologicalSpace.dim Z.over.left) dual
      (fun m => κ (F m)) := by
    refine ((ordinaryRulingOnFormalGerm_iff u deg _ dual F).mp hrul).2 Coeff
      (qrrRing_ruling_admissible Z 𝒜 degree U) κ ?_
    rintro ⟨j,p⟩ r hr
    have hmem := (hgR (j,p) r).mp hr
    by_cases hp : p = 0
    · subst p
      exact qrrNovikovExtension_grading Z 𝒜 h𝒜 pos wt j r fun a ha => congrArg Prod.fst (hmem a ha)
    have hz : r = 0 := by
      apply Subtype.ext
      apply TauCeti.NovikovSeries.ext
      intro a
      rw [show (0 : Nov).val = 0 from rfl, TauCeti.NovikovSeries.coeff_zero]
      exact Classical.byContradiction fun h => hp (congrArg Prod.snd (hmem a h)).symm
    rw [hz, map_zero]
    exact (g.grading _).zero_mem
  have hpt : c ∈ formalGermGraph deg u (fun a b => dual (Pi.single a 1) b) (fun m => κ (F m)) := by
    obtain ⟨h1,h2⟩ := ordinaryConeData_unique Z 𝒜 h𝒜 φ deg cls hcls G F dual B cor hG hF hin hdual
    rw [actualGenusZeroGiventalCone_snd_apply] at hc
    rw [funext fun a => funext fun b => h1 a b, funext fun m => congrArg κ (h2 m)]
    exact hc
  obtain ⟨x,w,hx,hn,hw,hwn,hfin,hval⟩ := hat.exists_factors_of_graph u deg _ dual _ c hpt
  refine ⟨B,cor,F,dual,x,w,hin,?_,hx,hn,hw,hwn,hfin,hval⟩
  intro t a P n b
  rw [basisSolution_def]
  exact fundamentalSolution_repr_eq_hessian φ deg _ B cor dual hdual hd.1 hd.2
    (fun m d => (F m).val.coeff d) hess a P t b n

end
end HodgeAtoms
