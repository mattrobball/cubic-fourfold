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
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.hessian
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.effective
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.heat_setup
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.glue.restrict_submonoid
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_data_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.center_cone_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_supercomm
import Mathlib.Tactic
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.family
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.read
public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open scoped Classical DirectSum Topology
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

local notation "Λ" => (glueCurveGroup Z × ℤ)

/-- Comparison at each loop mode after evaluating the given QRR Hessian sum. -/
theorem masterCenterGaussian_hessian
    {M : ℕ} (φ : Module.Basis (Fin M) ℂ H) (deg : Fin M → ℕ)
    (K : AddSubmonoid (Λ × (↥U →₀ ℕ)))
    (mem : ∀ s : Λ × (↥U →₀ ℕ), s ∈ K ↔ s.1.1 ∈ D ∧ 0 ≤ s.1.2)
    (hK : ∀ g ∈ K, {fs : List (Λ × (↥U →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ K ∧ y ≠ 0) ∧ fs.sum = g}.Finite) :
    letI := qrrRingSupercommutative Z 𝒜 pos wt
    letI := qrrRingUniformSpace Z 𝒜 pos wt
    letI := qrrRingIsUniformAddGroup Z 𝒜 pos wt
    letI := qrrRingIsTopologicalRing Z 𝒜 pos wt
    ∀ (c : ℤ → Fin M → variableRing Z 𝒜 pos wt) (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H)
        (F : ((ℕ ×ₗ Fin M) →₀ ℕ) → Nov) (dual : (Fin M → ℂ) ≃ₗ[ℂ] (Fin M → ℂ))
        (x : Fin M → Coeff) (w : ℕ → Fin M → Coeff),
        (∀ t a P n b, φ.repr (basisSolution Z B cor φ deg t (a,P) (n+1)) b =
          ∑ b', dual (Pi.single b' 1) b * (-1 : ℂ) ^ (n + deg b') *
            coordinateLeftDerivative (fun j : ℕ ×ₗ Fin M => (deg (ofLex j).2 : ℤ)) (toLex (0,t))
              (coordinateLeftDerivative (fun j : ℕ ×ₗ Fin M => (deg (ofLex j).2 : ℤ))
                (toLex (n,b')) fun m => (F m).val.coeff a) (P.mapDomain fun i => toLex (0,i))) →
      (let θ : ℕ ×ₗ Fin M → ℤ := fun j => (deg (ofLex j).2 : ℤ)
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
        (c n a - (if 1 ≤ n then w (n - 1).toNat a else 0))) →
      ∀ (Ψ : Coeff →ₐ[ℂ] TwistSeries (familyTwist wt K hK)),
      (∀ s, ∀ᶠ x in 𝓝 (0 : Coeff), (Ψ x).coeff s = 0) →
      (∀ (r : Nov) s, (Ψ (qrrNovikovExtension Z 𝒜 h𝒜 pos wt r)).coeff s =
        ∑ᶠ d : D, r.val.coeff d *
          (novikovSeries wt K hK (fun d : D => (d.val, (0 : ℤ))) (fun _ => 1) d).coeff s) →
      ∀ (τ : Λ → (↥U →₀ ℕ) → H) (V : Λ → (↥U →₀ ℕ) → Polynomial H),
      τ 0 0 = 0 →
      (∀ i, Ψ (x i) = TwistSeries.ofFun (familyTwist wt K hK) fun g => φ.repr (τ g.1 g.2) i) →
      (∀ k i, Ψ (w k i) = TwistSeries.ofFun (familyTwist wt K hK) fun g =>
        φ.repr ((V g.1 g.2).coeff k) i) →
      ∀ n a s, (Ψ (c n a)).coeff s = φ.repr (familyValue (familyTwist wt K hK)
        (novikovSeries wt K hK (fun d : D => (d.val,(0 : ℤ))) (fun _ => 1))
        (basisSolution Z B cor φ deg) φ (fun g => τ g.1 g.2) (fun g => V g.1 g.2) s (n-1)) a := by
  classical
  let _ := qrrRingSupercommutative Z 𝒜 pos wt
  let _ := qrrRingUniformSpace Z 𝒜 pos wt
  let _ := qrrRingIsUniformAddGroup Z 𝒜 pos wt
  let _ := qrrRingIsTopologicalRing Z 𝒜 pos wt
  intro c B cor F dual x w hS hsum Ψ hΨ hext τ V hτ0 htΨ hvΨ
  let _ : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.structureMap :=
    smoothOfRelativeDimension_dim Z
  let _ : IsProper (Z.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Z.over.hom)
  let _ : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left)
    (Z.over.left ↘ Spec (.of ℂ)) := smoothOfRelativeDimension_dim Z
  let ex (d : D) : Λ := (d.val,0)
  let χ (_ : D) : ℂ := 1
  have hex (d : D) : (ex d,0) ∈ K := (mem _).mpr ⟨d.property,le_rfl⟩
  have hfib (l : Λ) : {d | ex d = l}.Finite :=
    Set.Subsingleton.finite fun _ ha _ hb => Subtype.ext (congrArg Prod.fst (ha.trans hb.symm))
  let cf : D → Nov →+ ℂ := fun d =>
    { toFun := fun r => r.val.coeff d
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let κ : Nov →+ Coeff :=
    { toFun := fun r => qrrNovikovExtension Z 𝒜 h𝒜 pos wt r
      map_zero' := map_zero _
      map_add' := map_add _ }
  letI : T2Space Coeff := qrrRingT2Space Z 𝒜 pos wt
  refine hessianPoint_familyValue (S := Nov) (A := Coeff) («D» := ↥D) («H» := H)
    wt K hK Ψ hΨ ex χ rfl rfl hex hfib cf κ ?_
    deg dual F φ (basisSolution Z B cor φ deg) ?_ ?_
    (fun s => τ s.1 s.2) (fun s => V s.1 s.2) hτ0 x w htΨ hvΨ c ?_
  · intro r s
    dsimp only [κ, cf, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact hext r s
  · intro i a P b
    rw [basisSolution_repr_zero]
    split <;> rename_i h <;> simp [h]
  · dsimp only [cf, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact hS
  · dsimp only [κ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact hsum

end
end HodgeAtoms
