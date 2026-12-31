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
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.glue.setup
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.evaluate
import Mathlib.Tactic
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

/-- On effective curves with a nonnegative inverse exponent, the family
evaluation reads any prescribed system of eventual stage coordinates. -/
theorem QRR.qrrRingFamilyEvaluation_effective
    (Eff : AddSubmonoid Λ) (hm : ∀ l : Λ, l ∈ Eff ↔ l.1 ∈ D ∧ 0 ≤ l.2)
    (hf : ∀ g ∈ effMonomialCone (BW := ↥U) Eff, {fs : List (Λ × (↥U →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := ↥U) Eff ∧ y ≠ 0) ∧ fs.sum = g}.Finite) :
    letI := qrrRingUniformSpace Z 𝒜 pos wt
    let K := effMonomialCone (BW := ↥U) Eff
    let T := familyTwist wt K hf
    ∃ Ψ : Coeff →ₐ[ℂ] TwistSeries T,
      (∀ s, ∀ᶠ x in 𝓝 (0 : Coeff), (Ψ x).coeff s = 0) ∧
      (∀ (r : Nov) s, (Ψ (qrrNovikovExtension Z 𝒜 h𝒜 pos wt r)).coeff s =
        ∑ᶠ d : D, r.val.coeff d *
          (novikovSeries wt K hf (fun d : D => (d.val, (0 : ℤ))) (fun _ => 1) d).coeff s) ∧
      (∀ (x : Coeff) (f : Λ × (↥U →₀ ℕ) → ℂ),
        (∀ (d : D) (L : ℕ)
          (m : ↥U →₀ ℕ) (a : {u // Even (wt u)} →₀ ℕ) (s : Finset {u // Odd (wt u)}),
          (∀ u h, a ⟨u,h⟩ = m u) →
          (∀ u h, m u = if (⟨u,h⟩ : {u // Odd (wt u)}) ∈ s then 1 else 0) →
          ∃ N : ℕ, ∀ n ≥ N, ∀ rep : Poly D wt,
            Ideal.Quotient.mk (filtration ω wt pos n) rep =
              stageProjection (novikovDegree Z) ω wt pos n x →
            (polyBasis D wt).repr rep ((L,d),(a,s)) = f ((d.val,L),m)) →
        Ψ x = TwistSeries.ofFun T f) := by
  classical
  let coord : (ℕ × D) →+ Λ :=
    { toFun := fun p => (p.2.val, p.1)
      map_zero' := by simp
      map_add' := fun p q => Prod.ext rfl (Nat.cast_add ..) }
  have hc (p) : coord p ∈ Eff := (hm _).mpr ⟨p.2.property, Int.natCast_nonneg _⟩
  have hi : Function.Injective coord := by
    intro p q he
    exact Prod.ext (Int.ofNat_inj.mp (congrArg Prod.snd he)) (Subtype.ext (congrArg Prod.fst he))
  obtain ⟨Ψ,hΨ,hn,hr⟩ := exists_qrrRingFamilyEvaluation Z 𝒜 h𝒜 wt pos Eff hf coord hc hi
  refine ⟨Ψ,hΨ,hn,fun x f h => TwistSeries.ext_of_mem ?_⟩
  rintro ⟨⟨e,l⟩,m⟩ he hg
  rw [TwistSeries.ofFun_coeff, ite_eq_left ⟨he,hg⟩]
  rw [familyTwist_mem_K, mem_effMonomialCone, hm] at he
  have hl : 0 ≤ l := he.2
  obtain ⟨L,rfl⟩ := Int.eq_ofNat_of_zero_le hl
  let d : D := ⟨e,he.1⟩
  let a : {u // Even (wt u)} →₀ ℕ := Finsupp.equivFunOnFinite.symm fun u => m u.1
  let s := Finset.univ.filter fun u : {u // Odd (wt u)} => m u.val = 1
  have ha : ∀ u h, a ⟨u,h⟩ = m u := fun _ _ => rfl
  have hs : ∀ u h, m u = if (⟨u,h⟩ : {u // Odd (wt u)}) ∈ s then 1 else 0 := by
    intro u hu
    have hle : m u ≤ 1 := (familyTwist_good _ _ _ _).mp hg u hu
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    split <;> omega
  exact hr L d m a s ha (fun u hu => by
    by_cases hmem : (⟨u,hu⟩ : {u // Odd (wt u)}) ∈ s <;> simpa [hmem] using hs u hu)
    x _ (h d L m a s ha hs)

end
end HodgeAtoms
