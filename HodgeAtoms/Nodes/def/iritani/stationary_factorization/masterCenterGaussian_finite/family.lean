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

local notation "Λ" => (glueCurveGroup Z × ℤ)

/-- The family solution on the numerical group restricts to the given
effective factors. Their integral weights give the required parity. -/
theorem masterCenterGaussian_family
    {M : ℕ} [NeZero M] (φ : Module.Basis (Fin M) ℂ H)
    (deg : Fin M → ℕ) (cls : ∀ i, cohomologyPart Z (deg i))
    (hcls : ∀ i, φ i = DirectSum.lof ℂ ℕ (cohomologyPart Z) (deg i) (cls i))
    (K : AddSubmonoid (Λ × (↥U →₀ ℕ)))
    (mem : ∀ s : Λ × (↥U →₀ ℕ), s ∈ K ↔ s.1.1 ∈ D ∧ 0 ≤ s.1.2)
    (hK : ∀ g ∈ K, {fs : List (Λ × (↥U →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ K ∧ y ≠ 0) ∧ fs.sum = g}.Finite)
    (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H)
    (hin : OrdinaryFundamentalSolutionInputs Z B cor)
    (t : D × ℤ → (↥U →₀ ℕ) → H) (v : D × ℤ → (↥U →₀ ℕ) → Polynomial H)
    (htv : t 0 0 = 0 ∧ v 0 0 = Polynomial.C (1 : H) ∧
        (∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd ((degree (ofLex b.1).1 : ℤ)) ∧ 1 < m b) →
          t x m = 0 ∧ v x m = 0) ∧
        (∀ x m,
          let total := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
            Z.over (TopologicalSpace.dim Z.over.left) x.1 - 2 * x.2 +
            (m.embDomain (Function.Embedding.subtype _)).sum (fun b count => (count : ℤ) *
              (2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ)))
          (∀ a : ℕ, (a : ℤ) + total ≠ 2 → (t x m) a = 0) ∧
          (∀ n a : ℕ, (a : ℤ) + 2 * (n : ℤ) + total ≠ 0 → ((v x m).coeff n) a = 0)) ) :
    ∃ (τ : Λ → (↥U →₀ ℕ) → H) (V : Λ → (↥U →₀ ℕ) → Polynomial H),
      (∀ (d : D) (l : ℤ), τ (d.val,l) = t (d,l)) ∧
      (∀ (d : D) (l : ℤ), V (d.val,l) = v (d,l)) ∧
      τ 0 0 = 0 ∧
      OrdinaryFourierSolutionValue Z (fun b : ↥U => (degree (ofLex b.1).1 : ℤ))
        (fun d => (d, (0 : ℤ))) (fun _ => 1) t v (fun z m p =>
          familyValue (familyTwist wt K hK)
            (novikovSeries wt K hK (fun d : D => (d.val,(0 : ℤ))) (fun _ => 1))
            (basisSolution Z B cor φ deg) φ (fun s => τ s.1 s.2) (fun s => V s.1 s.2)
            ((z.1.val,z.2),m) p) := by
  classical
  obtain ⟨ht0,_,hsupp,hd⟩ := htv
  let T := familyTwist wt K hK
  let ex (d : D) : Λ := (d.val,0)
  let χ (_ : D) : ℂ := 1
  have hex (d : D) : (ex d,0) ∈ K := (mem _).mpr ⟨d.property,le_rfl⟩
  have hfib (l : Λ) : {d | ex d = l}.Finite :=
    Set.Subsingleton.finite fun _ ha _ hb => Subtype.ext (congrArg Prod.fst (ha.trans hb.symm))
  let τ (l : Λ) := if h : l.1 ∈ D then t (⟨l.1,h⟩,l.2) else 0
  let V (l : Λ) := if h : l.1 ∈ D then v (⟨l.1,h⟩,l.2) else 0
  have et (d : D) (l : ℤ) : τ (d.val,l) = t (d,l) := by simp [τ,d.property]
  have ev (d : D) (l : ℤ) : V (d.val,l) = v (d,l) := by simp [V,d.property]
  have hτ0 : τ 0 0 = 0 := (congrFun (et 0 0) 0).trans ht0
  have supp (l : Λ) (m : ↥U →₀ ℕ) (h : (l,m) ∉ K) : τ l m = 0 ∧ V l m = 0 := by
    by_cases he : l.1 ∈ D
    · have hn : l.2 < 0 := lt_of_not_ge fun hn => h ((mem _).mpr ⟨he,hn⟩)
      simpa only [τ,V,dite_eq_left he] using hsupp (⟨l.1,he⟩,l.2) m (Or.inl hn)
    · simp [τ,V,he]
  have hpar (l : Λ) (m : ↥U →₀ ℕ) (n : ℕ) (hn : (τ l m) n ≠ 0) :
      Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * wt j) := by
    have he : l.1 ∈ D := by
      by_contra h
      exact hn (by simp [τ,h])
    let d : D := ⟨l.1,he⟩
    obtain ⟨q,hq⟩ := even_novikovDegree Z d
    have heq := mt ((hd (d,l.2) m).1 n)
    simp only [τ,dite_eq_left he] at hn
    have eq := not_not.mp (heq hn)
    rw [Finsupp.sum_embDomain] at eq
    have heq' : (n : ℤ) + (novikovDegree Z d - 2 * l.2 +
        m.sum (fun j k => (k : ℤ) * wt j)) = 2 := by
      rw [novikovDegree_eq_ordinaryNovikovDegree]
      simp only [bulkWeightOfFinset_formula]
      exact eq
    rw [hq] at heq'
    have aux (a b r e : ℤ) (h : a + (r + r - 2 * e + b) = 2) : Odd a ↔ Odd b := by
      rw [Int.odd_iff, Int.odd_iff]
      omega
    rw [← Int.odd_natCast]
    exact aux _ _ _ _ heq' 
  let out (l : Λ) (m : ↥U →₀ ℕ) (p : ℤ) := familyValue T (novikovSeries wt K hK ex χ)
    (basisSolution Z B cor φ deg) φ (fun s => τ s.1 s.2) (fun s => V s.1 s.2) (l,m) p
  have hout : OrdinaryFourierSolutionValue Z wt ex χ τ V out :=
    ordinaryFourierSolutionValue_familyValue_of_cone Z B cor φ deg wt ex χ K hK hfib hex τ V
      (fun l m h => (supp l m h).1) hτ0 (fun l m h => (supp l m h).2) hpar hin
      (fun i => ⟨cls i,hcls i⟩)
  have hodd (b : ↥U) : Odd (wt b) ↔ Odd ((degree (ofLex b.1).1 : ℤ)) := by
    rw [bulkWeightOfFinset_formula, Int.odd_iff, Int.odd_iff]
    omega
  have ho := ordinaryFourierSolutionValue_restrict_submonoid Z wt χ τ V out
    (fun l h m => by simp [τ,h]) (fun l h m => by simp [V,h]) hout
  have et' : (fun z : D × ℤ => τ (z.1.val,z.2)) = t := funext fun z => et _ _
  have ev' : (fun z : D × ℤ => V (z.1.val,z.2)) = v := funext fun z => ev _ _
  rw [et',ev'] at ho
  refine ⟨τ,V,et,ev,hτ0,?_⟩
  exact (ordinaryFourierSolutionValue_congr_odd Z wt _ hodd _ χ t v _).mp ho

end
end HodgeAtoms
