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
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.effective
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.heat_setup
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.glue.restrict_submonoid
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_data_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.center_cone_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_supercomm
import Mathlib.Tactic
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.family
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.read
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.compare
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

/-- The Hessian sum for a specified point gives the ordinary Fourier value
of its coefficient families, with effective exponents and trivial character. -/
theorem masterCenterGaussian_value
    {M : ℕ} [NeZero M] (φ : Module.Basis (Fin M) ℂ H)
    (deg : Fin M → ℕ) (cls : ∀ i, cohomologyPart Z (deg i))
    (hcls : ∀ i, φ i = DirectSum.lof ℂ ℕ (cohomologyPart Z) (deg i) (cls i))
    (u : Fin M) (hu : deg u = 0) (hone : φ u = 1) :
    letI := qrrRingSupercommutative Z 𝒜 pos wt
    letI := qrrRingUniformSpace Z 𝒜 pos wt
    letI := qrrRingIsUniformAddGroup Z 𝒜 pos wt
    letI := qrrRingIsTopologicalRing Z 𝒜 pos wt
    ∀ (c : ℤ → Fin M → variableRing Z 𝒜 pos wt) (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H)
        (F : ((ℕ ×ₗ Fin M) →₀ ℕ) → Nov) (dual : (Fin M → ℂ) ≃ₗ[ℂ] (Fin M → ℂ))
        (x : Fin M → Coeff) (w : ℕ → Fin M → Coeff),
        OrdinaryFundamentalSolutionInputs Z B cor →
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
      ∀ (y : D × ℤ → (↥U →₀ ℕ) → ℤ → H),
        (∀ (x : D × ℤ) (m : ↥U →₀ ℕ), x.2 < 0 ∨ (∃ b : ↥U, Odd ((degree (ofLex b.1).1 : ℤ)) ∧ 1 < m b) → ∀ p, y x m p = 0) →
        (∀ (d : D) (L : ℕ) (p : ℤ) (b : Fin M)
          (m : ↥U →₀ ℕ) (a : {u // Even (wt u)} →₀ ℕ) (s : Finset {u // Odd (wt u)}),
          (∀ u h, a ⟨u,h⟩ = m u) →
          (∀ u h, m u = if (⟨u,h⟩ : {u // Odd (wt u)}) ∈ s then 1 else 0) →
          ∃ N : ℕ, ∀ n ≥ N, ∀ rep : Poly D wt,
            Ideal.Quotient.mk (filtration ω wt pos n) rep =
              stageProjection (novikovDegree Z) ω wt pos n (c (p+1) b) →
            (polyBasis D wt).repr rep ((L,d),(a,s)) = φ.repr (y (d,L) m p) b) →
        ∀ (t : D × ℤ → (↥U →₀ ℕ) → H) (v : D × ℤ → (↥U →₀ ℕ) → Polynomial H),
        (t 0 0 = 0 ∧ v 0 0 = Polynomial.C (1 : H) ∧
        (∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd ((degree (ofLex b.1).1 : ℤ)) ∧ 1 < m b) →
          t x m = 0 ∧ v x m = 0) ∧
        (∀ x m,
          let total := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
            Z.over (TopologicalSpace.dim Z.over.left) x.1 - 2 * x.2 +
            (m.embDomain (Function.Embedding.subtype _)).sum (fun b count => (count : ℤ) *
              (2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ)))
          (∀ a : ℕ, (a : ℤ) + total ≠ 2 → (t x m) a = 0) ∧
          (∀ n a : ℕ, (a : ℤ) + 2 * (n : ℤ) + total ≠ 0 → ((v x m).coeff n) a = 0)) ) →
        ((∀ (d : D) (L : ℕ) (b : Fin M)
          (m : ↥U →₀ ℕ) (a : {u // Even (wt u)} →₀ ℕ) (s : Finset {u // Odd (wt u)}),
          (∀ u h, a ⟨u,h⟩ = m u) →
          (∀ u h, m u = if (⟨u,h⟩ : {u // Odd (wt u)}) ∈ s then 1 else 0) →
          ∃ N : ℕ, ∀ n ≥ N, ∀ rep : Poly D wt,
            Ideal.Quotient.mk (filtration ω wt pos n) rep =
              stageProjection (novikovDegree Z) ω wt pos n (x b) →
            (polyBasis D wt).repr rep ((L,d),(a,s)) = φ.repr (t (d,L) m) b) ∧
        (∀ (d : D) (L : ℕ) (k : ℕ) (b : Fin M)
          (m : ↥U →₀ ℕ) (a : {u // Even (wt u)} →₀ ℕ) (s : Finset {u // Odd (wt u)}),
          (∀ u h, a ⟨u,h⟩ = m u) →
          (∀ u h, m u = if (⟨u,h⟩ : {u // Odd (wt u)}) ∈ s then 1 else 0) →
          ∃ N : ℕ, ∀ n ≥ N, ∀ rep : Poly D wt,
            Ideal.Quotient.mk (filtration ω wt pos n) rep =
              stageProjection (novikovDegree Z) ω wt pos n (w k b) →
            (polyBasis D wt).repr rep ((L,d),(a,s)) = φ.repr ((v (d,L) m).coeff k) b)) →
        OrdinaryFourierSolutionValue Z (fun b : ↥U => (degree (ofLex b.1).1 : ℤ)) (fun d => (d, 0)) (fun _ => 1) t v
          y := by
  classical
  let _ := qrrRingSupercommutative Z 𝒜 pos wt
  let _ := qrrRingUniformSpace Z 𝒜 pos wt
  let _ := qrrRingIsUniformAddGroup Z 𝒜 pos wt
  let _ := qrrRingIsTopologicalRing Z 𝒜 pos wt
  intro c B cor F dual x w hin hS hsum y hy hcy t v htv hrep
  obtain ⟨ht,hv⟩ := hrep
  let Eff : AddSubmonoid Λ :=
    { carrier := {l | l.1 ∈ D ∧ 0 ≤ l.2}
      zero_mem' := ⟨(D).zero_mem, le_rfl⟩
      add_mem' := fun h h' => ⟨(D).add_mem h.1 h'.1, add_nonneg h.2 h'.2⟩ }
  let K := effMonomialCone (BW := ↥U) Eff
  have mem (s : Λ × (↥U →₀ ℕ)) : s ∈ K ↔ s.1.1 ∈ D ∧ 0 ≤ s.1.2 :=
    mem_effMonomialCone (Eff := Eff)
  obtain ⟨am,hpos,hfin⟩ := exists_effective_integral_rank Z
  have hK : ∀ g ∈ K, {fs : List (Λ × (↥U →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ K ∧ y ≠ 0) ∧ fs.sum = g}.Finite := by
    have eq : K = glueCone D U := SetLike.ext fun s => (mem s).trans (glueCone_mem D U s).symm
    rw [eq]
    exact glueCone_finite D am hpos hfin U
  let T := familyTwist wt K hK
  let ex (d : D) : Λ := (d.val,0)
  let χ (_ : D) : ℂ := 1
  obtain ⟨τ,V,et,ev,hτ0,ho⟩ := masterCenterGaussian_family Z degree U φ deg cls hcls
    K mem hK B cor hin t v htv
  obtain ⟨Ψ,hΨ,hext,hread⟩ := qrrRingFamilyEvaluation_effective Z 𝒜 h𝒜 degree U Eff
    (fun _ => Iff.rfl) hK
  have htΨ (i : Fin M) : Ψ (x i) = TwistSeries.ofFun T fun g => φ.repr (τ g.1 g.2) i := by
    refine hread _ _ fun d L m a s ha hs => ?_
    rw [et]
    exact ht d L i m a s ha hs
  have hvΨ (k : ℕ) (i : Fin M) : Ψ (w k i) =
      TwistSeries.ofFun T fun g => φ.repr ((V g.1 g.2).coeff k) i := by
    refine hread _ _ fun d L m a s ha hs => ?_
    rw [ev]
    exact hv d L k i m a s ha hs
  have hpt := masterCenterGaussian_hessian Z 𝒜 h𝒜 degree U φ deg K mem hK
    c B cor F dual x w hS hsum Ψ hΨ hext τ V hτ0 htΨ hvΨ
  let out (l : Λ) (m : ↥U →₀ ℕ) (p : ℤ) := familyValue T (novikovSeries wt K hK ex χ)
    (basisSolution Z B cor φ deg) φ (fun s => τ s.1 s.2) (fun s => V s.1 s.2) (l,m) p
  have ey : (fun z : D × ℤ => out (z.1.val,z.2)) = y := by
    refine masterCenterGaussian_read Z degree U φ K mem hK y hy out ?_
    intro p b Y eY s
    have hc : Ψ (c (p+1) b) = TwistSeries.ofFun T fun g => φ.repr (Y g.1 g.2 p) b := by
      refine hread _ _ fun d L m a s ha hs => ?_
      rw [eY]
      exact hcy d L p b m a s ha hs
    have hp := hpt (p+1) b s
    rw [hc, add_sub_cancel_right] at hp
    exact hp
  rw [← ey]
  exact ho

end
end HodgeAtoms
