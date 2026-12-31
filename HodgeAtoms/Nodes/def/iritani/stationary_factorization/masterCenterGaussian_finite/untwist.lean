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
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.ordinary
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.stages.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.lower
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.support
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.center.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.twist_untwisting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant
import Mathlib.Tactic

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

section

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1), projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
  {J : Type} [Fintype J] [LinearOrder J]

set_option quotPrecheck false
local notation "Centre[" X "," I "," r "," hr "," hc "]" => (masterCenterNormalData X I r hr hc).1
local notation "Primary[" Z "," J "]" =>
  (effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Z) × ℤ →
    ((J ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) →
    OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Z)) ℂ)
local notation "Regular[" Z "," J "]" =>
  (effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Z) × ℤ →
    ((J ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) →
    Polynomial (OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Z)) ℂ))

variable (φ : Module.Basis J ℂ
    (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Centre[X,I,r,hr,codimension].over)) n))
  (degree : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (degree i) a)
  (j : Fin (r - 1))

/-- The normalized inverse QRR image of the finite twisted input is an ordinary
solution before any choice of branch or stationary integration. -/
theorem masterCenterGaussian_untwist :
      let Z := Centre[X,I,r,hr,codimension]
      let D := effectiveNumericalCurveClasses Z.structureMap
      let H := OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ
      let B := J ×ₗ (ℕ ×ₗ ℤ)
      let ρd (d : D) := ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2
      let labelDegree (b : B) : ℤ := degree (ofLex b).1
      let lambdaPower (b : B) : ℤ := (ofLex (ofLex b).2).2
      let weight (b : B) : ℤ := 2 - labelDegree b - 2 * ((ofLex (ofLex b).2).1 : ℤ)
      letI := smoothOfRelativeDimension_dim Z
      let totalWeight (x : D × ℤ) (m : B →₀ ℕ) : ℤ :=
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
          Z.over (TopologicalSpace.dim Z.over.left) x.1 - 2 * x.2 +
          m.sum (fun b count => (count : ℤ) * weight b)
      let A := LaurentPolynomial H
      let offset (d : D) (m : B →₀ ℕ) := ρd d - m.sum (fun b count => (count : ℤ) * lambdaPower b)
      ∀ (input : D → (B →₀ ℕ) → LaurentSeries A),
        (∀ d m k p, ((input d m).coeff (-k)).coeff p =
          (masterCenterTwistedBigJ X I r hr codimension g φ degree hφ d m (p + 1)).coeff k) →
        let θ := labelDegree
        let P : D × ℤ → (B →₀ ℕ) → H → Polynomial H → Prop := (fun x m (y : H) (w : Polynomial H) =>
          (∀ a : ℕ, (a : ℤ) + totalWeight x m ≠ 2 → y a = 0) ∧
          (∀ n a : ℕ, (a : ℤ) + 2 * (n : ℤ) + totalWeight x m ≠ 0 → (w.coeff n) a = 0))
        ∀ U : Finset B,
        let y (d : D) (m : ↥U →₀ ℕ) (l : ℤ) :=
          let m' := m.embDomain (Function.Embedding.subtype _)
          (masterCenterQrrNormalSeries X I r hr codimension * input d m').coeff (l + offset d m')
        (∀ d (m : ↥U →₀ ℕ) (k : ℤ), k < offset d (m.embDomain (Function.Embedding.subtype _)) →
          (input d (m.embDomain (Function.Embedding.subtype _))).coeff k = 0) ∧
        ∃ (t : D × ℤ → (↥U →₀ ℕ) → H) (v : D × ℤ → (↥U →₀ ℕ) → Polynomial H),
        t 0 0 = 0 ∧ v 0 0 = Polynomial.C (1 : H) ∧
        (∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd (θ b.1) ∧ 1 < m b) →
          t x m = 0 ∧ v x m = 0) ∧
        (∀ x m, P x (m.embDomain (Function.Embedding.subtype _)) (t x m) (v x m)) ∧
        OrdinaryFourierSolutionValue Z (fun b : ↥U => θ b.1) (fun d => (d, 0)) (fun _ => 1) t v
          (fun x m p => ((-1 : ℂ) ^ (ρd x.1)) • (y x.1 m x.2).coeff p) := by
  classical
  refine fun input hi U => ⟨fun d m => masterCenterGaussian_lower X I r hr codimension g
    φ degree hφ d U m _ (hi d _), ?_⟩
  obtain ⟨𝒜,h𝒜⟩ := exists_isAmple_of_smoothProjectiveComplexVariety Centre[X,I,r,hr,codimension]
  obtain ⟨hψ,t,_,ht⟩ := masterCenterTwistedBigJ_qrr X I r hr codimension g φ degree hφ 𝒜 h𝒜 U
  obtain ⟨t',ht'⟩ := QRR.exists_untwisted_input Centre[X,I,r,hr,codimension] 𝒜 h𝒜
    (bulkPos (U := U)) bulkPos_strictMono (bulkWeightOfFinset degree U) {-1,1} (by decide)
    (masterCenterNormalWeightFamily X I r hr codimension g)
    (φ.map (complexBettiToTauCeti (TopCat.of (ComplexPoint Centre[X,I,r,hr,codimension].over))))
    degree hψ t
  let _ := smoothOfRelativeDimension_dim Centre[X,I,r,hr,codimension]
  refine masterCenterGaussian_ordinary Centre[X,I,r,hr,codimension] 𝒜 h𝒜
    (φ.map (complexBettiToTauCeti (TopCat.of (ComplexPoint Centre[X,I,r,hr,codimension].over))))
    degree hψ U t' _ ?_ ?_
  · intro x m hx p
    dsimp only
    rw [masterCenterGaussian_support X I r hr codimension g φ degree hφ x.1 U m _
      (hi x.1 _) x.2 hx]
    simp
  · intro d L p b m a s ha hs
    let m' := m.embDomain (Function.Embedding.subtype _)
    let ρ := ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2
    let o := ρ - m'.sum (fun u n => (n : ℤ) * (ofLex (ofLex u).2).2)
    have hb := masterCenterGaussian_lower X I r hr codimension g φ degree hφ d U m _ (hi d m')
    have hh := masterCenterGaussian_stages X I r hr codimension g 𝒜 h𝒜
      (φ.map (complexBettiToTauCeti (TopCat.of (ComplexPoint Centre[X,I,r,hr,codimension].over))))
      degree U hψ t t' ht' d a s (input d m') o ((-1 : ℂ) ^ ρ) hb
    have he (k : ℕ) : (k : ℤ) + o =
        -(m.sum (fun u n => (n : ℤ) * bulkLam u.1) - k - ρ) := by
      dsimp only [o, m']
      rw [Finsupp.sum_embDomain]
      simp only [bulkLam_eq]
      exact (show ∀ a b c : ℤ, a + (b - c) = -(c - a - b) from by intros; ring) _ _ _
    refine (hh ?_ L p b).imp fun N hN n hn v hv => ?_
    · intro k q i
      rw [he, hi]
      exact ht d k (q+1) i m a s ha hs
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact hN n hn v hv

end
end HodgeAtoms
