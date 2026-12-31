module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_convergent
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.cone_family_substitution
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.result
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_del
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.input
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.dual
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.euler.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_nonneg.correlator
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.order.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.big_j_repeated
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.correlator_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import Mathlib.Tactic
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_qrr
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_ruling
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_stage
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical LaurentPolynomial TensorProduct DirectSum
namespace HodgeAtoms
open QRR
variable (Y : SmoothProjectiveComplexVariety)
local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ

/-- Signed single-line QRR inversion on a finite alphabet. The solution
exponent is the inverse degree after subtracting the Novikov and label shift. -/
theorem lineOrdinaryPair
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    (a : ℤ) (ha : a = -1 ∨ a = 1) (ha0 : 0 ∉ ({a} : Finset ℤ))
    (line : InvertibleSheaf Y.scheme)
    (V : ({a} : Finset ℤ) → FiniteLocallyFreeSheaf Y.scheme)
    (hV : ∀ i, Nonempty ((V i).obj ≅ ((InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj line).obj))
    (E : Subalgebra.center ℂ HC)
    (heuler : gradedBundleEquivariantEulerClass Y {a} V =
      (a : LaurentPolynomial HC) * LaurentPolynomial.T 1 - LaurentPolynomial.C E.val)
    {r : ℕ} [NeZero r]
    (φ : Module.Basis (Fin r) ℂ HC) (degree : Fin r → ℕ)
    (cls : ∀ i, OrdinaryPiece (ComplexPoint Y.over) (degree i))
    (hcls : ∀ i, φ i =
      DirectSum.lof ℂ ℕ (OrdinaryPiece (ComplexPoint Y.over)) (degree i) (cls i))
    (unitIndex : Fin r) (hunit : degree unitIndex = 0)
    (hone : φ unitIndex = (1 : HC))
    (𝒜 : InvertibleSheaf Y.over.left) (h𝒜 : IsAmple Y.over.left 𝒜) :
    let D := effectiveNumericalCurveClasses Y.structureMap
    let B := Fin r ×ₗ (ℕ ×ₗ ℤ)
    let J := twistedBigJCoefficient φ degree (dualVectors Y φ)
      (gradedBundleEquivariantEulerClass Y {a} V)
      (fun n β x p => (inverseEulerTwistedCorrelator Y {a} ha0 V n p).2 β x)
    let rd := bundleFirstChernDegree Y (V ⟨a, Finset.mem_singleton_self a⟩)
    let off (d : D) (m : B →₀ ℕ) :=
      rd d - m.sum (fun b k => (k : ℤ) * bulkLam b)
    let θ (b : B) := (degree (ofLex b).1 : ℤ)
    let wt (x : D × ℤ) (m : B →₀ ℕ) :=
      2 * numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
        (TopologicalSpace.dim Y.over.left) x.1 - 2 * x.2 +
      m.sum (fun b k => (k : ℤ) * (2 - θ b - 2 * ((ofLex (ofLex b).2).1 : ℤ)))
    let R := ↥(Subalgebra.center ℂ HC)
    letI : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
    let inc := AddMonoidAlgebra.mapRingHom ℤ (Subalgebra.center ℂ HC).val.toRingHom
    let Δ := (scalarDelSeries (LaurentPolynomial.C E)).map inc
    ∀ U : Finset B, let emb := Function.Embedding.subtype (· ∈ U)
    ∃ (g : D → (↥U →₀ ℕ) → LaurentSeries (LaurentPolynomial HC))
      (t : D × ℤ → (↥U →₀ ℕ) → HC) (v : D × ℤ → (↥U →₀ ℕ) → Polynomial HC),
      (∀ d m j p, ((Δ * g d m).coeff j).coeff p =
        (a : ℂ) ^ j • (J d (m.embDomain emb) (p+1)).coeff (-j)) ∧
      (∀ d m j, j < off d (m.embDomain emb) → (g d m).coeff j = 0) ∧
      t 0 0 = 0 ∧ v 0 0 = 1 ∧
      (∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd (θ b.1) ∧ 1 < m b) → t x m = 0 ∧ v x m = 0) ∧
      (∀ x m, (∀ n : ℕ, (t x m) n ≠ 0 → (n : ℤ) + wt x (m.embDomain emb) = 2) ∧
        ∀ k n : ℕ, ((v x m).coeff k) n ≠ 0 →
          (n : ℤ) + 2 * (k : ℤ) + wt x (m.embDomain emb) = 0) ∧
      OrdinaryFourierSolutionValue Y (fun b : ↥U => θ b.1) (fun d => (d, (0 : ℤ)))
        (fun _ => 1) t v
        (fun x m p => ((g x.1 m).coeff (x.2 + off x.1 (m.embDomain emb))).coeff p) := by
  intro D B J rd off θ wt R inc Δ U emb
  let : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  let w := bulkWeightOfFinset degree U
  let pos := bulkPos (U := U)
  have hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart Y) (degree i) :=
    fun i => by rw [hcls i]; exact DirectSum.lof_mem_summand (degree i) (cls i)
  obtain ⟨t,_,ht⟩ := lineTwistedBigJ_qrr Y a ha ha0 V φ degree hφ 𝒜 h𝒜 U
  obtain ⟨u,hu,_⟩ := (inverseEulerQuantumRiemannRoch Y 𝒜 h𝒜 {a} ha0 V
    φ degree cls hcls unitIndex hunit hone).1 pos bulkPos_strictMono w t
  obtain ⟨g,τ,v,hbad,hord,hlo,hrest⟩ := lineQrrOrdinary_solution Y a ha
    (bundleFirstChernDegree Y (V ⟨a, Finset.mem_singleton_self a⟩))
    φ degree cls hcls unitIndex hunit hone 𝒜 h𝒜 U u
  refine ⟨g,τ,v,?_,hlo,hrest⟩
  intro d m j p
  have hoff : off d (m.embDomain emb) = rd d - m.sum (fun b n => (n : ℤ) * bulkLam b.1) := by
    unfold off
    rw [Finsupp.sum_embDomain]
    rfl
  by_cases hb : ∃ b : ↥U, Odd (θ b.1) ∧ 1 < m b
  · rw [hbad d m hb, mul_zero]
    obtain ⟨b,bo,bm⟩ := hb
    have rep : ∃ b, Odd (degree (ofLex b).1 : ℤ) ∧ 1 < (m.embDomain emb) b :=
      ⟨emb b, bo, by rw [Finsupp.embDomain_apply_self]; exact bm⟩
    unfold J
    rw [twistedBigJCoefficient_of_repeated _ _ _ _ _ _ _ rep]
    simp
  by_cases hj : j < off d (m.embDomain emb)
  · have hz : (Δ * g d m).coeff j = 0 := by
      by_contra h
      obtain ⟨i,hi,k,hk,rfl⟩ := HahnSeries.support_mul_subset
        (show j ∈ (Δ * g d m).support from h)
      have hi' : i ∈ (scalarDelSeries (LaurentPolynomial.C E)).support := by
        intro he
        apply hi
        unfold Δ
        rw [HahnSeries.map_coeff, he, map_zero]
      rw [scalarDelSeries_eq, HahnSeries.ofPowerSeries_apply] at hi'
      obtain ⟨n,_,rfl⟩ := HahnSeries.support_embDomain_subset hi'
      change (n : ℤ) + k < _ at hj
      exact hk (hlo d m k (show k < off d (m.embDomain emb) by omega))
    have hzero : (J d (m.embDomain emb) (p+1)).coeff (-j) = 0 := by
      let : Module ℚ HC := Module.compHom _ (algebraMap ℚ ℂ)
      let rank := (∏ b : ({a} : Finset ℤ), equivariantEulerFactor b (-(bundleRank Y (V b) : ℤ)))
      refine centerTwistedBigJ_above φ degree (dualVectors Y φ)
        (gradedBundleEquivariantEulerClass Y {a} V)
        (fun n β x p => (inverseEulerTwistedCorrelator Y {a} ha0 V n p).2 β x)
        rank (rd d) d (by rintro rfl; exact map_zero (bundleFirstChernDegree Y _) ) ?_ ?_
        U m (p+1) (-j) (by
          change m.sum (fun b n => (n : ℤ) * bulkLam b.1) - rd d < -j
          omega)
      · intro n x k
        rw [inverseEulerTwistedCorrelator_eq_qrr, eulerNormalizationTwistedCorrelator_scaling]
        have hw : eulerNormalizationWeight Y ha0 V (Multiplicative.ofAdd d) =
            LaurentPolynomial.C ((a : ℂ) ^ (-rd d)) * LaurentPolynomial.T (-rd d) := by
          rw [eulerNormalizationWeight_apply, Finset.prod_eq_single_of_mem
            (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset ℤ)) (Finset.mem_univ _)]
          · rw [equivariantEulerFactor_def]; rfl
          · intro b _ h
            exact (h (Subtype.ext (Finset.mem_singleton.mp b.2))).elim
        rw [hw]
        let P := twistedCorrelators Y ha0 V n d x k
        rcases ha with h|h
        · exact ⟨P, by simp only [h, Int.cast_neg, Int.cast_one]; rfl⟩
        · rcases Int.even_or_odd (-rd d) with ht|ht
          · exact ⟨P, by rw [ht.neg_one_zpow]; simp only [h, Int.cast_one, one_zpow]; rfl⟩
          · refine ⟨-P, ?_⟩
            rw [ht.neg_one_zpow, map_neg, map_neg, neg_mul, mul_neg, mul_neg, neg_mul, neg_neg]
            simp only [h, Int.cast_one, one_zpow]
            rfl
      · intro b i
        exact ⟨_, normalized_euler_dual_coord Y ha0 V _ _ (dualVectors Y φ i) (φ.coord b)
          (normalized_graded_euler Y ha0 V)⟩
    rw [hz,hzero,smul_zero]
    rfl
  obtain ⟨ev,od,hev,hod,hor⟩ := hord d m hb
  let L := (j - off d (m.embDomain emb)).toNat
  have hjL : (L : ℤ) + off d (m.embDomain emb) = j := by unfold L; omega
  apply φ.repr.injective
  ext b
  obtain ⟨N,hN⟩ := lineQrrStage_scalarDel Y a ha ha0 line V hV E heuler
    φ degree cls hcls unitIndex hunit hone 𝒜 h𝒜 U u g d m ev od hev hod (hlo d m) hor L (p+1) b
  obtain ⟨M,hM⟩ := ht d L (p+1) b m ev od hev hod
  specialize hN (max N M) (le_max_left _ _)
  specialize hM (max N M) (le_max_right _ _)
  rw [hu] at hN
  obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective
    (loopCoord (energyOnEffectiveNumericalClasses Y.over.hom 𝒜) w pos φ
      (max N M) (p+1) b (((qrrNormalizedTwist Y 𝒜 h𝒜 pos bulkPos_strictMono w {a} ha0 V).jFunction
        φ degree hφ t).1 (max N M)))
  have eq := (hN f hf).symm.trans (hM f hf)
  have H : m.sum (fun b n => (n : ℤ) * bulkLam b.1) - L - rd d = -j := by omega
  rw [hjL, add_sub_cancel_right,H] at eq
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hne : (a : ℂ) ≠ 0 := by rcases ha with h|h <;> simp [h]
  apply mul_left_cancel₀ (zpow_ne_zero ((L : ℤ) - m.sum (fun b n => (n : ℤ) * bulkLam b.1)) hne)
  rw [eq, ← mul_assoc, ← zpow_add₀ hne]
  congr 1
  have e : (L : ℤ) - m.sum (fun b n => (n : ℤ) * bulkLam b.1) + j = 2 * j - rd d := by omega
  rw [e, zpow_sub₀ hne, zpow_mul]
  have sq : (a : ℂ) ^ (2 : ℤ) = 1 := by
    rw [show (2 : ℤ) = (↑(2 : ℕ)) by rfl, zpow_natCast]
    rcases ha with h|h <;> simp [h]
  have hinv : (a : ℂ)⁻¹ = a := by rcases ha with h|h <;> simp [h]
  rw [sq, one_zpow, one_div, ← inv_zpow, hinv]


end HodgeAtoms
