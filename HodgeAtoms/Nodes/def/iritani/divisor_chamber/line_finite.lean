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
public import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_basis
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_pair
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.divisor_glue
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.stages.api
import TauCeti.Algebra.Polynomial.Laurent.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical LaurentPolynomial TensorProduct DirectSum
namespace HodgeAtoms
open QRR
variable (Y : SmoothProjectiveComplexVariety)
local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials
/-- The signed line transform on each finite alphabet after QRR inversion. -/
theorem lineDivisor_finite
    [T2Space (ComplexPoint Y.over)] [SecondCountableTopology (ComplexPoint Y.over)]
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
    (hclass : -E.val = DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
      (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) 2
        ((integralCoefficientMap (TopCat.of (ComplexPoint Y.over)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
            (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.over.left)
              (FiniteLocallyFreeSheaf.det (V ⟨a, Finset.mem_singleton_self a⟩)))))))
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
      rd d - m.sum (fun b k => (k : ℤ) * (ofLex (ofLex b).2).2)
    let θ (b : B) := (degree (ofLex b).1 : ℤ)
    let wt (x : D × ℤ) (m : B →₀ ℕ) :=
      2 * numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
        (TopologicalSpace.dim Y.over.left) x.1 - 2 * x.2 +
      m.sum (fun b k => (k : ℤ) * (2 - θ b - 2 * ((ofLex (ofLex b).2).1 : ℤ)))
    ∀ U : Finset B, let emb := Function.Embedding.subtype (· ∈ U)
    ∃ (g : D → (↥U →₀ ℕ) → LaurentSeries (LaurentPolynomial HC))
      (t : D × ℤ → (↥U →₀ ℕ) → HC) (v : D × ℤ → (↥U →₀ ℕ) → Polynomial HC),
      (∀ d m j p, ((g d m).coeff j).coeff p =
        (a : ℂ) ^ j • (J d (m.embDomain emb) (p+1)).coeff (-j)) ∧
      t 0 0 = 0 ∧ v 0 0 = 1 ∧
      (∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd (θ b.1) ∧ 1 < m b) → t x m = 0 ∧ v x m = 0) ∧
      (∀ x m, (∀ n : ℕ, (t x m) n ≠ 0 → (n : ℤ) + wt x (m.embDomain emb) = 2) ∧
        ∀ k n : ℕ, ((v x m).coeff k) n ≠ 0 →
          (n : ℤ) + 2 * (k : ℤ) + wt x (m.embDomain emb) = 0) ∧
      OrdinaryFourierSolutionValue Y (fun b : ↥U => θ b.1) (fun d => (d, (0 : ℤ)))
        (fun _ => 1) t v
        (fun x m p => ((divisorTransform (LaurentPolynomial.C E.val) (g x.1 m)).coeff (x.2 + off x.1 (m.embDomain emb))).coeff p) := by

  intro D B J rd off θ wt U emb
  let R := ↥(Subalgebra.center ℂ HC)
  let : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  let inc := AddMonoidAlgebra.mapRingHom ℤ (Subalgebra.center ℂ HC).val.toRingHom
  let Δ := (scalarDelSeries (LaurentPolynomial.C E)).map inc
  let detN := FiniteLocallyFreeSheaf.det (V ⟨a, Finset.mem_singleton_self a⟩)
  let ρ := degreeOnNumericalQuotient Y.over.hom detN
  let weight (b : B) : ℤ := 2 - θ b - 2 * ((ofLex (ofLex b).2).1 : ℤ)
  let lo (d : glueCurveGroup Y) (m : ↥U →₀ ℕ) :=
    ρ d - m.sum (fun u n => (n : ℤ) * bulkLam u.1)
  have hodd (b : B) : Odd (θ b) ↔ Odd (weight b) := by
    unfold weight
    rw [Int.odd_iff,Int.odd_iff]
    omega
  obtain ⟨g,t,v,hg,hlo,ht,hv,hs,hw,ho⟩ := lineOrdinaryPair Y a ha ha0 line V hV E heuler
    φ degree cls hcls unitIndex hunit hone 𝒜 h𝒜 U
  have hoff (d : D) (m : ↥U →₀ ℕ) :
      rd d - (m.embDomain emb).sum (fun b k => (k : ℤ) * bulkLam b) = lo d.val m := by
    unfold rd lo
    rw [Finsupp.sum_embDomain,bundleFirstChernDegree_apply]
    rfl
  have hwt (x : D × ℤ) (m : ↥U →₀ ℕ) : wt x (m.embDomain emb) =
      (letI := smoothOfRelativeDimension_dim Y
       HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
          Y.over (TopologicalSpace.dim Y.over.left) x.1 - 2 * x.2 +
          m.sum (fun u n => (n : ℤ) * weight u.1)) := by
    unfold wt
    rw [Finsupp.sum_embDomain,actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree]
    rfl
  obtain ⟨N,b,deg,Bp,cor,u,r₀,δ,op,c,hin,hbu,hdu,hdr,hb,hSu,hSr,hc,hδ,hpow⟩ :=
    exists_line_divisor_basis Y detN (-E.val) hclass
  have hN (i : ℕ) (x : HC) : c^i • ((op^i) x) = E.val^i * x := by
    rw [hpow]
    induction i generalizing x with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,pow_succ,pow_succ,mul_assoc ((-E.val)^i),mul_assoc (E.val ^ i),
        neg_mul,mul_smul,neg_one_smul,mul_neg,neg_neg]
      exact ih _
  have hC (a : ℂ) : inc (algebraMap ℂ (LaurentPolynomial R) a) =
      LaurentPolynomial.C (algebraMap ℂ HC a) := by
    rw [LaurentPolynomial.algebraMap_apply]
    exact LaurentPolynomial.mapRingHom_C _ _
  have hvo : OrdinaryFourierSolutionValue Y (fun u : ↥U => θ u.1) (fun d => (d,0))
      (fun _ => 1) t v (fun x m p => ((g x.1 m).coeff (x.2 + lo x.1.val m)).coeff p) := by
    simp_rw [← hoff]
    exact ho
  obtain ⟨t',v',ht',hv',hs',hw',ho'⟩ := divisor_glue_solution Y θ weight bulkLam hodd
    ρ E.val inc hC (fun j => LaurentPolynomial.mapRingHom_T _ _) (LaurentPolynomial.C E)
    (LaurentPolynomial.mapRingHom_C _ _) b deg Bp cor u r₀ δ op c hin hbu hdu hdr hb
    hSu hSr hc hδ hN U g lo (fun _ _ => rfl)
    (fun d m j hj => hlo d m j (by rw [← hoff] at hj; exact hj)) t v ht (by simpa using hv) hs
    (fun x m => by
      obtain ⟨h1,h2⟩ := hw x m
      refine ⟨fun a ha => ?_,fun k a ha => ?_⟩
      · by_contra hn
        exact ha (by rw [← hwt]; exact h1 a hn)
      · by_contra hn
        exact ha (by rw [← hwt]; exact h2 k a hn)) hvo
  refine ⟨fun d m => Δ * g d m,t',v',hg,ht',by simpa using hv',hs',?_,?_⟩
  · intro x m
    rw [hwt]
    exact ⟨fun n hn => Classical.byContradiction fun h => hn ((hw' x m).1 n h),
      fun k n hn => Classical.byContradiction fun h => hn ((hw' x m).2 k n h)⟩
  · unfold off
    simp_rw [← bulkLam_eq,hoff]
    rw [show LaurentPolynomial.C E.val = inc (LaurentPolynomial.C E) from
      (LaurentPolynomial.mapRingHom_C (Subalgebra.center ℂ HC).val.toRingHom E).symm]
    exact ho'
end HodgeAtoms
