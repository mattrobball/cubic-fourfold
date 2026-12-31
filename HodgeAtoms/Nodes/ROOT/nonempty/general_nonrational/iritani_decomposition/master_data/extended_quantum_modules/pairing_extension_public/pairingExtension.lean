module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import Mathlib.RingTheory.MvPolynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension_public.coneBulkZAndParityInvolutions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import Mathlib.Algebra.Homology.GrothendieckAbelian

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped TensorProduct DirectSum

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.CurveEnergyAndConeFiltrations
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I




/-- The graded scalar extension `P_Y^{ext}(f, g) = ∫_Y f(-z) ∪ g(z)` on
`H^*(Y; ℂ) ⊗_ℂ R_Y(b)` for `Y ∈ {X, X̃}`, using the actual Poincaré pairing `P_Y`
from `poincare_pairing`, the actual completed blowup coefficient rings `R_X(b), R_{X̃}(b)`
from `blowupCoefficientRings`, the coefficientwise `z ↦ -z` involution fixing scalars,
Novikov monomials, and bulk coordinates, and the odd-coordinate parity Koszul sign
from `bulk_coordinate_completion`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension"]
noncomputable def pairingExtension
    (N : ℕ)
    (X : Over S[ℂ])
    [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension N X.hom]
    [IsProjective X.hom] [ConnectedSpace X.left]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[ℂ]), ModObj T.X Pline[S[ℂ]] :=
      standardProjectiveLineScalingAction S[ℂ])
    (g : degenerationGeometry X I model)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    [AlgebraicGeometry.IsIntegral I.blowUp]
    [SmoothOfRelativeDimension N (I.blowUpπ ≫ X.hom)]
    [IsProjective (I.blowUpπ ≫ X.hom)]
    [ConnectedSpace I.blowUp] :
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth N X.hom
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    let lat := equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g
    let CX : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.2.1
    let CXtilde : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.2.2
    ∀ (φX : (NX × (Fin 3 → ℤ)) →+ ℝ)
      (hφX : ∀ x ∈ CX, x ≠ 0 → 0 < φX x)
      (φXtilde : (NX × (Fin 3 → ℤ)) →+ ℝ)
      (hφXtilde : ∀ x ∈ CXtilde, x ≠ 0 → 0 < φXtilde x)
      (d : {a : ℕ // 0 < a} → ℕ),
      let bcr := blowupCoefficientRings (K := ℂ) ℂ X I r hr hcodim model g ω
        φX hφX φXtilde hφXtilde d
      let R_X : AlgCat ℂ := bcr.2.1
      let R_Xtilde : AlgCat ℂ := bcr.2.2.1
      let Xtilde : Over S[ℂ] := Over.mk (I.blowUpπ ≫ X.hom)
      let VX := DirectSum ℕ (fun k => Cohomology ℂ (TopCat.of (AlgebraicGeometry.ComplexPoint X)) k)
      let VXtilde := DirectSum ℕ
        (fun k => Cohomology ℂ (TopCat.of (AlgebraicGeometry.ComplexPoint Xtilde)) k)
      ((VX ⊗[ℂ] R_X) →ₗ[ℂ] (VX ⊗[ℂ] R_X) →ₗ[ℂ] R_X) ×
      ((VXtilde ⊗[ℂ] R_Xtilde) →ₗ[ℂ] (VXtilde ⊗[ℂ] R_Xtilde) →ₗ[ℂ] R_Xtilde) := by
  classical
  letI : Smooth X.hom := SmoothOfRelativeDimension.smooth N X.hom
  intro NX lat CX CXtilde φX hφX φXtilde hφXtilde d bcr R_X R_Xtilde Xtilde VX VXtilde
  let polynomialDegree : ℕ →+ ℤ :=
    { toFun := fun j => (j : ℤ) * 2
      map_zero' := by simp
      map_add' := fun a b => by simp [Nat.cast_add, add_mul] }
  let GPoly : ℤ → Submodule ℂ (Polynomial ℂ) := AddMonoidAlgebra.gradeBy ℂ polynomialDegree
  have hPoly_int : DirectSum.IsInternal GPoly :=
    AddMonoidAlgebra.gradeBy.isInternal polynomialDegree
  have hPoly_one : (1 : Polynomial ℂ) ∈ GPoly 0 :=
    SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy ℂ polynomialDegree)
  have hPoly_mul (u v : ℤ) (p : GPoly u) (q : GPoly v) :
      (p : Polynomial ℂ) * q ∈ GPoly (u + v) := SetLike.mul_mem_graded p.2 q.2
  let degL : (NX × (Fin 3 → ℤ)) →+ ℤ := lat.1.2.2.2
  have hφX_nonneg : ∀ c : CX, 0 ≤ φX c.1 := fun c => by
    by_cases h0 : c.1 = 0
    · rw [h0, map_zero]
    · exact le_of_lt (hφX c.1 c.2 h0)
  have hφXtilde_nonneg : ∀ c : CXtilde, 0 ≤ φXtilde c.1 := fun c => by
    by_cases h0 : c.1 = 0
    · rw [h0, map_zero]
    · exact le_of_lt (hφXtilde c.1 c.2 h0)
  have hGPoly_zNeg : ∀ (w : ℤ) (p : Polynomial ℂ),
      p ∈ GPoly w → Polynomial.aeval (-Polynomial.X : Polynomial ℂ) p ∈ GPoly w := by
    have hcoeff : ∀ (p : Polynomial ℂ) (j : ℕ),
        (Polynomial.aeval (-Polynomial.X : Polynomial ℂ) p).coeff j = (-1 : ℂ) ^ j * p.coeff j := by
      intro p
      refine Polynomial.induction_on' p ?_ ?_
      · intro p₁ p₂ hp₁ hp₂ j
        simp only [map_add, Polynomial.coeff_add, hp₁, hp₂, mul_add]
      · intro n a j
        rw [Polynomial.aeval_monomial, Polynomial.algebraMap_eq]
        have hpow : (-Polynomial.X : Polynomial ℂ) ^ n =
            Polynomial.C ((-1 : ℂ) ^ n) * Polynomial.X ^ n := by
          rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow]
        rw [hpow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_monomial]
        by_cases h : n = j
        · subst h; simp [mul_comm]
        · simp [Ne.symm h]
    intro w p hp
    change ∀ j ∈ (Polynomial.aeval (-Polynomial.X : Polynomial ℂ) p).coeff.support,
      polynomialDegree j = w
    intro j hj
    rw [Finsupp.mem_support_iff] at hj
    have hpj : p.coeff j ≠ 0 := fun h0 => hj (by rw [hcoeff, h0, mul_zero])
    exact hp j (Finsupp.mem_support_iff.mpr hpj)
  let srcX := coneBulkGradedCompletion ℂ (Polynomial ℂ) GPoly hPoly_int hPoly_one hPoly_mul
    CX (degL.comp CX.subtype) (φX.comp CX.subtype) hφX_nonneg d
  let srcXtilde := coneBulkGradedCompletion ℂ (Polynomial ℂ) GPoly hPoly_int hPoly_one hPoly_mul
    CXtilde (degL.comp CXtilde.subtype) (φXtilde.comp CXtilde.subtype) hφXtilde_nonneg d
  let invX := coneBulkZAndParityInvolutions ℂ d GPoly hGPoly_zNeg
    CX (degL.comp CX.subtype) (φX.comp CX.subtype) srcX
  let invXtilde := coneBulkZAndParityInvolutions ℂ d GPoly hGPoly_zNeg
    CXtilde (degL.comp CXtilde.subtype) (φXtilde.comp CXtilde.subtype) srcXtilde
  let PX := Classical.choose (poincare_pairing N X)
  letI : AlgebraicGeometry.IsIntegral Xtilde.left := ‹AlgebraicGeometry.IsIntegral I.blowUp›
  letI : SmoothOfRelativeDimension N Xtilde.hom := ‹SmoothOfRelativeDimension N (I.blowUpπ ≫ X.hom)›
  letI : IsProjective Xtilde.hom := ‹IsProjective (I.blowUpπ ≫ X.hom)›
  letI : ConnectedSpace Xtilde.left := ‹ConnectedSpace I.blowUp›
  let PXtilde := Classical.choose (poincare_pairing N Xtilde)
  exact (gradedPairingExtension PX invX.1 invX.2,
    gradedPairingExtension PXtilde invXtilde.1 invXtilde.2)

end HodgeAtoms
