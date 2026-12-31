module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
public import Mathlib.Algebra.Category.AlgCat.FilteredColimits
public import Mathlib.Algebra.Category.AlgCat.Limits
public import Mathlib.Algebra.Category.AlgCat.Symmetric
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyGrading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.coordinatewise_product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series
import StacksFrontier.RingTheory.DividedPowers.TateResolution.ExteriorAlgebraGrading
import TauCeti.LinearAlgebra.ExteriorPower.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety)
  (𝒜 : InvertibleSheaf F.over.left)
  {J : Type} [LinearOrder J] (pos : J → ℕ) (degx : J → ℤ)

/-- Koszul rule for the degreewise images of limit sequences of degrees `u` and `v`. -/
@[blueprint "HodgeAtoms.QRR.qrrRing_degreewise_supercomm"]
theorem qrrRing_degreewise_supercomm (u v : ℤ)
    (x : ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower u).lim)
    (y : ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower v).lim) :
    (degreewiseCompletionOf (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) u x :
        variableRing F 𝒜 pos degx) *
      degreewiseCompletionOf (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) v y =
    if (u : ZMod 2) = 1 ∧ (v : ZMod 2) = 1 then
      -((degreewiseCompletionOf (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) v y :
          variableRing F 𝒜 pos degx) *
        degreewiseCompletionOf (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) u x)
    else
      (degreewiseCompletionOf (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) v y :
          variableRing F 𝒜 pos degx) *
        degreewiseCompletionOf (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) u x := by
  have hdegΓeven : ∀ d : effectiveNumericalCurveClasses F.over.hom,
      Even (novikovDegree F d) := by
    intro d
    rw [novikovDegree_eq_chosenDimension]
    let hd := Smooth.exists_smoothOfRelativeDimension F.structureMap
    letI : SmoothOfRelativeDimension hd.choose F.over.hom := hd.choose_spec
    exact actualNovikovGrading_even F.over hd.choose d
  have hdeg_cast : ∀ i : PolyIndex (effectiveNumericalCurveClasses F.over.hom) degx,
      ((polyDegree (novikovDegree F) degx i : ℤ) : ZMod 2) = (i.2.2.card : ZMod 2) := by
    intro i
    have hΓ0 : ∀ d : effectiveNumericalCurveClasses F.over.hom,
        ((novikovDegree F d : ℤ) : ZMod 2) = 0 := by
      intro d
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast even_iff_two_dvd.mp (hdegΓeven d)
    have h2z : (2 : ZMod 2) = 0 := by decide
    have hev : ∀ (j : {j : J // Even (degx j)}) (n : ℕ),
        (n : ZMod 2) * ((degx j.1 : ℤ) : ZMod 2) = 0 := by
      intro j n
      rw [← Int.cast_natCast n, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast (even_iff_two_dvd.mp j.2).mul_left (n : ℤ)
    have hod : ∀ j : {j : J // Odd (degx j)}, ((degx j.1 : ℤ) : ZMod 2) = 1 := by
      intro j
      obtain ⟨k, hk⟩ := j.2
      rw [hk]
      push_cast
      simp only [h2z, zero_mul, zero_add]
    simp only [polyDegree, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
      Int.cast_natCast, Finsupp.sum, Int.cast_sum, h2z, hΓ0, hev, hod,
      Finset.sum_const_zero, mul_zero, zero_mul, neg_zero, add_zero, zero_add,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hbasis_sign : ∀ (i j : PolyIndex (effectiveNumericalCurveClasses F.over.hom) degx),
      polyBasis (effectiveNumericalCurveClasses F.over.hom) degx i *
          polyBasis (effectiveNumericalCurveClasses F.over.hom) degx j =
        (-1 : ℂ) ^ (i.2.2.card * j.2.2.card) •
          (polyBasis (effectiveNumericalCurveClasses F.over.hom) degx j *
            polyBasis (effectiveNumericalCurveClasses F.over.hom) degx i) := by
    intro ⟨a, m, s⟩ ⟨b, n, t⟩
    classical
    let A := AddMonoidAlgebra.basis (ℕ × effectiveNumericalCurveClasses F.over.hom) ℂ
    let X := MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ
    let Y := (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra
    have hab : ∀ p q : ℕ × effectiveNumericalCurveClasses F.over.hom,
        A p * A q = A (p + q) := fun p q => by simp [A]
    have hmn : ∀ p q : {j : J // Even (degx j)} →₀ ℕ, X p * X q = X (p + q) :=
      fun p q => by simp [X]
    have hB : ∀ i : PolyIndex (effectiveNumericalCurveClasses F.over.hom) degx,
        polyBasis (effectiveNumericalCurveClasses F.over.hom) degx i =
          (A i.1 ⊗ₜ[ℂ] (X i.2.1 ⊗ₜ[ℂ] Y i.2.2) :
            Poly (effectiveNumericalCurveClasses F.over.hom) degx) :=
      fun i => polyBasis_apply degx i
    have hmul : ∀ (p q : ℕ × effectiveNumericalCurveClasses F.over.hom)
        (m n : {j : J // Even (degx j)} →₀ ℕ)
        (s t : Finset {j : J // Odd (degx j)}),
        polyBasis (effectiveNumericalCurveClasses F.over.hom) degx (p, (m, s)) *
            polyBasis (effectiveNumericalCurveClasses F.over.hom) degx (q, (n, t)) =
          (A (p + q) ⊗ₜ[ℂ] (X (m + n) ⊗ₜ[ℂ] (Y s * Y t)) :
            Poly (effectiveNumericalCurveClasses F.over.hom) degx) := by
      intro p q m n s t
      rw [hB, hB, ← hab, ← hmn]
      change (A p ⊗ₜ[ℂ] (X m ⊗ₜ[ℂ] Y s) * A q ⊗ₜ[ℂ] (X n ⊗ₜ[ℂ] Y t) :
        Poly (effectiveNumericalCurveClasses F.over.hom) degx) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    have hY : Y s * Y t = (-1 : ℂ) ^ (s.card * t.card) • (Y t * Y s) :=
      Stacks.ExteriorAlgebra.mul_comm_exteriorPower (ExteriorAlgebra.basis_mem_exteriorPower _ s)
        (ExteriorAlgebra.basis_mem_exteriorPower _ t)
    rw [hmul, hmul, hY, add_comm b a, add_comm n m]
    simp only [TensorProduct.tmul_smul]
    rfl
  have hsign : ∀ (i j : PolyIndex (effectiveNumericalCurveClasses F.over.hom) degx),
      (-1 : ℂ) ^ (i.2.2.card * j.2.2.card) =
        (if ((polyDegree (novikovDegree F) degx i : ℤ) : ZMod 2) = 1 ∧
            ((polyDegree (novikovDegree F) degx j : ℤ) : ZMod 2) = 1
          then (-1 : ℂ) else 1) := by
    intro i j
    have h2z : (2 : ZMod 2) = 0 := by decide
    have hcast0 : ∀ {c : ℕ}, Even c → ((c : ZMod 2)) = 0 := fun hc =>
      ZMod.natCast_eq_zero_iff_even.mpr hc
    have hcast1 : ∀ {c : ℕ}, Odd c → ((c : ZMod 2)) = 1 := by
      intro c hc
      obtain ⟨k, hk⟩ := hc
      rw [hk]
      push_cast
      simp only [h2z, zero_mul, zero_add]
    rw [hdeg_cast i, hdeg_cast j]
    rcases Nat.even_or_odd i.2.2.card with hi | hi <;>
      rcases Nat.even_or_odd j.2.2.card with hj | hj
    · rw [if_neg (fun h => by rw [hcast0 hi] at h; exact zero_ne_one h.1),
        Even.neg_one_pow (hi.mul_right _)]
    · rw [if_neg (fun h => by rw [hcast0 hi] at h; exact zero_ne_one h.1),
        Even.neg_one_pow (hi.mul_right _)]
    · rw [if_neg (fun h => by rw [hcast0 hj] at h; exact zero_ne_one h.2),
        Even.neg_one_pow (hj.mul_left _)]
    · rw [if_pos ⟨hcast1 hi, hcast1 hj⟩, Odd.neg_one_pow (hi.mul hj)]
  have hpoly_smul : ∀ (a b : ℤ)
      (X : ↥((polyGrading (novikovDegree F) degx).piece a))
      (Y : ↥((polyGrading (novikovDegree F) degx).piece b)),
      (X : Poly (effectiveNumericalCurveClasses F.over.hom) degx) *
          (Y : Poly (effectiveNumericalCurveClasses F.over.hom) degx) =
        (if (a : ZMod 2) = 1 ∧ (b : ZMod 2) = 1 then (-1 : ℂ) else 1) •
          ((Y : Poly (effectiveNumericalCurveClasses F.over.hom) degx) *
            (X : Poly (effectiveNumericalCurveClasses F.over.hom) degx)) := by
    intro a b X Y
    have key : ∀ X ∈ (polyGrading (novikovDegree F) degx).piece a,
        ∀ Y ∈ (polyGrading (novikovDegree F) degx).piece b,
        X * Y = (if (a : ZMod 2) = 1 ∧ (b : ZMod 2) = 1 then (-1 : ℂ) else 1) • (Y * X) := by
      intro X hX
      rw [polyGrading_piece_eq_span] at hX
      induction hX using Submodule.span_induction with
      | mem X hX =>
        obtain ⟨i, hi, rfl⟩ := hX
        have hi' : polyDegree (novikovDegree F) degx i = a := hi
        intro Y hY
        rw [polyGrading_piece_eq_span] at hY
        induction hY using Submodule.span_induction with
        | mem Y hY =>
          obtain ⟨j, hj, rfl⟩ := hY
          have hj' : polyDegree (novikovDegree F) degx j = b := hj
          rw [hbasis_sign i j, hsign i j, hi', hj']
        | zero =>
          by_cases h : (a : ZMod 2) = 1 ∧ (b : ZMod 2) = 1 <;>
            simp only [h, ↓reduceIte, mul_zero, zero_mul, smul_zero]
        | add Y₁ Y₂ _ _ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂, smul_add]
        | smul r Y _ ih => rw [mul_smul_comm, smul_mul_assoc, ih, smul_comm]
      | zero =>
        intro Y _
        by_cases h : (a : ZMod 2) = 1 ∧ (b : ZMod 2) = 1 <;>
          simp only [h, ↓reduceIte, mul_zero, zero_mul, smul_zero]
      | add X₁ X₂ _ _ ih₁ ih₂ =>
        intro Y hY
        rw [add_mul, mul_add, ih₁ Y hY, ih₂ Y hY, smul_add]
      | smul r X _ ih =>
        intro Y hY
        rw [smul_mul_assoc, mul_smul_comm, ih Y hY, smul_comm]
    exact key X.1 X.2 Y.1 Y.2
  have hpoly : ∀ (a b : ℤ)
      (X : ↥((polyGrading (novikovDegree F) degx).piece a))
      (Y : ↥((polyGrading (novikovDegree F) degx).piece b)),
      (X : Poly (effectiveNumericalCurveClasses F.over.hom) degx) *
          (Y : Poly (effectiveNumericalCurveClasses F.over.hom) degx) =
        (if (a : ZMod 2) = 1 ∧ (b : ZMod 2) = 1
          then -((Y : Poly (effectiveNumericalCurveClasses F.over.hom) degx) *
            (X : Poly (effectiveNumericalCurveClasses F.over.hom) degx))
          else (Y : Poly (effectiveNumericalCurveClasses F.over.hom) degx) *
            (X : Poly (effectiveNumericalCurveClasses F.over.hom) degx)) := by
    intro a b X Y
    rw [hpoly_smul a b X Y]
    by_cases h : (a : ZMod 2) = 1 ∧ (b : ZMod 2) = 1
    · rw [if_pos h, if_pos h]
      exact neg_one_smul ℂ _
    · rw [if_neg h, if_neg h]
      exact one_smul ℂ _
  have lof_cast : ∀ {a b : ℤ} (h : a = b) (p : ↥(((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower a).lim)),
      degreewiseCompletionOf (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) b (cast (congrArg (fun w => ↥(((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower w).lim)) h) p) =
        degreewiseCompletionOf (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) a p := by
    intro a b h p
    cases h
    rfl
  have limequiv_cast : ∀ {a b : ℤ} (h : a = b) (p : ↥(((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower a).lim)) (n : ℕ),
      ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTowerLimEquiv b (cast (congrArg (fun w => ↥(((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower w).lim)) h) p)).1 n =
        cast (congrArg (fun w => ↥((polyGrading (novikovDegree F) degx).piece w) ⧸
          ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n).restrictScalars ℂ).comap
            ((polyGrading (novikovDegree F) degx).piece w).subtype) h)
          (((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTowerLimEquiv a p).1 n) := by
    intro a b h p n
    cases h
    rfl
  have quot_cast : ∀ {a b : ℤ} (h : a = b) (n : ℕ)
      (p : ↥((polyGrading (novikovDegree F) degx).piece a)),
      cast (congrArg (fun w => ↥((polyGrading (novikovDegree F) degx).piece w) ⧸
          ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n).restrictScalars ℂ).comap
            ((polyGrading (novikovDegree F) degx).piece w).subtype) h)
          (Submodule.Quotient.mk p) =
        Submodule.Quotient.mk (cast (congrArg
          (fun w => ↥((polyGrading (novikovDegree F) degx).piece w)) h) p) := by
    intro a b h n p
    cases h
    rfl
  have cast_val : ∀ {a b : ℤ} (h : a = b)
      (p : ↥((polyGrading (novikovDegree F) degx).piece a)),
      (cast (congrArg (fun w => ↥((polyGrading (novikovDegree F) degx).piece w)) h) p).1 =
        (p : Poly (effectiveNumericalCurveClasses F.over.hom) degx) := by
    intro a b h p
    cases h
    rfl
  rw [degreewiseCompletionOf_mul, degreewiseCompletionOf_mul,
    ← lof_cast (add_comm v u) ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).coordinatewiseProduct v u y x)]
  by_cases hodd : (u : ZMod 2) = 1 ∧ (v : ZMod 2) = 1
  · rw [if_pos hodd, ← map_neg (degreewiseCompletionOf (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) (u + v))]
    congr 1
    apply ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTowerLimEquiv (u + v)).injective
    apply Subtype.ext
    funext n
    obtain ⟨gx, hgx⟩ := degreewiseCompletion_exists_rep (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) n u x
    obtain ⟨gy, hgy⟩ := degreewiseCompletion_exists_rep (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) n v y
    have hcx : ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTowerLimEquiv u x).1 n = Submodule.Quotient.mk gx := by
      rw [(polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTowerLimEquiv_apply]
      exact hgx
    have hcy : ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTowerLimEquiv v y).1 n = Submodule.Quotient.mk gy := by
      rw [(polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTowerLimEquiv_apply]
      exact hgy
    have hnegcoord : ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTowerLimEquiv (u + v)
        (-cast (congrArg (fun w => ↥(((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower w).lim)) (add_comm v u))
          ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).coordinatewiseProduct v u y x))).1 n =
        -(((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTowerLimEquiv (u + v)
          (cast (congrArg (fun w => ↥(((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower w).lim)) (add_comm v u))
            ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).coordinatewiseProduct v u y x))).1 n) := by
      rw [(polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTowerLimEquiv_apply,
        (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTowerLimEquiv_apply]
      have hval : ((-cast (congrArg (fun w => ↥(((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower w).lim)) (add_comm v u)) ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).coordinatewiseProduct v u y x))).1 n =
          -(((cast (congrArg (fun w => ↥(((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTower w).lim)) (add_comm v u)) ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).coordinatewiseProduct v u y x))).1 n) := by
        simp only [Submodule.coe_neg, Pi.neg_apply]
      rw [hval]
      exact map_neg _ _
    rw [(polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).coordinatewiseProduct_apply, hnegcoord]
    rw [limequiv_cast]
    simp only [(polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).coordinatewiseProduct_apply, hcx, hcy,
      (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).product_mk]
    rw [quot_cast, ← Submodule.Quotient.mk_neg]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    simp only [Submodule.coe_neg]
    rw [cast_val]
    have hxy := hpoly u v gx gy
    rw [if_pos hodd] at hxy
    exact hxy
    all_goals exact add_comm v u
  · rw [if_neg hodd]
    congr 1
    apply ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTowerLimEquiv (u + v)).injective
    apply Subtype.ext
    funext n
    obtain ⟨gx, hgx⟩ := degreewiseCompletion_exists_rep (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) n u x
    obtain ⟨gy, hgy⟩ := degreewiseCompletion_exists_rep (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) n v y
    have hcx : ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTowerLimEquiv u x).1 n = Submodule.Quotient.mk gx := by
      rw [(polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTowerLimEquiv_apply]
      exact hgx
    have hcy : ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTowerLimEquiv v y).1 n = Submodule.Quotient.mk gy := by
      rw [(polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).quotientTowerLimEquiv_apply]
      exact hgy
    rw [limequiv_cast]
    simp only [(polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).coordinatewiseProduct_apply, hcx, hcy,
      (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).product_mk]
    rw [quot_cast]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    rw [cast_val]
    have hxy := hpoly u v gx gy
    rw [if_neg hodd] at hxy
    exact hxy
    all_goals exact add_comm v u

end HodgeAtoms.QRR
