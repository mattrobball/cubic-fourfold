module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelLoopCohomologyRing
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic

public noncomputable section

open scoped BigOperators

namespace HodgeAtoms

/-- Expand `z^e ∏_{j ∈ K} (η + j z)^{N j}` over `ℕ` into a finite sum of monomials indexed
by a finite set of natural numbers, each of total degree `e + ∑_{r ∈ K} N r`. Because the
identity holds in `MvPolynomial Bool ℕ`, it specializes to any commutative semiring and to
Borel loop cohomology with either sign. -/
theorem contactProduct_nat_expansion (K : Finset ℕ) (e : ℕ) (N : ℕ → ℕ) :
    ∃ (s : Finset ℕ) (k i a : ℕ → ℕ),
      (MvPolynomial.X false ^ e *
          ∏ j ∈ K, (MvPolynomial.X true + j • MvPolynomial.X false) ^ N j :
            MvPolynomial Bool ℕ) =
        ∑ j ∈ s, a j • (MvPolynomial.X true ^ i j * MvPolynomial.X false ^ k j) ∧
      ∀ j ∈ s, i j + k j = e + ∑ r ∈ K, N r := by
  classical
  let P : MvPolynomial Bool ℕ :=
    MvPolynomial.X false ^ e *
      ∏ j ∈ K, (MvPolynomial.X true + j • MvPolynomial.X false) ^ N j
  have hPhom : P.IsHomogeneous (e + ∑ r ∈ K, N r) := by
    have hX0 : (MvPolynomial.X false : MvPolynomial Bool ℕ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℕ false
    have hX1 : (MvPolynomial.X true : MvPolynomial Bool ℕ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℕ true
    have he : ((MvPolynomial.X false : MvPolynomial Bool ℕ) ^ e).IsHomogeneous e := by
      simpa using hX0.pow e
    have hprod : (∏ j ∈ K, (MvPolynomial.X true + j • MvPolynomial.X false :
        MvPolynomial Bool ℕ) ^ N j).IsHomogeneous (∑ r ∈ K, N r) := by
      refine MvPolynomial.IsHomogeneous.prod K _ _ fun j _ => ?_
      have hlin : (MvPolynomial.X true + j • MvPolynomial.X false :
          MvPolynomial Bool ℕ).IsHomogeneous 1 := by
        rw [MvPolynomial.smul_eq_C_mul]
        exact hX1.add (MvPolynomial.isHomogeneous_C_mul_X j false)
      simpa using hlin.pow (N j)
    exact he.mul hprod
  let equiv := P.support.equivFin
  let deg : ℕ → (Bool →₀ ℕ) := fun j =>
    if h : j < P.support.card then (equiv.symm ⟨j, h⟩).1 else 0
  refine ⟨Finset.range P.support.card, fun j => deg j false, fun j => deg j true,
    fun j => P.coeff (deg j), ?_, ?_⟩
  · change P = _
    conv_lhs => rw [MvPolynomial.as_sum P]
    refine Finset.sum_bij (fun d hd => (equiv ⟨d, hd⟩).1)
      (fun d hd => Finset.mem_range.mpr (equiv ⟨d, hd⟩).2)
      (fun d₁ hd₁ d₂ hd₂ h => by
        have hfin : equiv ⟨d₁, hd₁⟩ = equiv ⟨d₂, hd₂⟩ := Fin.ext h
        exact congrArg Subtype.val (equiv.injective hfin))
      (fun j hj => by
        have hlt : j < P.support.card := Finset.mem_range.mp hj
        refine ⟨(equiv.symm ⟨j, hlt⟩).1, (equiv.symm ⟨j, hlt⟩).2, ?_⟩
        simp)
      (fun d hd => ?_)
    have hlt : (equiv ⟨d, hd⟩).1 < P.support.card := (equiv ⟨d, hd⟩).2
    have hdeg : deg (equiv ⟨d, hd⟩).1 = d := by
      simp only [deg, hlt, ↓reduceDIte]
      have hfin : (⟨(equiv ⟨d, hd⟩).1, hlt⟩ : Fin P.support.card) = equiv ⟨d, hd⟩ := rfl
      rw [hfin, Equiv.symm_apply_apply]
    dsimp only
    rw [hdeg, MvPolynomial.monomial_eq]
    have hprod : (d.prod fun b n => (MvPolynomial.X b : MvPolynomial Bool ℕ) ^ n) =
        MvPolynomial.X true ^ d true * MvPolynomial.X false ^ d false := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
      rw [huniv, Finset.prod_pair (by decide)]
    rw [hprod, ← MvPolynomial.smul_eq_C_mul]
  · intro j hj
    have hlt : j < P.support.card := Finset.mem_range.mp hj
    have hmem : deg j ∈ P.support := by
      simp only [deg, hlt, ↓reduceDIte]
      exact (equiv.symm ⟨j, hlt⟩).2
    have hdeg := hPhom (MvPolynomial.mem_support_iff.mp hmem)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    have hsum : (deg j).sum (fun _ n => n) = deg j true + deg j false := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
    exact hsum.symm.trans hdeg

/-- Specialize a natural-number expansion of `z^e ∏_{j ∈ K} (η + j z)^{N j}` to the Borel
loop cohomology ring for either sign (`λ + j z` when `plus = true`, `λ - j z` when
`plus = false`), and cancel any common power of `λ` from a polynomial correlator relation
with those coefficients. -/
theorem contactProduct_borelLoop_expansion
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (plus : Bool) (K : Finset ℕ) (e : ℕ) (N : ℕ → ℕ)
    (s : Finset ℕ) (k i a : ℕ → ℕ)
    (hnat : (MvPolynomial.X false ^ e *
        ∏ j ∈ K, (MvPolynomial.X true + j • MvPolynomial.X false) ^ N j :
          MvPolynomial Bool ℕ) =
      ∑ j ∈ s, a j • (MvPolynomial.X true ^ i j * MvPolynomial.X false ^ k j)) :
    let ev := Polynomial.aeval (R := ℂ) (borelLambda F ℂ)
    let L : ℕ → MvPolynomial Bool ℂ := fun j =>
      if plus then MvPolynomial.X true + (j : ℂ) • MvPolynomial.X false
      else MvPolynomial.X true - (j : ℂ) • MvPolynomial.X false
    let pLam : Polynomial ℂ := if plus then Polynomial.X else -Polynomial.X
    let sgn : ℂ := if plus then 1 else (-1 : ℂ) ^ (∑ j ∈ K, N j)
    let c : ℕ → Polynomial ℂ := fun j => Polynomial.C (sgn * (a j : ℂ))
    algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)
        (MvPolynomial.X false ^ e * ∏ j ∈ K, L j ^ N j) =
      ∑ j ∈ s, Polynomial.monomial (k j) (ev (c j) * ev pLam ^ i j) ∧
    ∀ (e_lam : ℕ) (v : ℕ → Polynomial ℂ),
      (∑ j ∈ s, (Polynomial.X ^ e_lam * Polynomial.C (a j : ℂ)) * v j = 0) →
      ∑ j ∈ s, c j * v j = 0 := by
  intro ev L pLam sgn c
  have hXfalse : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)
      (MvPolynomial.X false) = Polynomial.X :=
    borelLoopParamCenterHom_X_false F _
  have hXtrue : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)
      (MvPolynomial.X true) = Polynomial.C (borelLambda F ℂ) :=
    borelLoopParamCenterHom_X_true F _
  let yVar : MvPolynomial Bool ℂ := if plus then MvPolynomial.X true else -MvPolynomial.X true
  let Φ : MvPolynomial Bool ℕ →+* MvPolynomial Bool ℂ :=
    MvPolynomial.eval₂Hom (Nat.castRingHom (MvPolynomial Bool ℂ))
      (fun b : Bool => if b then yVar else MvPolynomial.X false)
  have hΦ := congrArg (fun q => MvPolynomial.C sgn * Φ q) hnat
  have hmv_lhs : MvPolynomial.C sgn *
      Φ (MvPolynomial.X false ^ e *
        ∏ j ∈ K, (MvPolynomial.X true + j • MvPolynomial.X false) ^ N j) =
      MvPolynomial.X false ^ e * ∏ j ∈ K, L j ^ N j := by
    rw [map_mul, map_pow, map_prod]
    have hxf : Φ (MvPolynomial.X false) = MvPolynomial.X false := by simp [Φ]
    have hxt : Φ (MvPolynomial.X true) = yVar := by simp [Φ]
    rw [hxf]
    have hfac : ∀ j ∈ K, Φ ((MvPolynomial.X true + j • MvPolynomial.X false :
        MvPolynomial Bool ℕ) ^ N j) = (yVar + (j : ℂ) • MvPolynomial.X false) ^ N j := by
      intro j _
      rw [map_pow, map_add, nsmul_eq_mul, map_mul, map_natCast, hxt, hxf,
        MvPolynomial.smul_eq_C_mul, map_natCast]
    rw [Finset.prod_congr rfl hfac]
    cases plus with
    | true =>
      have hsgn : sgn = 1 := rfl
      have hy : yVar = MvPolynomial.X true := rfl
      rw [hsgn, map_one, one_mul, hy]
      rfl
    | false =>
      have hsgn : MvPolynomial.C sgn = ∏ j ∈ K, (-1 : MvPolynomial Bool ℂ) ^ N j := by
        dsimp only [sgn]
        rw [ite_eq_right Bool.false_ne_true, map_pow, map_neg, map_one, ← Finset.prod_pow_eq_pow_sum]
      have hy : yVar = -MvPolynomial.X true := rfl
      rw [hsgn, hy, mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← mul_pow]
      congr 1
      dsimp only [L]
      rw [ite_eq_right Bool.false_ne_true]
      ring
  have hmv_rhs : MvPolynomial.C sgn *
      Φ (∑ j ∈ s, a j • (MvPolynomial.X true ^ i j * MvPolynomial.X false ^ k j)) =
      ∑ j ∈ s, MvPolynomial.C (sgn * (a j : ℂ)) * (yVar ^ i j * MvPolynomial.X false ^ k j) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [nsmul_eq_mul, map_mul, map_natCast, map_mul, map_pow, map_pow]
    have hxf : Φ (MvPolynomial.X false) = MvPolynomial.X false := by simp [Φ]
    have hxt : Φ (MvPolynomial.X true) = yVar := by simp [Φ]
    rw [hxf, hxt, ← mul_assoc, ← map_natCast MvPolynomial.C (a j), ← map_mul]
  have hmv : MvPolynomial.X false ^ e * ∏ j ∈ K, L j ^ N j =
      ∑ j ∈ s, MvPolynomial.C (sgn * (a j : ℂ)) * (yVar ^ i j * MvPolynomial.X false ^ k j) :=
    hmv_lhs.symm.trans (hΦ.trans hmv_rhs)
  have hy_map : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ) yVar =
      Polynomial.C (ev pLam) := by
    cases plus with
    | true =>
      have hy : yVar = MvPolynomial.X true := rfl
      have hp : ev pLam = borelLambda F ℂ := by simp [ev, pLam]
      rw [hy, hp, hXtrue]
    | false =>
      have hy : yVar = -MvPolynomial.X true := rfl
      have hp : ev pLam = -borelLambda F ℂ := by simp [ev, pLam]
      rw [hy, hp, map_neg, hXtrue, Polynomial.C_neg]
  constructor
  · rw [hmv, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)),
      borelLoopAlgebra_algebraMap_C,
      map_mul (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)),
      map_pow, map_pow, hy_map, hXfalse,
      ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
    have hevc : ev (c j) = algebraMap ℂ (BorelCohomologyRing F ℂ) (sgn * (a j : ℂ)) := by
      simp [ev, c]
    rw [hevc]
  · intro e_lam v hv
    have hv' : Polynomial.X ^ e_lam * ∑ j ∈ s, Polynomial.C (a j : ℂ) * v j = 0 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm).trans hv
    have hXne : (Polynomial.X : Polynomial ℂ) ^ e_lam ≠ 0 := pow_ne_zero e_lam Polynomial.X_ne_zero
    have hzero : ∑ j ∈ s, Polynomial.C (a j : ℂ) * v j = 0 :=
      (mul_eq_zero.mp hv').resolve_left hXne
    have hmul : Polynomial.C sgn * ∑ j ∈ s, Polynomial.C (a j : ℂ) * v j = 0 := by
      rw [hzero, mul_zero]
    rw [Finset.mul_sum] at hmul
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hmul
    simp only [c, map_mul, mul_assoc]

end HodgeAtoms
