module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.lambda_power

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

set_option quotPrecheck false

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The polynomial coordinates, in a homogeneous `Polynomial ℂ`-basis of the Borel ring whose
basis elements are concentrated in twice-indexed degrees, of a class concentrated in degree
`d` vanish outside the expected degree. This is the input-weight condition on the frame. -/
theorem borelCohomologyRing_repr_coeff_eq_zero_of_homogeneous
    {N : ℕ}
    [Module (Polynomial ℂ) (BorelCohomologyRing Y ℂ)]
    (b : Module.Basis (Fin N) (Polynomial ℂ) (BorelCohomologyRing Y ℂ))
    (degree : Fin N → ℕ)
    (hdeg : ∀ i k, k ≠ degree i → (b i) k = 0)
    (hcompHom : ∀ (p : Polynomial ℂ) (y : BorelCohomologyRing Y ℂ),
      p • y = Polynomial.aeval (R := ℂ) (borelLambda Y ℂ) p * y)
    {d : ℕ} (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y d)) (a : Fin N) (k : ℕ)
    (hk : (b.repr (DirectSum.of _ d v) a).coeff k ≠ 0) :
    degree a + 2 * k = d := by
  classical
  set s := b.repr (DirectSum.of _ d v) with hs
  -- Step 1: `borelLambda` is concentrated in degree two
  have hLamPow : ∀ j n : ℕ, n ≠ 2 * j → ((borelLambda Y ℂ) ^ j : BorelCohomologyRing Y ℂ) n = 0 := by
    intro j n hn
    obtain ⟨x, hx⟩ := borelLambda_pow_eq_of Y j
    rw [hx]
    exact DirectSum.of_eq_of_ne _ _ _ hn
  -- Step 2: the action of `Polynomial ℂ` on the Borel ring is through `Polynomial.aeval borelLambda`
  have hsmul : ∀ (p : Polynomial ℂ) (y : BorelCohomologyRing Y ℂ),
      p • y = Polynomial.aeval (R := ℂ) (borelLambda Y ℂ) p * y := hcompHom
  have hpow : ∀ j : ℕ,
      Polynomial.aeval (R := ℂ) (borelLambda Y ℂ) (Polynomial.X ^ j) = (borelLambda Y ℂ) ^ j := by
    intro j
    rw [map_pow, Polynomial.aeval_X]
  -- the basis elements are concentrated in their degree
  have hb : ∀ i : Fin N,
      b i = DirectSum.of (fun n : ℕ => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n)) (degree i)
        ((b i) (degree i)) := by
    intro i
    apply DirectSum.ext
    intro n
    by_cases hn : n = degree i
    · subst hn
      rw [DirectSum.of_eq_same]
    · have h0 : (DirectSum.of (fun n : ℕ => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n))
          (degree i) ((b i) (degree i))) n = 0 :=
        DirectSum.of_eq_of_ne _ _ _ hn
      rw [h0]
      exact hdeg i n hn
  -- Step 3: the elements `X ^ j • b i` are concentrated in degree `degree i + 2 * j`
  have hu : ∀ (i : Fin N) (j n : ℕ), n ≠ degree i + 2 * j →
      ((Polynomial.X ^ j : Polynomial ℂ) • b i) n = 0 := by
    intro i j n hn
    obtain ⟨x, hx⟩ := borelLambda_pow_eq_of Y j
    rw [hsmul, hpow j, hb i, hx, DirectSum.of_mul_of]
    apply DirectSum.of_eq_of_ne
    omega
  let c : Fin N × ℕ → ℂ := fun p => (s p.1).coeff p.2
  let u : Fin N × ℕ → BorelCohomologyRing Y ℂ :=
    fun p => (Polynomial.X ^ p.2 : Polynomial ℂ) • b p.1
  let K : ℕ := (Finset.univ.sup fun i : Fin N => (s i).natDegree) + 1
  let T : Finset (Fin N × ℕ) := Finset.univ ×ˢ Finset.range K
  have htc : ∀ (t : ℂ) (i : Fin N) (j : ℕ),
      (Polynomial.C t * Polynomial.X ^ j : Polynomial ℂ) • b i = t • u (i, j) := by
    intro t i j
    have huj : u (i, j) = (borelLambda Y ℂ) ^ j * b i := by
      show (Polynomial.X ^ j : Polynomial ℂ) • b i = _
      rw [hsmul, hpow j]
    rw [huj, hsmul, map_mul, hpow j, Polynomial.aeval_C]
    have hsm : t • ((borelLambda Y ℂ) ^ j * b i : BorelCohomologyRing Y ℂ)
        = algebraMap ℂ (BorelCohomologyRing Y ℂ) t * ((borelLambda Y ℂ) ^ j * b i) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hsm, mul_assoc]
  -- Step 4: the whole class `DirectSum.of _ d v` as a combination of the `u (i, j)`
  have hsum : DirectSum.of _ d v = ∑ p ∈ T, c p • u p := by
    have h1 : DirectSum.of _ d v = ∑ i : Fin N, s i • b i := (Module.Basis.sum_repr b _).symm
    rw [h1]
    have hsi : ∀ i : Fin N,
        s i = ∑ k ∈ Finset.range K, Polynomial.C (c (i, k)) * Polynomial.X ^ k := by
      intro i
      have hle : (s i).natDegree < K := by
        have h2 : (s i).natDegree ≤ Finset.univ.sup fun i : Fin N => (s i).natDegree :=
          Finset.le_sup (f := fun i : Fin N => (s i).natDegree) (Finset.mem_univ i)
        omega
      exact Polynomial.as_sum_range_C_mul_X_pow' (s i) hle
    calc ∑ i : Fin N, s i • b i
        = ∑ i : Fin N, (∑ k ∈ Finset.range K,
            Polynomial.C (c (i, k)) * Polynomial.X ^ k) • b i :=
          Finset.sum_congr rfl fun i _ => by rw [hsi i]
      _ = ∑ i : Fin N, ∑ k ∈ Finset.range K,
            (Polynomial.C (c (i, k)) * Polynomial.X ^ k) • b i :=
          Finset.sum_congr rfl fun i _ => Finset.sum_smul
      _ = ∑ i : Fin N, ∑ k ∈ Finset.range K, c (i, k) • u (i, k) :=
          Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun k _ => htc _ _ _
      _ = ∑ p ∈ T, c p • u p :=
          (Finset.sum_product' Finset.univ (Finset.range K)
            (fun i k => c (i, k) • u (i, k))).symm
  -- Step 5: any finite family `u p` is `ℂ`-linearly independent
  have hindep : ∀ (S : Finset (Fin N × ℕ)) (t : Fin N × ℕ → ℂ),
      (∑ p ∈ S, t p • u p) = 0 → ∀ p ∈ S, t p = 0 := by
    intro S t hS p hp
    let K' : ℕ := S.sup fun p => p.2 + 1
    set q : Fin N → Polynomial ℂ := fun i =>
      ∑ j ∈ Finset.range K',
        (if (i, j) ∈ S then Polynomial.C (t (i, j)) * Polynomial.X ^ j else 0) with hq
    have hST : S ⊆ Finset.univ ×ˢ Finset.range K' := by
      intro p' hp'
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
      have hle := Finset.le_sup (f := fun p : Fin N × ℕ => p.2 + 1) hp'
      omega
    have hqb : ∑ i, q i • b i = 0 := by
      have step : ∀ i, q i • b i
          = ∑ j ∈ Finset.range K',
              (if (i, j) ∈ S then t (i, j) • u (i, j) else 0) := by
        intro i
        rw [hq, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hmem : (i, j) ∈ S
        · rw [ite_eq_left hmem, ite_eq_left hmem]
          exact htc _ _ _
        · rw [ite_eq_right hmem, ite_eq_right hmem, zero_smul]
      simp_rw [step]
      have hfin : (∑ i : Fin N, ∑ j ∈ Finset.range K',
            (if (i, j) ∈ S then t (i, j) • u (i, j) else 0))
          = ∑ p ∈ S, t p • u p := by
        rw [← Finset.sum_product']
        rw [← Finset.sum_subset hST (fun p' _ hp' => ite_eq_right hp')]
        refine Finset.sum_congr rfl fun p' hp' => (ite_eq_left hp')
      rw [hfin]
      exact hS
    have hq0 : ∀ i, q i = 0 :=
      Fintype.linearIndependent_iff.mp b.linearIndependent q hqb
    have hle : p.2 < K' := by
      have h1 := Finset.le_sup (f := fun p : Fin N × ℕ => p.2 + 1) hp
      omega
    have hqp : (q p.1).coeff p.2 = t p := by
      have hcong : (q p.1).coeff p.2
          = ∑ j ∈ Finset.range K',
              ((if (p.1, j) ∈ S then Polynomial.C (t (p.1, j)) * Polynomial.X ^ j
                else 0) : Polynomial ℂ).coeff p.2 := by
        rw [hq, Polynomial.finsetSum_coeff]
      rw [hcong, Finset.sum_eq_single p.2]
      · by_cases hmem : (p.1, p.2) ∈ S
        · rw [ite_eq_left hmem, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_left rfl, mul_one]
        · exact absurd hp hmem
      · intro j _ hj
        by_cases hmem : (p.1, j) ∈ S
        · rw [ite_eq_left hmem, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right (fun h => hj h.symm), mul_zero]
        · rw [ite_eq_right hmem, Polynomial.coeff_zero]
      · exact fun h => absurd (Finset.mem_range.mpr hle) h
    rw [hq0 p.1, Polynomial.coeff_zero] at hqp
    exact hqp.symm
  -- Step 6: a component in a degree different from `d` vanishes; filter the sum
  by_contra hne
  let D := degree a + 2 * k
  have hD : D ≠ d := hne
  have hDw : DirectSum.component ℂ ℕ (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n)) D
      (DirectSum.of (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n)) d v) = 0 := by
    show (DirectSum.of (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n)) d v) D = 0
    exact DirectSum.of_eq_of_ne _ _ _ hD
  have hexp : DirectSum.component ℂ ℕ (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n)) D
        (DirectSum.of (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n)) d v)
      = ∑ p ∈ T, c p • DirectSum.component ℂ ℕ
          (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n)) D (u p) := by
    rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun p _ => map_smul _ _ _
  have hz : ∀ p ∈ T, degree p.1 + 2 * p.2 ≠ D →
      DirectSum.component ℂ ℕ (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n)) D (u p) = 0 := by
    intro p _ hpad
    show ((Polynomial.X ^ p.2 : Polynomial ℂ) • b p.1) D = 0
    exact hu p.1 p.2 D (Ne.symm hpad)
  set S : Finset (Fin N × ℕ) := T.filter (fun p => degree p.1 + 2 * p.2 = D) with hSdef
  have hrel : ∑ p ∈ S, c p • DirectSum.component ℂ ℕ
        (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n)) D (u p) = 0 := by
    have hsumT : ∑ p ∈ T, c p • DirectSum.component ℂ ℕ
          (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n)) D (u p) = 0 := by
      rw [← hexp, hDw]
    have hdecomp : ∑ p ∈ T, c p • DirectSum.component ℂ ℕ
          (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n)) D (u p)
        = ∑ p ∈ S, c p • DirectSum.component ℂ ℕ
            (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n)) D (u p)
          + ∑ p ∈ T.filter (fun p => ¬ degree p.1 + 2 * p.2 = D),
              c p • DirectSum.component ℂ ℕ
                (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n)) D (u p) := by
      rw [hSdef]
      exact (Finset.sum_filter_add_sum_filter_not T
        (fun p => degree p.1 + 2 * p.2 = D)
        (fun p => c p • DirectSum.component ℂ ℕ
          (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n)) D (u p))).symm
    have hkill : ∑ p ∈ T.filter (fun p => ¬ degree p.1 + 2 * p.2 = D),
        c p • DirectSum.component ℂ ℕ
          (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n)) D (u p) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' := Finset.mem_filter.mp hp
      rw [hz p hp'.1 hp'.2, smul_zero]
    rw [hkill, add_zero] at hdecomp
    rw [← hdecomp, hsumT]
  -- the filtered combination vanishes in every component of the Borel ring
  set u' := ∑ p ∈ S, c p • u p with hu'
  have huc : ∀ D' : ℕ,
      DirectSum.component ℂ ℕ (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n)) D' u' = 0 := by
    intro D'
    by_cases hDD : D' = D
    · subst hDD
      rw [hu', map_sum]
      simp_rw [map_smul]
      exact hrel
    · rw [hu', map_sum]
      simp_rw [map_smul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpS := Finset.mem_filter.mp hp
      have hpad : degree p.1 + 2 * p.2 = D := hpS.2
      have hu0 : ((Polynomial.X ^ p.2 : Polynomial ℂ) • b p.1) D' = 0 := by
        apply hu
        omega
      rw [show DirectSum.component ℂ ℕ
          (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n)) D' (u p) = (u p) D' from rfl]
      show c p • ((u p) D') = 0
      show c p • (((Polynomial.X ^ p.2 : Polynomial ℂ) • b p.1) D') = 0
      rw [hu0, smul_zero]
  have hu'0 : u' = 0 := by
    apply DirectSum.ext_component (R := ℂ)
    intro D'
    rw [huc D', map_zero]
  have hfin : ∀ p ∈ S, c p = 0 := hindep S c hu'0
  have hk_mem : (a, k) ∈ S := by
    have h2 : (s a).natDegree < K := by
      have h3 : (s a).natDegree ≤ Finset.univ.sup fun i : Fin N => (s i).natDegree :=
        Finset.le_sup (f := fun i : Fin N => (s i).natDegree) (Finset.mem_univ a)
      omega
    have hlt : k < K := lt_of_le_of_lt (Polynomial.le_natDegree_of_ne_zero hk) h2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_range.mpr hlt⟩, rfl⟩
  exact hk (hfin (a, k) hk_mem)
end HodgeAtoms
