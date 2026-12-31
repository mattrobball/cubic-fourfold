module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.class_zero_solution
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_symmetric_coefficients
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.«def».iritani.graded_basis_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.exceptional_ray.linear_value
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.zero_exponent_exp_count
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.zero_exponent_exp_sum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.zero_exponent_exp_sym
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_sum
import TauCeti.RingTheory.LaurentSeries.Multiplication
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Data.Finsupp.Multiset
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.Tactic.Ring

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical DirectSum

namespace HodgeAtoms

/-- At the trivial bulk monomial, the loop expansion of the ordinary Fourier solution value is
multiplication of its input series by the truncated exponential of the center shift series. -/
theorem ordinaryFourierSolutionValue_zero_exponent_exp_coeff
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ) (C : AddSubmonoid L)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y = 0 → x = 0 ∧ y = 0)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L × ℤ)
    (hexp : ∀ d, (exponent d).1 ∈ C) (h0 : exponent 0 = 0)
    (hexp0 : ∀ d, (exponent d).1 = 0 → d = 0)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ) (hc : character 0 = 1)
    (τ : L × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ : ∀ l m, l.1 ∉ C → τ l m = 0) (hτ0 : ∀ k : ℤ, k ≤ 0 → τ (0, k) 0 = 0)
    (v : L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv : ∀ l m, l.1 ∉ C → v l m = 0)
    (out : L × ℤ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (hτe : ∀ k : ℤ, ∃ q : ℕ, Even q ∧
      ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q),
        τ (0, k) 0 = DirectSum.of
          (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) q x)
    (K₀ : ℤ) (hvK : ∀ k : ℤ, k < K₀ → v (0, k) 0 = 0)
    (V : LaurentSeries (LaurentPolynomial
      (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)))
    (hV : ∀ K : ℤ, V.coeff K = Polynomial.toLaurent (v (0, K) 0)) :
    let T : PowerSeries (LaurentPolynomial
        (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) :=
      PowerSeries.mk fun k : ℕ =>
        LaurentPolynomial.C (τ (0, (k : ℤ)) 0) * LaurentPolynomial.T (-1)
    ∀ K z : ℤ, out (0, K) 0 z = ((HahnSeries.ofPowerSeries ℤ (LaurentPolynomial
        (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (PowerSeries.mk fun k : ℕ => ∑ a ∈ Finset.range (k + 1),
        (a.factorial : ℂ)⁻¹ • PowerSeries.coeff k (T ^ a)) * V).coeff K).coeff z := by
  classical
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  obtain ⟨N, b, deg, u, hb, hu, hdu⟩ := exists_homogeneous_basis_with_unit Y
  have hb_zero : ∀ (i : Fin N) (q : ℕ), q ≠ deg i → (b i) q = 0 := by
    intro i q hq
    obtain ⟨c, hc⟩ := hb i
    rw [hc]
    exact DirectSum.of_eq_of_ne
      (β := fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
      (deg i) q c hq
  have hcoord_even : ∀ (k : ℤ) (i : Fin N),
      b.repr (τ (0, k) 0) i ≠ 0 → Even (deg i) := by
    intro k i hne
    obtain ⟨q, hqeven, c, hτc⟩ := hτe k
    have hcomp := directSum_component_ne_zero_of_repr_ne_zero b deg hb_zero
      (τ (0, k) 0) i hne
    have hdeg : deg i = q := by
      by_contra hneq
      rw [hτc] at hcomp
      exact hcomp (DirectSum.of_eq_of_ne
        (β := fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
        q (deg i) c hneq)
    rw [hdeg]
    exact hqeven
  let x : Fin N → PowerSeries ℂ := fun i =>
    PowerSeries.mk fun k : ℕ => b.repr (τ (0, (k : ℤ)) 0) i
  let z : Fin N → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ := fun i =>
    if Even (deg i) then b i else 0
  have hz : ∀ i j : Fin N, Commute (z i) (z j) := by
    intro i j
    by_cases hi : Even (deg i)
    · by_cases hj : Even (deg j)
      · rw [show z i = b i by simp [z, hi], show z j = b j by simp [z, hj]]
        obtain ⟨c, hc⟩ := hb i
        have hcomm := ordinaryCohomologyRing_commute_of_even (ComplexPoint Y.over) hi c (b j)
        rw [← hc] at hcomm
        exact hcomm.symm
      · simp [z, hi, hj]
    · simp [z, hi]
  have hx0 : ∀ i : Fin N, PowerSeries.coeff 0 (x i) = 0 := by
    intro i
    dsimp only [x]
    rw [PowerSeries.coeff_mk]
    simp [hτ0 0 le_rfl]
  have hcoord_odd_zero : ∀ (k : ℕ) (i : Fin N), ¬ Even (deg i) →
      b.repr (τ (0, (k : ℤ)) 0) i = 0 := by
    intro k i hodd
    by_contra hne
    exact hodd (hcoord_even (k : ℤ) i hne)
  have hτ_coord_sum : ∀ k : ℕ,
      τ (0, (k : ℤ)) 0 = ∑ i : Fin N, (PowerSeries.coeff k (x i)) • z i := by
    intro k
    calc
      τ (0, (k : ℤ)) 0 = ∑ i : Fin N, b.repr (τ (0, (k : ℤ)) 0) i • b i :=
        (b.sum_repr (τ (0, (k : ℤ)) 0)).symm
      _ = ∑ i : Fin N, (PowerSeries.coeff k (x i)) • z i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        dsimp only [x]
        rw [PowerSeries.coeff_mk]
        by_cases he : Even (deg i)
        · rw [show z i = b i by simp [z, he]]
        · rw [show z i = 0 by simp [z, he], smul_zero, hcoord_odd_zero k i he, zero_smul]
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let φ : ℂ →+* LaurentPolynomial H :=
    (LaurentPolynomial.C).comp (algebraMap ℂ H)
  let r : Fin N → PowerSeries (LaurentPolynomial H) := fun i =>
    PowerSeries.C (LaurentPolynomial.C (z i) * LaurentPolynomial.T (-1)) *
      PowerSeries.map φ (x i)
  let T : PowerSeries (LaurentPolynomial H) := PowerSeries.mk fun k : ℕ =>
    LaurentPolynomial.C (τ (0, (k : ℤ)) 0) * LaurentPolynomial.T (-1)
  let E : PowerSeries (LaurentPolynomial H) := PowerSeries.mk fun k : ℕ =>
    ∑ a ∈ Finset.range (k + 1),
      (a.factorial : ℂ)⁻¹ • PowerSeries.coeff k (T ^ a)
  have hCscalar_commute : ∀ c : ℂ, ∀ y : LaurentPolynomial H,
      Commute y (LaurentPolynomial.C (algebraMap ℂ H c)) := by
    intro c y
    have hφ : LaurentPolynomial.C (algebraMap ℂ H c) =
        algebraMap ℂ (LaurentPolynomial H) c := by
      rw [LaurentPolynomial.algebraMap_apply]
    rw [hφ]
    exact (Algebra.commutes c y).symm
  have hcoeff_r : ∀ (i : Fin N) (k : ℕ),
      PowerSeries.coeff k (r i) =
        (LaurentPolynomial.C (z i) * LaurentPolynomial.T (-1)) *
          LaurentPolynomial.C (algebraMap ℂ H (PowerSeries.coeff k (x i))) := by
    intro i k
    simp only [r, φ, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, RingHom.comp_apply]
  have hTsum : T = ∑ i : Fin N, r i := by
    refine PowerSeries.ext fun k => ?_
    rw [map_sum]
    calc
      PowerSeries.coeff k T =
          LaurentPolynomial.C (τ (0, (k : ℤ)) 0) * LaurentPolynomial.T (-1) := by
            dsimp only [T]
            rw [PowerSeries.coeff_mk]
      _ = LaurentPolynomial.C (∑ i : Fin N, (PowerSeries.coeff k (x i)) • z i) *
            LaurentPolynomial.T (-1) := by
            rw [hτ_coord_sum k]
      _ = (∑ i : Fin N, LaurentPolynomial.C ((PowerSeries.coeff k (x i)) • z i)) *
            LaurentPolynomial.T (-1) := by
            rw [map_sum]
      _ = ∑ i : Fin N, LaurentPolynomial.C ((PowerSeries.coeff k (x i)) • z i) *
            LaurentPolynomial.T (-1) := by
            rw [Finset.sum_mul]
      _ = ∑ i : Fin N, (LaurentPolynomial.C (z i) * LaurentPolynomial.T (-1)) *
            LaurentPolynomial.C (algebraMap ℂ H (PowerSeries.coeff k (x i))) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Algebra.smul_def, map_mul]
            have hcommC : Commute (LaurentPolynomial.C (z i))
                (LaurentPolynomial.C (algebraMap ℂ H (PowerSeries.coeff k (x i)))) :=
              hCscalar_commute _ _
            have hcommT : Commute (LaurentPolynomial.C
                (algebraMap ℂ H (PowerSeries.coeff k (x i))))
                (LaurentPolynomial.T (-1)) :=
              (LaurentPolynomial.commute_T (-1) _).symm
            calc
              LaurentPolynomial.C (algebraMap ℂ H (PowerSeries.coeff k (x i))) *
                  LaurentPolynomial.C (z i) * LaurentPolynomial.T (-1)
                = LaurentPolynomial.C (z i) *
                    LaurentPolynomial.C (algebraMap ℂ H (PowerSeries.coeff k (x i))) *
                    LaurentPolynomial.T (-1) := by
                    rw [hcommC.symm.eq]
              _ = LaurentPolynomial.C (z i) *
                    (LaurentPolynomial.T (-1) *
                      LaurentPolynomial.C (algebraMap ℂ H (PowerSeries.coeff k (x i)))) := by
                    rw [mul_assoc, hcommT.eq]
              _ = LaurentPolynomial.C (z i) * LaurentPolynomial.T (-1) *
                    LaurentPolynomial.C (algebraMap ℂ H (PowerSeries.coeff k (x i))) := by
                    rw [mul_assoc]
      _ = ∑ i : Fin N, PowerSeries.coeff k (r i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            exact (hcoeff_r i k).symm
  let R : Type := LaurentPolynomial H
  obtain ⟨B, cor, hIn, hall⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ v out).mp h
  let RawT : Type _ := effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N ×
    ((L × ℤ) × (J →₀ ℕ)) × List (Fin N × ((L × ℤ) × (J →₀ ℕ)))
  let RT : ℤ → ℤ → RawT → H := fun K ζ t =>
    ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v (0, K) 0 ζ t
  have hcoeff_toLaurent : ∀ (P : Polynomial H) (k : ℤ),
      (Polynomial.toLaurent P).coeff k =
        if 0 ≤ k then P.coeff k.toNat else 0 := by
    intro P k
    by_cases hk : 0 ≤ k
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [ite_eq_left (by exact_mod_cast Nat.zero_le n), Int.toNat_natCast,
        LaurentPolynomial.coeff_toLaurent_natCast]
    · rw [ite_eq_right hk, LaurentPolynomial.coeff_toLaurent]
      refine Finsupp.mapDomain_of_notMem_range (AddMonoidAlgebra.coeff P) k ?_
      rintro ⟨n, hn⟩
      have hnn : (n : ℤ) = k := by simpa using hn
      omega
  have hcoeff_ofPS : ∀ (u : PowerSeries R) (K : ℤ),
      (HahnSeries.ofPowerSeries ℤ R u).coeff K =
        if 0 ≤ K then u.coeff K.toNat else 0 := by
    intro u K
    split_ifs with hk
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [Int.toNat_natCast, HahnSeries.ofPowerSeries_apply_coeff]
    · rw [HahnSeries.ofPowerSeries_apply]
      refine HahnSeries.embDomain_notin_image_support ?_
      rintro ⟨r, -, hrm⟩
      have h0 : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast Nat.zero_le r
      have hrm' : (r : ℤ) = K := hrm
      omega
  have hcoeff_shift : ∀ (h : H) (a : ℕ) (P : Polynomial H) (ζ : ℤ),
      ((LaurentPolynomial.C h * LaurentPolynomial.T (-(a : ℤ))) *
          Polynomial.toLaurent P).coeff ζ
        = h * (Polynomial.toLaurent P).coeff (ζ + (a : ℤ)) := by
    intro h a P ζ
    have hcomm : Commute (LaurentPolynomial.T (-(a : ℤ))) (Polynomial.toLaurent P) :=
      LaurentPolynomial.commute_T _ _
    rw [mul_assoc, hcomm.eq, LaurentPolynomial.coeff_C_mul,
      LaurentPolynomial.coeff_mul_T]
    congr 2
    ring
  have hCT_C : ∀ (h s : H) (a : ℕ),
      (LaurentPolynomial.C h * LaurentPolynomial.T (-(a : ℤ))) * LaurentPolynomial.C s
        = LaurentPolynomial.C (h * s) * LaurentPolynomial.T (-(a : ℤ)) := by
    intro h s a
    have hcomm : Commute (LaurentPolynomial.T (-(a : ℤ))) (LaurentPolynomial.C s) :=
      LaurentPolynomial.commute_T _ _
    rw [mul_assoc, hcomm.eq, ← mul_assoc, ← map_mul]
  have hofFn_get_cast : ∀ {α : Type} (l : List α) (a : ℕ) (hlen : l.length = a),
      List.ofFn (fun r : Fin a => l.get (Fin.cast hlen.symm r)) = l := by
    intro α l a hlen
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp [List.getElem_ofFn, List.get_eq_getElem]
  have hsmul_mul_alg : ∀ (c : ℂ) (u w : H),
      (u * algebraMap ℂ H c) * w = c • (u * w) := by
    intro c u w
    rw [mul_assoc, ← Algebra.smul_def, mul_smul_comm]
  have hsum_repr : ∀ (A P : H) (c : ℂ),
      (∑ idx : Fin N, (b.repr P idx * c) • (A * b idx)) = c • (A * P) := by
    intro A P c
    calc
      (∑ idx : Fin N, (b.repr P idx * c) • (A * b idx))
          = ∑ idx : Fin N, c • (A * (b.repr P idx • b idx)) := by
              refine Finset.sum_congr rfl fun idx _ => ?_
              rw [mul_smul_comm (b.repr P idx) A (b idx), smul_smul,
                mul_comm c (b.repr P idx)]
      _ = c • ∑ idx : Fin N, (A * (b.repr P idx • b idx)) := by
              rw [Finset.smul_sum]
      _ = c • (A * ∑ idx : Fin N, b.repr P idx • b idx) := by
              rw [Finset.mul_sum]
      _ = c • (A * P) := by rw [b.sum_repr P]
  have hcountPerms_nat : ∀ m : Multiset (Fin N),
      (m.toFinsupp.prod fun _ n => n.factorial) * m.countPerms = m.card.factorial := by
    intro m
    have hspec := Nat.multinomial_spec (s := m.toFinsupp.support) (f := m.toFinsupp)
    have hsum : (∑ i ∈ m.toFinsupp.support, m.toFinsupp i) = m.card := by
      simp
    rw [Multiset.countPerms, Finsupp.multinomial_eq]
    simpa [Finsupp.prod, hsum] using hspec
  have hcountPerms_complex : ∀ m : Multiset (Fin N),
      (((m.toFinsupp.prod fun _ n => n.factorial : ℕ) : ℂ)⁻¹) =
        (m.card.factorial : ℂ)⁻¹ * (m.countPerms : ℂ) := by
    intro m
    have hnat := hcountPerms_nat m
    have hC : (((m.toFinsupp.prod fun _ n => n.factorial : ℕ) : ℂ)) * (m.countPerms : ℂ) =
        (m.card.factorial : ℂ) := by exact_mod_cast hnat
    have hcard_ne : (m.card.factorial : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero m.card
    have hprod_ne : (((m.toFinsupp.prod fun _ n => n.factorial : ℕ) : ℂ)) ≠ 0 := by
      intro h0
      apply hcard_ne
      rw [← hC, h0, zero_mul]
    have hc_eq : (m.countPerms : ℂ) =
        (((m.toFinsupp.prod fun _ n => n.factorial : ℕ) : ℂ))⁻¹ *
          (m.card.factorial : ℂ) := by
      rw [← hC, ← mul_assoc, inv_mul_cancel₀ hprod_ne, one_mul]
    symm
    rw [hc_eq, mul_left_comm, inv_mul_cancel₀ hcard_ne, mul_one]
  have hlist_zero : ∀ {I M : Type} [AddCommMonoid M] (C' : AddSubmonoid M)
      (hC' : ∀ x ∈ C', ∀ y ∈ C', x + y = 0 → x = 0 ∧ y = 0)
      (f : I → M) (l : List I),
      (∀ x ∈ l, f x ∈ C') → (l.map f).sum = 0 → ∀ x ∈ l, f x = 0 := by
    intro I M inst C' hC' f l
    induction l with
    | nil => intro _ _ x hx; exact absurd hx List.not_mem_nil
    | cons y l ih =>
      intro hl hs x hx
      rw [List.map_cons, List.sum_cons] at hs
      have hlC : (l.map f).sum ∈ C' := C'.list_sum_mem fun z hz => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
        exact hl w (List.mem_cons_of_mem _ hw)
      obtain ⟨h1, h2⟩ := hC' _ (hl y List.mem_cons_self) _ hlC hs
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · exact ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) h2 x hx
  have hCJ : ∀ x ∈ (⊤ : AddSubmonoid (J →₀ ℕ)), ∀ y ∈ (⊤ : AddSubmonoid (J →₀ ℕ)),
      x + y = 0 → x = 0 ∧ y = 0 := by
    intro x _ y _ hxy
    refine ⟨Finsupp.ext fun j => ?_, Finsupp.ext fun j => ?_⟩ <;>
    · have hj := DFunLike.congr_fun hxy j
      simp only [Finsupp.add_apply, Finsupp.zero_apply] at hj ⊢
      omega
  have hbasic : ∀ (K ζ : ℤ) (t : RawT), RT K ζ t ≠ 0 →
      let d := t.1
      let k := t.2.1
      let idx := t.2.2.1
      let w := t.2.2.2.1
      let factors := t.2.2.2.2
      d = 0 ∧ w.1.1 = 0 ∧ w.2 = 0 ∧ K₀ ≤ w.1.2 ∧
      K = w.1.2 + (factors.map fun y => y.2.1.2).sum ∧
      (∀ y ∈ factors, y.2.1.1 = 0 ∧ y.2.2 = 0 ∧ 0 < y.2.1.2 ∧
          b.repr (τ (0, y.2.1.2) 0) y.1 ≠ 0) ∧
      (factors.map Prod.fst).Pairwise (· ≤ ·) ∧
      ζ ≤ (k : ℤ) ∧
      b.repr ((v w.1 w.2).coeff k) idx ≠ 0 := by
    intro K ζ t ht
    obtain ⟨d, k, idx, w, factors⟩ := t
    dsimp only [RT] at ht
    have hguard : ¬ (exponent d + ((w :: factors.map Prod.snd).map Prod.fst).sum ≠ (0, K) ∨
        ((w :: factors.map Prod.snd).map Prod.snd).sum ≠ 0 ∨
        (k : ℤ) < ζ ∨ ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
        (∃ j, Odd (bulkDegree j) ∧ 1 < (0 : J →₀ ℕ) j)) := by
      intro hg
      apply ht
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      exact ite_eq_left hg
    have hcon := hguard
    push Not at hcon
    obtain ⟨hl, hm, hkz, hpair, -⟩ := hcon
    have hl' : exponent d + w.1 + (factors.map fun x => x.2.1).sum = (0, K) := by
      simpa only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, add_assoc]
        using hl
    have hl1 : (exponent d).1 + w.1.1 + (factors.map fun x => x.2.1.1).sum = 0 := by
      have h1 := congrArg (AddMonoidHom.fst L ℤ) hl'
      rw [map_add, map_add, map_list_sum, List.map_map] at h1
      exact h1
    have hl2 : (exponent d).2 + w.1.2 + (factors.map fun x => x.2.1.2).sum = K := by
      have h1 := congrArg (AddMonoidHom.snd L ℤ) hl'
      rw [map_add, map_add, map_list_sum, List.map_map] at h1
      exact h1
    have hm' : w.2 + (factors.map fun x => x.2.2).sum = 0 := by
      simpa only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] using hm
    have hvw : v w.1 w.2 ≠ 0 := by
      intro hw
      apply ht
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      split_ifs
      · rfl
      · simp [hw]
    have hwC : w.1.1 ∈ C := by
      by_contra hw
      exact hvw (hv w.1 w.2 hw)
    have hfac : ∀ x ∈ factors, τ x.2.1 x.2.2 ≠ 0 := by
      intro x hx htx
      apply ht
      have hprod0 : (factors.map fun y => b.repr (τ y.2.1 y.2.2) y.1).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, by simp [htx]⟩)
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      split_ifs
      · rfl
      · simp [hprod0]
    have hfacC : ∀ x ∈ factors, x.2.1.1 ∈ C := fun x hx => by
      by_contra hxC
      exact hfac x hx (hτ _ _ hxC)
    have hsumC : (factors.map fun x => x.2.1.1).sum ∈ C := C.list_sum_mem fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hfacC x hx
    obtain ⟨h12, h3⟩ := hC _ (C.add_mem (hexp d) hwC) _ hsumC hl1
    obtain ⟨hd, hw0⟩ := hC _ (hexp d) _ hwC h12
    have hd0 : d = 0 := hexp0 d hd
    have hcoeff_ne : ((b.repr ((v w.1 w.2).coeff k)) idx) *
        (factors.map fun y => b.repr (τ y.2.1 y.2.2) y.1).prod ≠ 0 := by
      intro h0
      apply ht
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      split_ifs with hg
      · rfl
      · simp [h0]
    have hprod_ne : (factors.map fun y => b.repr (τ y.2.1 y.2.2) y.1).prod ≠ 0 :=
      (mul_ne_zero_iff.mp hcoeff_ne).2
    have hvrepr_ne : b.repr ((v w.1 w.2).coeff k) idx ≠ 0 :=
      (mul_ne_zero_iff.mp hcoeff_ne).1
    obtain ⟨hwB, hm3⟩ : w.2 = 0 ∧ (factors.map fun x => x.2.2).sum = 0 := by
      refine ⟨Finsupp.ext fun j => ?_, Finsupp.ext fun j => ?_⟩ <;>
      · have hj := DFunLike.congr_fun hm' j
        simp only [Finsupp.add_apply, Finsupp.zero_apply] at hj ⊢
        omega
    have hx1 := hlist_zero C hC (fun x : Fin N × ((L × ℤ) × (J →₀ ℕ)) => x.2.1.1)
      factors hfacC h3
    have hx2 := hlist_zero (⊤ : AddSubmonoid (J →₀ ℕ)) hCJ
      (fun x : Fin N × ((L × ℤ) × (J →₀ ℕ)) => x.2.2) factors
      (fun _ _ => trivial) hm3
    have hpos : ∀ x ∈ factors, 0 < x.2.1.2 := by
      intro x hx
      by_contra hneg
      apply hfac x hx
      rw [hx2 x hx, show x.2.1 = (0, x.2.1.2) from Prod.ext (hx1 x hx) rfl]
      exact hτ0 _ (not_lt.mp hneg)
    have hfacrepr : ∀ y ∈ factors, b.repr (τ (0, y.2.1.2) 0) y.1 ≠ 0 := by
      intro y hy hzero
      apply hprod_ne
      exact List.prod_eq_zero (List.mem_map.mpr ⟨y, hy, by
        rw [hx2 y hy, show y.2.1 = (0, y.2.1.2) from Prod.ext (hx1 y hy) rfl]
        exact hzero⟩)
    have hv_ne : v (0, w.1.2) 0 ≠ 0 := by
      intro hv0
      apply hvrepr_ne
      rw [show w = (((0 : L), w.1.2), (0 : J →₀ ℕ)) from
        Prod.ext (Prod.ext hw0 rfl) hwB, hv0]
      simp
    have hwK : K₀ ≤ w.1.2 := by
      by_contra hlt
      exact hv_ne (hvK w.1.2 (not_le.mp hlt))
    have hex2 : (exponent d).2 = 0 := by rw [hd0, h0]; rfl
    rw [hex2, zero_add] at hl2
    refine ⟨hd0, hw0, hwB, hwK, hl2.symm, ?_, hpair, hkz, hvrepr_ne⟩
    intro y hy
    exact ⟨hx1 y hy, hx2 y hy, hpos y hy, hfacrepr y hy⟩
  have hMulCoeff : ∀ (K ζ : ℤ),
      ((HahnSeries.ofPowerSeries ℤ R E * V).coeff K).coeff ζ =
        ∑ ij ∈ Finset.antidiagonal
            (HahnSeries.ofPowerSeries ℤ R E).isPWO_support V.isPWO_support K,
          (((HahnSeries.ofPowerSeries ℤ R E).coeff ij.1) * V.coeff ij.2).coeff ζ := by
    intro K ζ
    rw [HahnSeries.coeff_mul, AddMonoidAlgebra.coeff_sum]
    rw [Finsupp.finsetSum_apply]
  have hRHS_expand : ∀ (K ζ : ℤ), K₀ ≤ K →
      ((HahnSeries.ofPowerSeries ℤ R E * V).coeff K).coeff ζ =
        ∑ S ∈ Finset.range ((K - K₀).toNat + 1),
          ((E.coeff S) * V.coeff (K - (S : ℤ))).coeff ζ := by
    intro K ζ hKge
    let M := (K - K₀).toNat
    have hM : (M : ℤ) = K - K₀ := Int.toNat_of_nonneg (sub_nonneg.mpr hKge)
    let ant := Finset.antidiagonal
      (HahnSeries.ofPowerSeries ℤ R E).isPWO_support V.isPWO_support K
    let img : Finset ℕ := ant.image (fun ij : ℤ × ℤ => ij.1.toNat)
    have h1 : ∑ ij ∈ ant,
        (((HahnSeries.ofPowerSeries ℤ R E).coeff ij.1) * V.coeff ij.2).coeff ζ =
        ∑ S ∈ img, ((E.coeff S) * V.coeff (K - (S : ℤ))).coeff ζ := by
      have hinj : ∀ ij ∈ ant, ∀ ij' ∈ ant,
          (fun ij : ℤ × ℤ => ij.1.toNat) ij = (fun ij : ℤ × ℤ => ij.1.toNat) ij' →
            ij = ij' := by
        intro ij hij ij' hij' heq
        obtain ⟨h1, h2, hsum⟩ := Finset.mem_antidiagonal.mp hij
        obtain ⟨h1', h2', hsum'⟩ := Finset.mem_antidiagonal.mp hij'
        have h1ne : (HahnSeries.ofPowerSeries ℤ R E).coeff ij.1 ≠ 0 :=
          (HahnSeries.mem_support _ _).mp h1
        have h1ne' : (HahnSeries.ofPowerSeries ℤ R E).coeff ij'.1 ≠ 0 :=
          (HahnSeries.mem_support _ _).mp h1'
        have hge : 0 ≤ ij.1 := by
          by_contra hneg
          apply h1ne
          rw [hcoeff_ofPS E ij.1, ite_eq_right hneg]
        have hge' : 0 ≤ ij'.1 := by
          by_contra hneg
          apply h1ne'
          rw [hcoeff_ofPS E ij'.1, ite_eq_right hneg]
        have hfirst : ij.1 = ij'.1 := by
          have hcast : (ij.1.toNat : ℤ) = ij.1 := Int.toNat_of_nonneg hge
          have hcast' : (ij'.1.toNat : ℤ) = ij'.1 := Int.toNat_of_nonneg hge'
          have heq' : ij.1.toNat = ij'.1.toNat := heq
          rw [← hcast, ← hcast', heq']
        apply Prod.ext
        · exact hfirst
        · omega
      dsimp only [img]
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun ij hij => ?_
      obtain ⟨h1, h2, hsum⟩ := Finset.mem_antidiagonal.mp hij
      have h1ne : (HahnSeries.ofPowerSeries ℤ R E).coeff ij.1 ≠ 0 :=
        (HahnSeries.mem_support _ _).mp h1
      have hge : 0 ≤ ij.1 := by
        by_contra hneg
        apply h1ne
        rw [hcoeff_ofPS E ij.1, ite_eq_right hneg]
      have hcast : ij.1 = (ij.1.toNat : ℤ) := (Int.toNat_of_nonneg hge).symm
      have hxcoeff : (HahnSeries.ofPowerSeries ℤ R E).coeff ij.1 =
          E.coeff ij.1.toNat := by
        rw [hcoeff_ofPS E ij.1, ite_eq_left hge]
      have hsecond : ij.2 = K - (ij.1.toNat : ℤ) := by
        omega
      rw [hxcoeff, hsecond]
    have h2 : ∑ S ∈ img, ((E.coeff S) * V.coeff (K - (S : ℤ))).coeff ζ =
        ∑ S ∈ Finset.range (M + 1),
          ((E.coeff S) * V.coeff (K - (S : ℤ))).coeff ζ := by
      refine Finset.sum_subset ?_ ?_
      · intro S hS
        obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨h1, h2, hsum⟩ := Finset.mem_antidiagonal.mp hij
        have h1ne : (HahnSeries.ofPowerSeries ℤ R E).coeff ij.1 ≠ 0 :=
          (HahnSeries.mem_support _ _).mp h1
        have h2ne : V.coeff ij.2 ≠ 0 := (HahnSeries.mem_support _ _).mp h2
        have hge : 0 ≤ ij.1 := by
          by_contra hneg
          apply h1ne
          rw [hcoeff_ofPS E ij.1, ite_eq_right hneg]
        have h2ge : K₀ ≤ ij.2 := by
          by_contra hlt
          apply h2ne
          rw [hV ij.2, hvK ij.2 (not_le.mp hlt)]
          simp
        have hSle : ij.1.toNat ≤ M := by
          have : (ij.1.toNat : ℤ) ≤ (M : ℤ) := by
            rw [Int.toNat_of_nonneg hge, hM]
            omega
          exact_mod_cast this
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hSle)
      · intro S hS hnot
        have hprod : E.coeff S * V.coeff (K - (S : ℤ)) = 0 := by
          by_cases hE : E.coeff S = 0
          · simp [hE]
          · by_cases hVc : V.coeff (K - (S : ℤ)) = 0
            · simp [hVc]
            · exfalso
              apply hnot
              let ij : ℤ × ℤ := ((S : ℤ), K - (S : ℤ))
              have hxcoeff : (HahnSeries.ofPowerSeries ℤ R E).coeff (S : ℤ) ≠ 0 := by
                have hge : 0 ≤ (S : ℤ) := Nat.cast_nonneg S
                rw [hcoeff_ofPS E (S : ℤ), ite_eq_left hge, Int.toNat_natCast]
                exact hE
              have hmem1 : ij.1 ∈ (HahnSeries.ofPowerSeries ℤ R E).support :=
                (HahnSeries.mem_support _ _).mpr hxcoeff
              have hmem2 : ij.2 ∈ V.support := (HahnSeries.mem_support V ij.2).mpr hVc
              have hsumij : ij.1 + ij.2 = K := by dsimp [ij]; ring
              have hij : ij ∈ ant := by
                dsimp only [ant]
                exact Finset.mem_antidiagonal.mpr ⟨hmem1, hmem2, hsumij⟩
              refine Finset.mem_image.mpr ⟨ij, hij, ?_⟩
              dsimp [ij]
        rw [hprod]
        simp
    calc
      ((HahnSeries.ofPowerSeries ℤ R E * V).coeff K).coeff ζ
          = ∑ ij ∈ ant,
              (((HahnSeries.ofPowerSeries ℤ R E).coeff ij.1) * V.coeff ij.2).coeff ζ :=
            hMulCoeff K ζ
      _ = ∑ S ∈ img, ((E.coeff S) * V.coeff (K - (S : ℤ))).coeff ζ := h1
      _ = ∑ S ∈ Finset.range (M + 1),
            ((E.coeff S) * V.coeff (K - (S : ℤ))).coeff ζ := h2
  intro _ K ζ
  by_cases hKlt : K < K₀
  · rw [(hall N b deg hb (0, K) 0 ζ).2]
    have hL : (∑ᶠ t : RawT, RT K ζ t) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
      by_contra ht
      have hb := hbasic K ζ t ht
      obtain ⟨hd0, hw0, hwB, hwK, hKsum, hfac, hpair, hkz, hvrepr⟩ := hb
      have hS_nonneg : 0 ≤ (t.2.2.2.2.map fun y => y.2.1.2).sum := by
        refine List.sum_nonneg fun y hy => ?_
        obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
        obtain ⟨-, -, hpos, -⟩ := hfac y' hy'
        exact le_of_lt hpos
      omega
    have hR : ((HahnSeries.ofPowerSeries ℤ R E * V).coeff K).coeff ζ = 0 := by
      rw [hMulCoeff K ζ]
      refine Finset.sum_eq_zero fun ij hij => ?_
      exfalso
      obtain ⟨h1, h2, hsum⟩ := Finset.mem_antidiagonal.mp hij
      have h1ne : (HahnSeries.ofPowerSeries ℤ R E).coeff ij.1 ≠ 0 :=
        (HahnSeries.mem_support _ _).mp h1
      have h2ne : V.coeff ij.2 ≠ 0 := (HahnSeries.mem_support _ _).mp h2
      have h1nonneg : 0 ≤ ij.1 := by
        by_contra hneg
        apply h1ne
        rw [hcoeff_ofPS E ij.1, ite_eq_right hneg]
      have h2ge : K₀ ≤ ij.2 := by
        by_contra hlt
        apply h2ne
        rw [hV ij.2, hvK ij.2 (not_le.mp hlt)]
        simp
      omega
    rw [hL, hR]
  · have hKge : K₀ ≤ K := le_of_not_gt hKlt
    let M := (K - K₀).toNat
    have hM : (M : ℤ) = K - K₀ := Int.toNat_of_nonneg (sub_nonneg.mpr hKge)
    let Idx0 : Type := Σ (S : Fin (M + 1)) (a : Fin (S.1 + 1))
      (m : (Finset.univ : Finset (Fin N)).sym a.1), (Fin a.1 → Fin (S.1 + 1))
    let Good : Idx0 → Prop := fun p =>
      match p with
      | ⟨S, a, m, k⟩ =>
        (∑ r : Fin a.1, (k r : ℕ)) = S.1 ∧
        (∀ r : Fin a.1, 0 < (k r : ℕ)) ∧
        0 ≤ ζ + (a.1 : ℤ)
    let emb : Idx0 → Fin N → RawT := by
      intro p idx
      obtain ⟨S, a, m, k⟩ := p
      let l : List (Fin N) := m.val.val.sort (· ≤ ·)
      have hlen : l.length = a.1 := by
        dsimp only [l]
        rw [Multiset.length_sort]
        exact m.val.property
      exact (0, (ζ + (a.1 : ℤ)).toNat, idx,
        (((0 : L), K - (S.1 : ℤ)), (0 : J →₀ ℕ)),
        List.ofFn fun r : Fin a.1 =>
          (l.get (Fin.cast hlen.symm r), (((0 : L), ((k r : ℕ) : ℤ)), (0 : J →₀ ℕ))))
    let Lterm : Idx0 → H := by
      intro p
      obtain ⟨S, a, m, k⟩ := p
      let l : List (Fin N) := m.val.val.sort (· ≤ ·)
      have hlen : l.length = a.1 := by
        dsimp only [l]
        rw [Multiset.length_sort]
        exact m.val.property
      let level := (ζ + (a.1 : ℤ)).toNat
      let coeffProd : ℂ := (List.ofFn fun r : Fin a.1 =>
        PowerSeries.coeff (k r : ℕ) (x (l.get (Fin.cast hlen.symm r)))).prod
      let invProdFact : ℂ :=
        (((m.val.val.toFinsupp.prod fun _ n => n.factorial : ℕ) : ℂ))⁻¹
      exact (invProdFact * coeffProd) •
        ((l.map z).prod * (v (0, K - (S.1 : ℤ)) 0).coeff level)
    have hcoeff_m_term : ∀ (S a : ℕ) (m : (Finset.univ : Finset (Fin N)).sym a),
        ((((LaurentPolynomial.C ((m.val.val.sort (· ≤ ·)).map z).prod *
            LaurentPolynomial.T (-(a : ℤ))) *
            LaurentPolynomial.C (algebraMap ℂ H
              (PowerSeries.coeff S ((m.val.val.sort (· ≤ ·)).map x).prod))) *
            Polynomial.toLaurent (v (0, K - (S : ℤ)) 0)).coeff ζ)
          = PowerSeries.coeff S ((m.val.val.sort (· ≤ ·)).map x).prod •
            (((m.val.val.sort (· ≤ ·)).map z).prod *
              (Polynomial.toLaurent (v (0, K - (S : ℤ)) 0)).coeff (ζ + (a : ℤ))) := by
      intro S a m
      rw [hCT_C, hcoeff_shift]
      exact hsmul_mul_alg _ _ _
    have hpowcoeff : ∀ (S a : ℕ),
        PowerSeries.coeff S (T ^ a) =
          ∑ m : (Finset.univ : Finset (Fin N)).sym a,
            (Multiset.countPerms m.val.val : ℕ) •
              ((LaurentPolynomial.C ((m.val.val.sort (· ≤ ·)).map z).prod *
                LaurentPolynomial.T (-(a : ℤ))) *
                LaurentPolynomial.C (algebraMap ℂ H
                  (PowerSeries.coeff S ((m.val.val.sort (· ≤ ·)).map x).prod))) := by
      intro S a
      rw [hTsum]
      have hp := powerSeries_coeff_pow_sum_r z hz x a S
      simpa only [r, φ] using hp
    have hcoeff_list_general : ∀ (l : List (Fin N)) (a S : ℕ) (hlen : l.length = a),
        PowerSeries.coeff S (l.map x).prod =
          ∑ k : Fin a → Fin (S + 1),
            if (∑ r : Fin a, (k r : ℕ)) = S then
              (List.ofFn fun r : Fin a => PowerSeries.coeff (k r : ℕ)
                (x (l.get (Fin.cast hlen.symm r)))).prod
            else 0 := by
      intro l a S hlen
      let lab : Fin a → Fin N := fun r => l.get (Fin.cast hlen.symm r)
      have hlist : List.ofFn (fun r : Fin a => x (lab r)) = l.map x := by
        change List.ofFn (fun r : Fin a => x (l.get (Fin.cast hlen.symm r))) = l.map x
        rw [show (fun r : Fin a => x (l.get (Fin.cast hlen.symm r))) =
            x ∘ (fun r : Fin a => l.get (Fin.cast hlen.symm r)) from rfl]
        rw [← List.map_ofFn, hofFn_get_cast l a hlen]
      have hp := powerSeries_coeff_list_prod_eq_sum_fin x S S a le_rfl lab
      rw [← hlist]
      simpa only [lab] using hp
    have hRHS_L : ((HahnSeries.ofPowerSeries ℤ R E * V).coeff K).coeff ζ =
        ∑ p : {p : Idx0 // Good p}, Lterm p := by
      have hStepA : ∑ S ∈ Finset.range (M + 1),
            ((E.coeff S) * V.coeff (K - (S : ℤ))).coeff ζ
          = ∑ S : Fin (M + 1), ∑ a : Fin (S.1 + 1),
              (a.1.factorial : ℂ)⁻¹ •
                ((PowerSeries.coeff S.1 (T ^ a.1) * V.coeff (K - (S.1 : ℤ))).coeff ζ) := by
        rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hEcoeff : E.coeff S.1 = ∑ a' ∈ Finset.range (S.1 + 1),
            (a'.factorial : ℂ)⁻¹ • PowerSeries.coeff S.1 (T ^ a') := by
          dsimp only [E]
          rw [PowerSeries.coeff_mk]
        have hexpand : ((E.coeff S.1) * V.coeff (K - (S.1 : ℤ))).coeff ζ =
            ∑ a' ∈ Finset.range (S.1 + 1),
              (a'.factorial : ℂ)⁻¹ •
                ((PowerSeries.coeff S.1 (T ^ a') * V.coeff (K - (S.1 : ℤ))).coeff ζ) := by
          rw [hEcoeff, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [smul_mul_assoc]
          simp
        rw [hexpand, Finset.sum_range]
      have hStepB : ∑ S : Fin (M + 1), ∑ a : Fin (S.1 + 1),
              (a.1.factorial : ℂ)⁻¹ •
                ((PowerSeries.coeff S.1 (T ^ a.1) * V.coeff (K - (S.1 : ℤ))).coeff ζ)
          = ∑ p : Idx0, if Good p then Lterm p else 0 := by
        rw [show (∑ p : Idx0, if Good p then Lterm p else 0) =
            ∑ S : Fin (M + 1), ∑ a : Fin (S.1 + 1),
              ∑ m : (Finset.univ : Finset (Fin N)).sym a.1,
                ∑ k : Fin a.1 → Fin (S.1 + 1),
                  if Good ⟨S, a, m, k⟩ then Lterm ⟨S, a, m, k⟩ else 0 from by
          simp only [Idx0, Fintype.sum_sigma]]
        refine Finset.sum_congr rfl fun S _ => ?_
        refine Finset.sum_congr rfl fun a _ => ?_
        let Pv : Polynomial H := v (0, K - (S.1 : ℤ)) 0
        let invFact : ℂ := (a.1.factorial : ℂ)⁻¹
        let Bv : H := (Polynomial.toLaurent Pv).coeff (ζ + (a.1 : ℤ))
        let term : (Finset.univ : Finset (Fin N)).sym a.1 → LaurentPolynomial H :=
          fun m =>
            ((LaurentPolynomial.C ((m.val.val.sort (· ≤ ·)).map z).prod *
              LaurentPolynomial.T (-(a.1 : ℤ))) *
              LaurentPolynomial.C (algebraMap ℂ H
                (PowerSeries.coeff S.1 ((m.val.val.sort (· ≤ ·)).map x).prod)))
        have hpowS : PowerSeries.coeff S.1 (T ^ a.1) =
            ∑ m : (Finset.univ : Finset (Fin N)).sym a.1,
              (Multiset.countPerms m.val.val : ℕ) • term m := by
          simpa only [term] using hpowcoeff S.1 a.1
        calc
          (a.1.factorial : ℂ)⁻¹ •
              ((PowerSeries.coeff S.1 (T ^ a.1) * V.coeff (K - (S.1 : ℤ))).coeff ζ)
            = ∑ m : (Finset.univ : Finset (Fin N)).sym a.1,
                (invFact * (Multiset.countPerms m.val.val : ℂ)) •
                  ((term m * Polynomial.toLaurent Pv).coeff ζ) := by
                rw [hV (K - (S.1 : ℤ)), hpowS, Finset.sum_mul,
                  AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.smul_sum]
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [← Nat.cast_smul_eq_nsmul (R := ℂ)
                  (M := LaurentPolynomial H) (n := Multiset.countPerms m.val.val)
                  (b := term m)]
                rw [smul_mul_assoc,
                  show (((Multiset.countPerms m.val.val : ℂ) •
                      (term m * Polynomial.toLaurent Pv)).coeff ζ)
                      = (Multiset.countPerms m.val.val : ℂ) •
                        ((term m * Polynomial.toLaurent Pv).coeff ζ) from by simp,
                  smul_smul]
            _ = ∑ m : (Finset.univ : Finset (Fin N)).sym a.1,
                  ∑ k : Fin a.1 → Fin (S.1 + 1),
                    if Good ⟨S, a, m, k⟩ then Lterm ⟨S, a, m, k⟩ else 0 := by
                refine Finset.sum_congr rfl fun m _ => ?_
                let l : List (Fin N) := m.val.val.sort (· ≤ ·)
                have hlen : l.length = a.1 := by
                  dsimp only [l]
                  rw [Multiset.length_sort]
                  exact m.val.property
                let hval : H := (l.map z).prod
                let cval : ℂ := PowerSeries.coeff S.1 (l.map x).prod
                have hcoeff_apply : ((term m * Polynomial.toLaurent Pv).coeff ζ)
                    = cval • (hval * Bv) := by
                  dsimp only [term, Pv, Bv, cval, hval, l]
                  exact hcoeff_m_term S.1 a.1 m
                rw [hcoeff_apply, smul_smul]
                let invProdFact : ℂ :=
                  (((m.val.val.toFinsupp.prod fun _ n => n.factorial : ℕ) : ℂ))⁻¹
                have hscalar_eq : invFact * (Multiset.countPerms m.val.val : ℂ) =
                    invProdFact := by
                  have hc := hcountPerms_complex m.val.val
                  rw [m.val.property] at hc
                  dsimp only [invProdFact, invFact]
                  exact hc.symm
                rw [hscalar_eq]
                have hBv_eq : Bv =
                    if 0 ≤ ζ + (a.1 : ℤ) then Pv.coeff (ζ + (a.1 : ℤ)).toNat else 0 := by
                  dsimp only [Bv, Pv]
                  rw [hcoeff_toLaurent]
                have hcval_eq : cval =
                    ∑ k : Fin a.1 → Fin (S.1 + 1),
                      if (∑ r : Fin a.1, (k r : ℕ)) = S.1 then
                        (List.ofFn fun r : Fin a.1 => PowerSeries.coeff (k r : ℕ)
                          (x (l.get (Fin.cast hlen.symm r)))).prod
                      else 0 := by
                  dsimp only [cval]
                  exact hcoeff_list_general l a.1 S.1 hlen
                rw [hBv_eq, hcval_eq]
                by_cases hzeta : 0 ≤ ζ + (a.1 : ℤ)
                · rw [ite_eq_left hzeta]
                  rw [Finset.mul_sum, Finset.sum_smul]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  by_cases hsumk : (∑ r : Fin a.1, (k r : ℕ)) = S.1
                  · rw [ite_eq_left hsumk]
                    by_cases hposk : ∀ r : Fin a.1, 0 < (k r : ℕ)
                    · have hgood : Good ⟨S, a, m, k⟩ := by
                        dsimp only [Good]
                        exact ⟨hsumk, hposk, hzeta⟩
                      rw [ite_eq_left hgood]
                    · have hbad : ¬ Good ⟨S, a, m, k⟩ := by
                        intro hg
                        exact hposk hg.2.1
                      rw [ite_eq_right hbad]
                      push Not at hposk
                      obtain ⟨r, hr⟩ := hposk
                      have hkr0 : (k r : ℕ) = 0 := Nat.eq_zero_of_le_zero hr
                      have hprod0 : (List.ofFn fun r : Fin a.1 =>
                          PowerSeries.coeff (k r : ℕ)
                            (x (l.get (Fin.cast hlen.symm r)))).prod = 0 := by
                        rw [List.prod_ofFn]
                        exact Finset.prod_eq_zero (Finset.mem_univ r)
                          (by rw [hkr0]; exact hx0 _)
                      rw [hprod0, mul_zero, zero_smul]
                  · have hbad : ¬ Good ⟨S, a, m, k⟩ := by
                      intro hg
                      exact hsumk hg.1
                    rw [ite_eq_right hsumk, ite_eq_right hbad, mul_zero, zero_smul]
                · rw [ite_eq_right hzeta, mul_zero, smul_zero]
                  symm
                  refine Finset.sum_eq_zero fun k _ => ?_
                  have hbad : ¬ Good ⟨S, a, m, k⟩ := by
                    intro hg
                    exact hzeta hg.2.2
                  rw [ite_eq_right hbad]
      calc
        ((HahnSeries.ofPowerSeries ℤ R E * V).coeff K).coeff ζ
            = ∑ S ∈ Finset.range (M + 1),
                ((E.coeff S) * V.coeff (K - (S : ℤ))).coeff ζ := hRHS_expand K ζ hKge
        _ = ∑ S : Fin (M + 1), ∑ a : Fin (S.1 + 1),
              (a.1.factorial : ℂ)⁻¹ •
                ((PowerSeries.coeff S.1 (T ^ a.1) *
                  V.coeff (K - (S.1 : ℤ))).coeff ζ) := hStepA
        _ = ∑ p : Idx0, if Good p then Lterm p else 0 := hStepB
        _ = ∑ p : {p : Idx0 // Good p}, Lterm p := by
              rw [← Finset.sum_filter]
              exact Finset.sum_subtype (Finset.univ.filter (fun p : Idx0 => Good p))
                (by intro x; simp) Lterm
    have hLHS_L : (∑ᶠ t : RawT, RT K ζ t) =
        ∑ p : {p : Idx0 // Good p}, Lterm p := by
      have hemb_inj : ∀ (p p' : Idx0) (idx idx' : Fin N),
          emb p idx = emb p' idx' → p = p' ∧ idx = idx' := by
        rintro ⟨S, a, m, k⟩ ⟨S', a', m', k'⟩ idx idx' hEq
        dsimp only [emb] at hEq
        have hidx : idx = idx' := by
          have h := congrArg (fun t : RawT => t.2.2.1) hEq
          exact h
        have hlen_eq : a.1 = a'.1 := by
          have h := congrArg (fun t : RawT => t.2.2.2.2.length) hEq
          simpa using h
        have hSval : S.1 = S'.1 := by
          have h := congrArg (fun t : RawT => t.2.2.2.1.1.2) hEq
          have h' : K - (S.1 : ℤ) = K - (S'.1 : ℤ) := by simpa using h
          omega
        have hS : S = S' := Fin.ext hSval
        subst S'
        have ha : a = a' := Fin.ext hlen_eq
        subst a'
        have hfac := congrArg (fun t : RawT => t.2.2.2.2) hEq
        have hfun_eq := List.ofFn_inj.mp hfac
        have hk_eq : k = k' := by
          funext r
          apply Fin.ext
          have hp := congrFun hfun_eq r
          have hsec := congrArg
            (fun y : Fin N × ((L × ℤ) × (J →₀ ℕ)) => y.2.1.2) hp
          have hsec' : ((k r : ℕ) : ℤ) = ((k' r : ℕ) : ℤ) := by simpa using hsec
          exact Nat.cast_injective (R := ℤ) hsec'
        have hlen_m : (m.val.val.sort (· ≤ ·)).length = a.1 := by
          rw [Multiset.length_sort]
          exact m.val.property
        have hlen_m' : (m'.val.val.sort (· ≤ ·)).length = a.1 := by
          rw [Multiset.length_sort]
          exact m'.val.property
        have hlab_fun :
            (fun r : Fin a.1 => (m.val.val.sort (· ≤ ·)).get
              (Fin.cast hlen_m.symm r)) =
            (fun r : Fin a.1 => (m'.val.val.sort (· ≤ ·)).get
              (Fin.cast hlen_m'.symm r)) := by
          funext r
          exact congrArg Prod.fst (congrFun hfun_eq r)
        have hll : (m.val.val.sort (· ≤ ·)) = (m'.val.val.sort (· ≤ ·)) := by
          have h1 := hofFn_get_cast (m.val.val.sort (· ≤ ·)) a.1 hlen_m
          have h2 := hofFn_get_cast (m'.val.val.sort (· ≤ ·)) a.1 hlen_m'
          rw [← h1, ← h2, hlab_fun]
        have hmval : m.val.val = m'.val.val := by
          calc
            m.val.val =
                ((m.val.val.sort (· ≤ ·) : List (Fin N)) : Multiset (Fin N)) :=
              (Multiset.sort_eq _ _).symm
            _ = ((m'.val.val.sort (· ≤ ·) : List (Fin N)) : Multiset (Fin N)) := by
              rw [hll]
            _ = m'.val.val := Multiset.sort_eq _ _
        have hm : m = m' := Subtype.ext (Subtype.ext hmval)
        subst m'
        subst k'
        exact ⟨rfl, hidx⟩
      have hshape : ∀ (t : RawT), RT K ζ t ≠ 0 →
          ∃ p : {p : Idx0 // Good p}, ∃ idx : Fin N, emb p.1 idx = t := by
        intro t ht
        obtain ⟨d, k, idx, w, factors⟩ := t
        have hb := hbasic K ζ (d, k, idx, w, factors) ht
        dsimp only at hb
        obtain ⟨hd0, hw0, hwB, hwK, hKsum, hfac, hpair, hkz, hvrepr⟩ := hb
        let aNat : ℕ := factors.length
        let Snat : ℕ := (factors.map fun y => y.2.1.2.toNat).sum
        have hS_cast : (Snat : ℤ) = (factors.map fun y => y.2.1.2).sum := by
          dsimp only [Snat]
          have hcast_sum : ∀ l : List (Fin N × ((L × ℤ) × (J →₀ ℕ))),
              (∀ y ∈ l, 0 < y.2.1.2) →
              (((l.map fun y => y.2.1.2.toNat).sum : ℕ) : ℤ) =
                (l.map fun y => y.2.1.2).sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons y l ih =>
              simp only [List.map_cons, List.sum_cons, Nat.cast_add]
              rw [ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
              rw [Int.toNat_of_nonneg (le_of_lt (hl y List.mem_cons_self))]
          exact hcast_sum factors (fun y hy => (hfac y hy).2.2.1)
        have hS_nonneg : 0 ≤ (factors.map fun y => y.2.1.2).sum := by
          rw [← hS_cast]
          exact Nat.cast_nonneg Snat
        have hS_le_M : (factors.map fun y => y.2.1.2).sum ≤ (M : ℤ) := by
          rw [hM]
          omega
        have hS_le_M_int : (Snat : ℤ) ≤ (M : ℤ) := by
          rw [hS_cast]
          exact hS_le_M
        have hSnat_le_M : Snat ≤ M := by
          exact_mod_cast hS_le_M_int
        have hlen_le_nat : factors.length ≤ Snat := by
          have hposNat : ∀ i ∈ factors.map (fun y => y.2.1.2.toNat), 1 ≤ i := by
            intro i hi
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hi
            exact Int.pos_iff_toNat_pos.mp (hfac y hy).2.2.1
          have h := List.length_le_sum_of_one_le
            (factors.map fun y => y.2.1.2.toNat) hposNat
          simpa only [List.length_map, Snat] using h
        let Sfin : Fin (M + 1) := ⟨Snat, Nat.lt_succ_of_le hSnat_le_M⟩
        let aFin : Fin (Sfin.1 + 1) := ⟨factors.length, Nat.lt_succ_of_le hlen_le_nat⟩
        let mVal : Sym (Fin N) factors.length :=
          ⟨((factors.map Prod.fst : List (Fin N)) : Multiset (Fin N)), by simp⟩
        have hmVal_mem : mVal ∈ (Finset.univ : Finset (Fin N)).sym factors.length := by
          rw [Finset.mem_sym_iff]
          intro x _
          exact Finset.mem_univ x
        let mFin : (Finset.univ : Finset (Fin N)).sym factors.length := ⟨mVal, hmVal_mem⟩
        let kFin : Fin factors.length → Fin (Snat + 1) := fun r =>
          ⟨(factors.get r).2.1.2.toNat,
            Nat.lt_succ_of_le
              (List.single_le_sum (l := factors.map fun y => y.2.1.2.toNat)
                (fun _ _ => Nat.zero_le _) ((factors.get r).2.1.2.toNat)
                (List.mem_map.mpr ⟨factors.get r, List.get_mem factors r, rfl⟩))⟩
        let P : Fin N →₀ ℕ :=
          (((factors.map Prod.fst : List (Fin N)) : Multiset (Fin N))).toFinsupp
        let j : ℕ := ((k : ℤ) - ζ).toNat
        have hfund_ne : genusZeroFundamentalSolution B b
            (fun j : Fin N => decide (deg j % 2 = 1)) cor (b idx)
            (decide (deg idx % 2 = 1)) d P j ≠ 0 := by
          intro h0
          apply ht
          dsimp only [RT]
          rw [ordinaryFourierSolutionRawTerm_def]
          dsimp only
          split_ifs with hg
          · rfl
          · rw [h0, smul_zero]
        have hfund0 : genusZeroFundamentalSolution B b
            (fun j : Fin N => decide (deg j % 2 = 1)) cor (b idx)
            (decide (deg idx % 2 = 1)) 0 P j ≠ 0 := by
          simpa only [hd0] using hfund_ne
        have hbs_ne : basisSolution Y B cor b deg idx (0, P) j ≠ 0 := by
          rw [basisSolution_def]
          exact hfund0
        have hPeven : ∀ i ∈ P.support, Even (deg i) := by
          intro i hi
          have hiMul : i ∈ (((factors.map Prod.fst : List (Fin N)) : Multiset (Fin N))) := by
            have hi' := hi
            dsimp only [P] at hi'
            rw [Multiset.toFinsupp_support, Multiset.mem_toFinset] at hi'
            exact hi'
          have hiList : i ∈ factors.map Prod.fst := by simpa using hiMul
          obtain ⟨y, hy, hyl⟩ := List.mem_map.mp hiList
          have hrepr := (hfac y hy).2.2.2
          have hcoord := hcoord_even y.2.1.2 y.1 hrepr
          simpa [hyl] using hcoord
        have hPdeg : P.degree = aNat := by
          have hcard := Finsupp.card_toMultiset_eq_degree P
          rw [← hcard]
          dsimp only [P, aNat]
          rw [Multiset.toFinsupp_toMultiset]
          simp
        have hbs_eq := basisSolution_class_zero_even Y b deg hb B cor hIn P hPeven idx j
        have hj_eq : j = P.degree := by
          by_contra hne
          rw [hbs_eq, ite_eq_right hne] at hbs_ne
          exact hbs_ne rfl
        have hj : j = aNat := by rw [hj_eq, hPdeg]
        have hdiff_nonneg : 0 ≤ (k : ℤ) - ζ := by omega
        have hdiff_eq : (k : ℤ) - ζ = (aNat : ℤ) := by
          have hcast := Int.toNat_of_nonneg hdiff_nonneg
          rw [show (((k : ℤ) - ζ).toNat) = aNat from hj] at hcast
          exact hcast.symm
        have hlevel_cast : (k : ℤ) = ζ + (aNat : ℤ) := by omega
        have hlevel_nonneg : 0 ≤ ζ + (aNat : ℤ) := by
          have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
          omega
        have hlevel : k = (ζ + (aNat : ℤ)).toNat := by
          apply Nat.cast_injective (R := ℤ)
          rw [hlevel_cast, Int.toNat_of_nonneg hlevel_nonneg]
        let p : Idx0 := ⟨Sfin, aFin, mFin, kFin⟩
        have hpGood : Good p := by
          dsimp only [Good, p]
          refine ⟨?_, ?_, ?_⟩
          · have hsum_k : (∑ r : Fin factors.length, (kFin r : ℕ)) = Snat := by
              calc
                (∑ r : Fin factors.length, (kFin r : ℕ))
                  = ∑ r : Fin factors.length,
                      (factors.get r).2.1.2.toNat := rfl
                _ = (List.ofFn fun r : Fin factors.length =>
                      (factors.get r).2.1.2.toNat).sum := by rw [List.sum_ofFn]
                _ = (factors.map fun y => y.2.1.2.toNat).sum := by
                      congr 1
                      rw [show (fun r : Fin factors.length =>
                            (factors.get r).2.1.2.toNat) =
                          (fun y => y.2.1.2.toNat) ∘ factors.get from rfl]
                      rw [← List.map_ofFn, List.ofFn_get]
                _ = Snat := rfl
            exact hsum_k
          · intro r
            exact Int.pos_iff_toNat_pos.mp (hfac (factors.get r)
              (List.get_mem factors r)).2.2.1
          · change 0 ≤ ζ + (factors.length : ℤ)
            rw [← hlevel_cast]
            exact Nat.cast_nonneg k
        let l0 : List (Fin N) :=
          ((factors.map Prod.fst : List (Fin N)) : Multiset (Fin N)).sort (· ≤ ·)
        have hlen0 : l0.length = aFin.1 := by
          dsimp only [l0, aFin]
          rw [Multiset.length_sort]
          simp
        have hl0_eq : l0 = factors.map Prod.fst := by
          have hl_sorted : l0.SortedLE :=
            List.sortedLE_iff_pairwise.mpr (by
              dsimp only [l0]
              exact Multiset.pairwise_sort _ _)
          have hf_sorted : (factors.map Prod.fst).SortedLE :=
            List.sortedLE_iff_pairwise.mpr hpair
          refine List.Perm.eq_of_sortedLE hl_sorted hf_sorted ?_
          rw [← Multiset.coe_eq_coe]
          dsimp only [l0]
          rw [Multiset.sort_eq]
        have hfactors_eq : List.ofFn (fun r : Fin aFin.1 =>
            (l0.get (Fin.cast hlen0.symm r),
              (((0 : L), ((kFin r : ℕ) : ℤ)), (0 : J →₀ ℕ)))) = factors := by
          have hpoint : ∀ r : Fin aFin.1,
              (l0.get (Fin.cast hlen0.symm r),
                (((0 : L), ((kFin r : ℕ) : ℤ)), (0 : J →₀ ℕ))) = factors.get r := by
            intro r
            refine Prod.ext ?_ ?_
            · have hlabel : l0.get (Fin.cast hlen0.symm r) = (factors.get r).1 := by
                rw [List.get_eq_getElem, List.get_eq_getElem]
                simp only [hl0_eq, List.getElem_map]
                rfl
              exact hlabel
            · have hyMem := List.get_mem factors r
              have hkval : ((kFin r : ℕ) : ℤ) = (factors.get r).2.1.2 := by
                dsimp only [kFin]
                exact Int.toNat_of_nonneg (le_of_lt (hfac (factors.get r) hyMem).2.2.1)
              refine Prod.ext ?_ ?_
              · refine Prod.ext ?_ ?_
                · exact (hfac (factors.get r) hyMem).1.symm
                · exact hkval
              · exact (hfac (factors.get r) hyMem).2.1.symm
          calc
            List.ofFn (fun r : Fin aFin.1 =>
                (l0.get (Fin.cast hlen0.symm r),
                  (((0 : L), ((kFin r : ℕ) : ℤ)), (0 : J →₀ ℕ))))
              = List.ofFn (fun r : Fin aFin.1 => factors.get r) := by
                  rw [List.ofFn_inj]
                  funext r
                  exact hpoint r
            _ = factors := List.ofFn_get factors
        have hemb_eq : emb p idx = (d, k, idx, w, factors) := by
          change (0, (ζ + (aFin.1 : ℤ)).toNat, idx,
            (((0 : L), K - (Sfin.1 : ℤ)), (0 : J →₀ ℕ)),
            List.ofFn fun r : Fin aFin.1 =>
              (l0.get (Fin.cast hlen0.symm r),
                (((0 : L), ((kFin r : ℕ) : ℤ)), (0 : J →₀ ℕ)))) =
            (d, k, idx, w, factors)
          refine Prod.ext hd0.symm ?_
          refine Prod.ext ?_ ?_
          · exact hlevel.symm
          refine Prod.ext rfl ?_
          refine Prod.ext ?_ ?_
          · have hSfinS : (Sfin.1 : ℤ) = (factors.map fun y => y.2.1.2).sum := hS_cast
            have hw1 : w.1.2 = K - (Sfin.1 : ℤ) := by omega
            refine Prod.ext (Prod.ext hw0.symm hw1.symm) hwB.symm
          · exact hfactors_eq
        exact ⟨⟨p, hpGood⟩, idx, hemb_eq⟩
      have hinner : ∀ (p : Idx0), Good p →
          (∑ idx : Fin N, RT K ζ (emb p idx)) = Lterm p := by
        intro p hpGood
        obtain ⟨S, a, m, k⟩ := p
        dsimp only [Good] at hpGood
        obtain ⟨hsumk, hposk, hzeta⟩ := hpGood
        let l : List (Fin N) := m.val.val.sort (· ≤ ·)
        have hlen : l.length = a.1 := by
          dsimp only [l]
          rw [Multiset.length_sort]
          exact m.val.property
        let level := (ζ + (a.1 : ℤ)).toNat
        let Pv : Polynomial H := v (0, K - (S.1 : ℤ)) 0
        let coeffProd : ℂ := (List.ofFn fun r : Fin a.1 =>
          PowerSeries.coeff (k r : ℕ) (x (l.get (Fin.cast hlen.symm r)))).prod
        let invProdFact : ℂ :=
          (((m.val.val.toFinsupp.prod fun _ n => n.factorial : ℕ) : ℂ))⁻¹
        let factors : List (Fin N × ((L × ℤ) × (J →₀ ℕ))) :=
          List.ofFn fun r : Fin a.1 =>
            (l.get (Fin.cast hlen.symm r), (((0 : L), ((k r : ℕ) : ℤ)), (0 : J →₀ ℕ)))
        have hlevel_cast : (level : ℤ) = ζ + (a.1 : ℤ) := by
          dsimp only [level]
          exact Int.toNat_of_nonneg hzeta
        have hlevel_sub : ((level : ℤ) - ζ).toNat = a.1 := by
          have h : (level : ℤ) - ζ = (a.1 : ℤ) := by
            rw [hlevel_cast]
            ring
          rw [h, Int.toNat_natCast]
        have hraw_idx : ∀ idx : Fin N, RT K ζ (emb ⟨S, a, m, k⟩ idx) =
            (b.repr (Pv.coeff level) idx * coeffProd * invProdFact) •
              ((l.map z).prod * b idx) := by
          intro idx
          have hemb_arg : emb ⟨S, a, m, k⟩ idx =
              (0, level, idx, (((0 : L), K - (S.1 : ℤ)), (0 : J →₀ ℕ)), factors) := by
            dsimp only [emb]
          have hraw0 : RT K ζ (emb ⟨S, a, m, k⟩ idx) =
              ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v
                (0, K) 0 ζ
                (0, level, idx, (((0 : L), K - (S.1 : ℤ)), (0 : J →₀ ℕ)), factors) := by
            dsimp only [RT]
          have hsum_factor_first : (∑ r : Fin a.1, ((0 : L), ((k r : ℕ) : ℤ))) =
              (0, (S.1 : ℤ)) := by
            refine Prod.ext ?_ ?_
            · rw [Prod.fst_sum]
              simp
            · rw [Prod.snd_sum]
              simpa only [Nat.cast_sum] using
                congrArg (fun n : ℕ => (n : ℤ)) hsumk
          have hlabels_factors : factors.map Prod.fst =
              List.ofFn (fun r : Fin a.1 => l.get (Fin.cast hlen.symm r)) := by
            dsimp only [factors]
            rw [List.map_ofFn]
            rfl
          have hsumf : (factors.map fun y => y.2.1).sum = (0, (S.1 : ℤ)) := by
            dsimp only [factors]
            rw [List.map_ofFn, List.sum_ofFn]
            exact hsum_factor_first
          have hfirst : exponent 0 +
              (((((0 : L), K - (S.1 : ℤ)), (0 : J →₀ ℕ)) ::
                factors.map Prod.snd).map Prod.fst).sum = (0, K) := by
            rw [h0]
            simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
            rw [hsumf]
            refine Prod.ext ?_ ?_
            · simp
            · simp
          have hbulk : (((((0 : L), K - (S.1 : ℤ)), (0 : J →₀ ℕ)) ::
                factors.map Prod.snd).map Prod.snd).sum = 0 := by
            simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
            dsimp only [factors]
            rw [List.map_ofFn, List.sum_ofFn]
            simp
          have hpair_labels : (factors.map Prod.fst).Pairwise (· ≤ ·) := by
            rw [hlabels_factors, hofFn_get_cast l a.1 hlen]
            dsimp only [l]
            exact Multiset.pairwise_sort _ _
          have hguard : ¬ (exponent 0 +
                (((((0 : L), K - (S.1 : ℤ)), (0 : J →₀ ℕ)) ::
                  factors.map Prod.snd).map Prod.fst).sum ≠ (0, K) ∨
              (((((0 : L), K - (S.1 : ℤ)), (0 : J →₀ ℕ)) ::
                factors.map Prod.snd).map Prod.snd).sum ≠ 0 ∨
              (level : ℤ) < ζ ∨ ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
              (∃ j, Odd (bulkDegree j) ∧ 1 < (0 : J →₀ ℕ) j)) := by
            rintro (h | h | h | h | h)
            · exact h hfirst
            · exact h hbulk
            · rw [hlevel_cast] at h
              omega
            · exact h hpair_labels
            · obtain ⟨j, -, hj⟩ := h
              simp at hj
          have hword : (((((0 : L), K - (S.1 : ℤ)), (0 : J →₀ ℕ)) ::
              factors.map Prod.snd).flatMap
              (fun x : (L × ℤ) × (J →₀ ℕ) => x.2.toMultiset.sort)) = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro x hx
            simp only [List.mem_cons, List.mem_map] at hx
            rcases hx with rfl | ⟨y, hy, rfl⟩
            · simp [Finsupp.toMultiset_zero]
            · have hy' : y ∈ List.ofFn (fun r : Fin a.1 =>
                  (l.get (Fin.cast hlen.symm r), (((0 : L), ((k r : ℕ) : ℤ)),
                    (0 : J →₀ ℕ)))) := by simpa only [factors] using hy
              obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hy'
              simp [Finsupp.toMultiset_zero]
          have hsign : bulkKoszulSign bulkDegree
              (((((0 : L), K - (S.1 : ℤ)), (0 : J →₀ ℕ)) ::
                factors.map Prod.snd).flatMap
                (fun x : (L × ℤ) × (J →₀ ℕ) => x.2.toMultiset.sort)).get = 1 := by
            rw [hword]
            unfold bulkKoszulSign
            simp
          have hfacprod : (factors.map fun y => b.repr (τ y.2.1 y.2.2) y.1).prod =
              coeffProd := by
            dsimp only [factors, coeffProd]
            rw [List.map_ofFn, List.prod_ofFn, List.prod_ofFn]
            refine Finset.prod_congr rfl fun r _ => ?_
            dsimp only [Function.comp_def, x]
            rw [PowerSeries.coeff_mk]
          rw [hraw0, ordinaryFourierSolutionRawTerm_def]
          dsimp only
          rw [ite_eq_right hguard]
          let Pm : Fin N →₀ ℕ := m.val.val.toFinsupp
          have hP_eq : (((factors.map Prod.fst : List (Fin N)) :
                Multiset (Fin N))).toFinsupp = Pm := by
            dsimp only [Pm]
            congr 1
            rw [hlabels_factors, hofFn_get_cast l a.1 hlen]
            simpa only [l] using Multiset.sort_eq m.val.val (· ≤ ·)
          by_cases hEven : ∀ i ∈ m.val.val, Even (deg i)
          · have hPeven : ∀ i ∈ Pm.support, Even (deg i) := by
              intro i hi
              have hi' := hi
              dsimp only [Pm] at hi'
              rw [Multiset.toFinsupp_support, Multiset.mem_toFinset] at hi'
              exact hEven i hi'
            have hPdeg : Pm.degree = a.1 := by
              have hcard := Finsupp.card_toMultiset_eq_degree Pm
              rw [← hcard]
              dsimp only [Pm]
              rw [Multiset.toFinsupp_toMultiset]
              exact m.val.property
            have hbs := basisSolution_class_zero_even Y b deg hb B cor hIn Pm hPeven idx a.1
            have hfund_even : genusZeroFundamentalSolution B b
                (fun j : Fin N => decide (deg j % 2 = 1)) cor (b idx)
                (decide (deg idx % 2 = 1)) 0 Pm a.1 =
                invProdFact • ((l.map b).prod * b idx) := by
              have hdef : genusZeroFundamentalSolution B b
                  (fun j : Fin N => decide (deg j % 2 = 1)) cor (b idx)
                  (decide (deg idx % 2 = 1)) 0 Pm a.1 =
                  basisSolution Y B cor b deg idx (0, Pm) a.1 := by
                rw [basisSolution_def]
              rw [hdef, hbs]
              have hcond : a.1 = Pm.degree := hPdeg.symm
              rw [ite_eq_left hcond]
              have hsort : Pm.toMultiset.sort (· ≤ ·) = l := by
                dsimp only [Pm, l]
                rw [Multiset.toFinsupp_toMultiset]
              rw [hsort]
            have hmap_b_z : l.map b = l.map z := by
              refine List.map_congr_left fun x hx => ?_
              have hxM : x ∈ m.val.val := by
                have h1 : x ∈ (l : Multiset (Fin N)) := by simpa using hx
                rwa [show (l : Multiset (Fin N)) = m.val.val from by
                  dsimp only [l]
                  exact Multiset.sort_eq m.val.val (· ≤ ·)] at h1
              have hev := hEven x hxM
              dsimp only [z]
              rw [ite_eq_left hev]
            rw [hsign, hc, hfacprod, hP_eq, hlevel_sub, hfund_even, hmap_b_z]
            simp only [Int.cast_one, one_mul, smul_smul]
            dsimp only [Pv]
          · push Not at hEven
            obtain ⟨i, hiM, hodd⟩ := hEven
            have hiList : i ∈ l := by
              have h1 : i ∈ (l : Multiset (Fin N)) := by
                rw [show (l : Multiset (Fin N)) = m.val.val from by
                  dsimp only [l]
                  exact Multiset.sort_eq m.val.val (· ≤ ·)]
                exact hiM
              simpa using h1
            obtain ⟨r, hr⟩ := List.mem_iff_get.mp hiList
            let r' : Fin a.1 := Fin.cast hlen r
            have hget : l.get (Fin.cast hlen.symm r') = i := by
              have hcast : Fin.cast hlen.symm r' = r := by
                apply Fin.ext
                simp [r']
              rw [hcast, hr]
            have hcoeffProd_zero : coeffProd = 0 := by
              dsimp only [coeffProd]
              rw [List.prod_ofFn]
              refine Finset.prod_eq_zero (Finset.mem_univ r') ?_
              rw [hget]
              have hzero : PowerSeries.coeff (k r' : ℕ) (x i) = 0 := by
                dsimp only [x]
                rw [PowerSeries.coeff_mk]
                have hnotEven : ¬ Even (deg i) := Nat.not_even_iff_odd.mpr hodd
                exact hcoord_odd_zero (k r') i hnotEven
              exact hzero
            rw [hfacprod, hcoeffProd_zero]
            simp
        calc
          (∑ idx : Fin N, RT K ζ (emb ⟨S, a, m, k⟩ idx))
            = ∑ idx : Fin N, (b.repr (Pv.coeff level) idx * coeffProd * invProdFact) •
                ((l.map z).prod * b idx) := by
              refine Finset.sum_congr rfl fun idx _ => hraw_idx idx
          _ = ∑ idx : Fin N,
                (b.repr (Pv.coeff level) idx * (coeffProd * invProdFact)) •
                ((l.map z).prod * b idx) := by
              refine Finset.sum_congr rfl fun idx _ => by rw [mul_assoc]
          _ = (invProdFact * coeffProd) • ((l.map z).prod * Pv.coeff level) := by
              rw [hsum_repr ((l.map z).prod) (Pv.coeff level)
                (coeffProd * invProdFact), mul_comm coeffProd invProdFact]
          _ = Lterm ⟨S, a, m, k⟩ := by
              dsimp only [Lterm]
      have hsupp : Function.support (RT K ζ) ⊆
          ↑((Finset.univ.image (fun q : {p : Idx0 // Good p} × Fin N =>
            emb q.1 q.2) : Finset RawT) : Set RawT) := by
        intro t ht
        obtain ⟨p, idx, hp⟩ := hshape t ht
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(p, idx), Finset.mem_univ _, hp⟩)
      have hinj : Function.Injective
          (fun q : {p : Idx0 // Good p} × Fin N => emb q.1 q.2) := by
        intro q₁ q₂ h
        obtain ⟨p₁, idx₁⟩ := q₁
        obtain ⟨p₂, idx₂⟩ := q₂
        obtain ⟨hp, hi⟩ := hemb_inj p₁.1 p₂.1 idx₁ idx₂ h
        exact Prod.ext (Subtype.ext hp) hi
      rw [finsum_eq_sum_of_support_subset _ hsupp]
      rw [Finset.sum_image (fun q₁ _ q₂ _ h => hinj h)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      exact hinner p.1 p.2
    rw [(hall N b deg hb (0, K) 0 ζ).2, hLHS_L, hRHS_L]

/-- At the trivial bulk monomial, the loop expansion of the ordinary Fourier solution value is
multiplication of its input series by the truncated exponential of the center shift series. -/
theorem ordinaryFourierSolutionValue_zero_exponent_exp
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ) (C : AddSubmonoid L)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y = 0 → x = 0 ∧ y = 0)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L × ℤ)
    (hexp : ∀ d, (exponent d).1 ∈ C) (h0 : exponent 0 = 0)
    (hexp0 : ∀ d, (exponent d).1 = 0 → d = 0)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ) (hc : character 0 = 1)
    (τ : L × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ : ∀ l m, l.1 ∉ C → τ l m = 0) (hτ0 : ∀ k : ℤ, k ≤ 0 → τ (0, k) 0 = 0)
    (v : L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv : ∀ l m, l.1 ∉ C → v l m = 0)
    (out : L × ℤ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (hτe : ∀ k : ℤ, ∃ q : ℕ, Even q ∧
      ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q),
        τ (0, k) 0 = DirectSum.of
          (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) q x)
    (K₀ : ℤ) (hvK : ∀ k : ℤ, k < K₀ → v (0, k) 0 = 0)
    (V O : LaurentSeries (LaurentPolynomial
      (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)))
    (hV : ∀ K : ℤ, V.coeff K = Polynomial.toLaurent (v (0, K) 0))
    (hO : ∀ K z : ℤ, (O.coeff K).coeff z = out (0, K) 0 z) :
    let T : PowerSeries (LaurentPolynomial
        (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) :=
      PowerSeries.mk fun k : ℕ =>
        LaurentPolynomial.C (τ (0, (k : ℤ)) 0) * LaurentPolynomial.T (-1)
    O = HahnSeries.ofPowerSeries ℤ (LaurentPolynomial
        (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (PowerSeries.mk fun k : ℕ => ∑ a ∈ Finset.range (k + 1),
        (a.factorial : ℂ)⁻¹ • PowerSeries.coeff k (T ^ a)) * V := by
  refine HahnSeries.ext ?_
  funext K
  refine LaurentPolynomial.ext ?_
  intro z
  exact (hO K z).trans (ordinaryFourierSolutionValue_zero_exponent_exp_coeff
    Y bulkDegree C hC exponent hexp h0 hexp0 character hc τ hτ hτ0 v hv out h
    hτe K₀ hvK V hV K z)

end HodgeAtoms
