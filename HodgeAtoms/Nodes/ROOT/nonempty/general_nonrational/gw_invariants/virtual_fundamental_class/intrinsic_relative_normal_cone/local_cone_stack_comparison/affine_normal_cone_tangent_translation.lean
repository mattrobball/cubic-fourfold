module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.LinearAlgebra.Dual.FiniteProjective
import TauCeti.RingTheory.AdicCompletion.Pow
import Mathlib.Algebra.Polynomial.AlgebraMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_injective.associated_graded_degree_one_ext

public section

namespace HodgeAtoms

/-- Under smoothness `A → B`, any `A`-derivation `D : B → R` is a finite sum of
`R`-multiples (via `algebraMap B R`) of `B`-valued `A`-derivations of `B`. -/
private theorem derivation_eq_sum_bvalued_of_smooth
    {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A B] [Algebra A R] [Algebra B R] [IsScalarTower A B R]
    [Algebra.Smooth A B] (D : Derivation A B R) :
    ∃ n : ℕ, ∃ δ : Fin n → Derivation A B B, ∃ r : Fin n → R,
      ∀ b : B, D b = ∑ i, r i * algebraMap B R (δ i b) := by
  obtain ⟨n, e, φ, he⟩ :=
    TauCeti.exists_sum_dual_smul_eq (R := B) (M := KaehlerDifferential A B)
  refine ⟨n, fun i => (φ i).compDer (KaehlerDifferential.D A B),
    fun i => D.liftKaehlerDifferential (e i), fun b => ?_⟩
  have hb : KaehlerDifferential.D A B b =
      ∑ i, (φ i) (KaehlerDifferential.D A B b) • e i := (he _).symm
  calc D b = D.liftKaehlerDifferential (KaehlerDifferential.D A B b) :=
        (D.liftKaehlerDifferential_comp_D b).symm
    _ = ∑ i, (φ i) (KaehlerDifferential.D A B b) • D.liftKaehlerDifferential (e i) := by
        rw [congrArg D.liftKaehlerDifferential hb, map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    _ = ∑ i, D.liftKaehlerDifferential (e i) *
          algebraMap B R (((φ i).compDer (KaehlerDifferential.D A B)) b) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hδ : ((φ i).compDer (KaehlerDifferential.D A B)) b =
            (φ i) (KaehlerDifferential.D A B b) := by
          rw [Derivation.coe_comp]
          rfl
        rw [hδ, Algebra.smul_def, mul_comm]

/-- Smooth integration of a `B`-valued derivation: `Φ b` has constant coefficient `b`
and `X`-coefficient `δ b`. Proved by lifting the first jet modulo `X ^ 2` along the
adic completeness of `PowerSeries B`. -/
private theorem exists_algHom_powser_coeff_zero_one_of_smooth
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Smooth A B]
    (δ : Derivation A B B) :
    ∃ Φ : B →ₐ[A] PowerSeries B,
      ∀ b : B, PowerSeries.coeff 0 (Φ b) = b ∧ PowerSeries.coeff 1 (Φ b) = δ b := by
  haveI : IsAdicComplete
      (Ideal.span {(PowerSeries.X : PowerSeries B) ^ 2}) (PowerSeries B) := by
    have h := IsAdicComplete.pow (R := PowerSeries B) (M := PowerSeries B)
      (I := (Ideal.span {PowerSeries.X} : Ideal (PowerSeries B))) (n := 2) (by norm_num)
    rwa [Ideal.span_singleton_pow] at h
  -- The first jet of `δ`, as a map into `PowerSeries B ⧸ (X ^ 2)`.
  obtain ⟨Φ₂, hΦ₂⟩ : ∃ f : B →ₐ[A]
        PowerSeries B ⧸ Ideal.span {(PowerSeries.X : PowerSeries B) ^ 2},
      ∀ b : B, f b = Ideal.Quotient.mk _
        (PowerSeries.C b + PowerSeries.X * PowerSeries.C (δ b)) := by
    refine ⟨{
      toFun := fun b => Ideal.Quotient.mk _
        (PowerSeries.C b + PowerSeries.X * PowerSeries.C (δ b))
      map_one' := by simp
      map_mul' := by
        intro a b
        rw [← map_mul]
        symm
        rw [Ideal.Quotient.eq]
        have hδ : δ (a * b) = a * δ b + b * δ a := by
          rw [Derivation.leibniz]
          simp [smul_eq_mul]
        have heq : (PowerSeries.C a + PowerSeries.X * PowerSeries.C (δ a)) *
              (PowerSeries.C b + PowerSeries.X * PowerSeries.C (δ b)) -
            (PowerSeries.C (a * b) + PowerSeries.X * PowerSeries.C (δ (a * b))) =
            PowerSeries.X ^ 2 * PowerSeries.C (δ a * δ b) := by
          rw [hδ]
          simp only [map_mul, map_add]
          ring
        rw [heq]
        exact (Ideal.span {(PowerSeries.X : PowerSeries B) ^ 2}).mul_mem_right _
          (Ideal.mem_span_singleton_self _)
      map_zero' := by simp
      map_add' := by
        intro a b
        rw [← map_add]
        congr 1
        simp only [map_add]
        ring
      commutes' := by
        intro r
        have hδr : δ (algebraMap A B r) = 0 := Derivation.map_algebraMap δ r
        simp only [hδr, map_zero, mul_zero, add_zero]
        rw [← PowerSeries.algebraMap_apply]
        exact ((Ideal.Quotient.mkₐ A _).commutes r).symm }, fun b => rfl⟩
  obtain ⟨Φ, hΦ⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete Φ₂
  refine ⟨Φ, fun b => ?_⟩
  have hmk : Ideal.Quotient.mk
        (Ideal.span {(PowerSeries.X : PowerSeries B) ^ 2}) (Φ b) =
      Ideal.Quotient.mk _
        (PowerSeries.C b + PowerSeries.X * PowerSeries.C (δ b)) := by
    have hb := AlgHom.ext_iff.mp hΦ b
    simpa [hΦ₂ b] using hb
  have hdvd : (PowerSeries.X : PowerSeries B) ^ 2 ∣
      Φ b - (PowerSeries.C b + PowerSeries.X * PowerSeries.C (δ b)) := by
    rw [← Ideal.mem_span_singleton]
    exact Ideal.Quotient.eq.mp hmk
  have hcoeff := (PowerSeries.X_pow_dvd_iff).mp hdvd
  have h0 := hcoeff 0 (by norm_num)
  have h1 := hcoeff 1 (by norm_num)
  simp only [map_sub] at h0 h1
  constructor
  · have hc : PowerSeries.coeff 0
        (PowerSeries.C b + PowerSeries.X * PowerSeries.C (δ b)) = b := by simp
    rw [hc] at h0
    exact eq_of_sub_eq_zero h0
  · have hc : PowerSeries.coeff 1
        (PowerSeries.C b + PowerSeries.X * PowerSeries.C (δ b)) = δ b := by simp
    rw [hc] at h1
    exact eq_of_sub_eq_zero h1

/-- Filtration compatibility for any `A`-algebra map into power series whose constant
coefficient is the identity: the `k`-th coefficient of the image of an element of `I ^ n`
lies in `I ^ (n - k)`. -/
private theorem powerSeries_coeff_mem_ideal_pow_sub
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B)
    (Φ : B →ₐ[A] PowerSeries B)
    (h0 : ∀ b, PowerSeries.coeff 0 (Φ b) = b) (n k : ℕ) {b : B} (hb : b ∈ I ^ n) :
    PowerSeries.coeff k (Φ b) ∈ I ^ (n - k) := by
  induction n generalizing b k with
  | zero => simp
  | succ n ih =>
      rw [pow_succ] at hb
      revert k
      refine Submodule.mul_induction_on hb ?_ ?_
      · intro x hx y hy k
        rw [map_mul, PowerSeries.coeff_mul]
        apply sum_mem
        intro p hp
        obtain ⟨i, j⟩ := p
        have hij : i + j = k := Finset.mem_antidiagonal.mp hp
        have hx_i : PowerSeries.coeff i (Φ x) ∈ I ^ (n - i) := ih i hx
        by_cases hj : j = 0
        · subst hj
          have hy0 : PowerSeries.coeff 0 (Φ y) ∈ I ^ 1 := by
            rw [h0 y]
            simpa using hy
          have hterm : PowerSeries.coeff i (Φ x) * PowerSeries.coeff 0 (Φ y) ∈
              I ^ (n - i) * I ^ 1 := Ideal.mul_mem_mul hx_i hy0
          rw [← pow_add] at hterm
          exact Ideal.pow_le_pow_right (by omega) hterm
        · have hterm : PowerSeries.coeff i (Φ x) * PowerSeries.coeff j (Φ y) ∈
              I ^ (n - i) := Ideal.mul_mem_right _ _ hx_i
          exact Ideal.pow_le_pow_right (by omega) hterm
      · intro x y hx hy k
        rw [map_add, map_add]
        exact add_mem (hx k) (hy k)

/-- Coefficient descent: the `k`-th coefficient of `Φ x`, for `x ∈ I ^ n` with `k ≤ n`,
gives a well-defined additive map on the degree-`n` graded piece, landing in degree
`n - k` of the associated graded ring. -/
private theorem powerSeries_coeff_descent
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B)
    (Φ : B →ₐ[A] PowerSeries B)
    (h0 : ∀ b, PowerSeries.coeff 0 (Φ b) = b) (n k : ℕ) (hk : k ≤ n) :
    ∃ f : I.GradedPiece n →+ I.AssociatedGraded,
      ∀ x : ↥(I ^ n), f (Submodule.Quotient.mk x) =
        Ideal.AssociatedGraded.mk I (n - k)
          ⟨PowerSeries.coeff k (Φ x),
            powerSeries_coeff_mem_ideal_pow_sub I Φ h0 n k x.property⟩ := by
  let g : ↥(I ^ n) →+ I.AssociatedGraded :=
    { toFun := fun x => Ideal.AssociatedGraded.mk I (n - k)
        ⟨PowerSeries.coeff k (Φ x),
          powerSeries_coeff_mem_ideal_pow_sub I Φ h0 n k x.property⟩
      map_zero' := by
        simp
      map_add' := by
        intro x y
        have hsub : (⟨PowerSeries.coeff k (Φ ((x + y : ↥(I ^ n)) : B)),
            powerSeries_coeff_mem_ideal_pow_sub I Φ h0 n k (x + y).property⟩ :
            ↥(I ^ (n - k))) =
            ⟨PowerSeries.coeff k (Φ (x : B)),
              powerSeries_coeff_mem_ideal_pow_sub I Φ h0 n k x.property⟩ +
            ⟨PowerSeries.coeff k (Φ (y : B)),
              powerSeries_coeff_mem_ideal_pow_sub I Φ h0 n k y.property⟩ := by
          apply Subtype.ext
          simp [map_add]
        rw [hsub]
        exact map_add _ _ _ }
  have hg : (Submodule.comap (I ^ n).subtype (I ^ (n + 1))).toAddSubgroup ≤
      AddMonoidHom.ker g := by
    intro x hx
    rw [AddMonoidHom.mem_ker]
    have hxmem : (x : B) ∈ I ^ (n + 1) := hx
    have hmem := powerSeries_coeff_mem_ideal_pow_sub I Φ h0 (n + 1) k hxmem
    have hdeg : n + 1 - k = (n - k) + 1 := by omega
    rw [hdeg] at hmem
    exact (Ideal.AssociatedGraded.mk_eq_zero_iff _).mpr hmem
  refine ⟨QuotientAddGroup.lift _ g hg, fun x => ?_⟩
  rfl

/-- Fixed-coefficient product rule for the descent maps: for `x ∈ I ^ m`, `y ∈ I ^ n`
and `k ≤ m + n`, the `k`-th coefficient of `Φ (x * y)` decomposes over the antidiagonal
as a sum of products of the corresponding coefficients of `Φ x` and `Φ y`, as classes
in the associated graded ring. Coefficients beyond the filtration degree vanish, both
as descent maps (`F t j = 0` for `j > t`) and, on the product side, because the other
factor then lies in a high enough power of `I` that its class in degree `m + n - k` is
zero. -/
private theorem powerSeries_coeff_descent_mul
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B)
    (Φ : B →ₐ[A] PowerSeries B)
    (h0 : ∀ b, PowerSeries.coeff 0 (Φ b) = b)
    (F : ∀ n, ℕ → I.GradedPiece n →+ I.AssociatedGraded)
    (hF : ∀ {n k : ℕ} (hk : k ≤ n) (x : ↥(I ^ n)),
      F n k (Submodule.Quotient.mk x) =
        Ideal.AssociatedGraded.mk I (n - k)
          ⟨PowerSeries.coeff k (Φ (x : B)),
            powerSeries_coeff_mem_ideal_pow_sub I Φ h0 n k x.property⟩)
    (hFlt : ∀ {n k : ℕ}, n < k → F n k = 0)
    {m n k : ℕ} (hk : k ≤ m + n) (x : ↥(I ^ m)) (y : ↥(I ^ n)) :
    F (m + n) k (Submodule.Quotient.mk
        ⟨(x : B) * (y : B), Ideal.mul_mem_pow_add x.property y.property⟩) =
      ∑ ij ∈ Finset.antidiagonal k,
        F m ij.1 (Submodule.Quotient.mk x) *
          F n ij.2 (Submodule.Quotient.mk y) := by
  have hmem : ∀ ij ∈ Finset.antidiagonal k,
      PowerSeries.coeff ij.1 (Φ (x : B)) * PowerSeries.coeff ij.2 (Φ (y : B)) ∈
        I ^ (m + n - k) := by
    intro ij hij
    have hsum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
    have hxmem := powerSeries_coeff_mem_ideal_pow_sub I Φ h0 m ij.1 x.property
    have hymem := powerSeries_coeff_mem_ideal_pow_sub I Φ h0 n ij.2 y.property
    by_cases hi : ij.1 ≤ m
    · by_cases hj : ij.2 ≤ n
      · have hprod := Ideal.mul_mem_pow_add hxmem hymem
        have hexp : m - ij.1 + (n - ij.2) = m + n - k := by omega
        rwa [hexp] at hprod
      · have hle : m + n - k ≤ m - ij.1 := by omega
        exact Ideal.pow_le_pow_right hle (Ideal.mul_mem_right _ _ hxmem)
    · have hle : m + n - k ≤ n - ij.2 := by omega
      exact Ideal.pow_le_pow_right hle (Ideal.mul_mem_left _ _ hymem)
  have hcoeff : PowerSeries.coeff k (Φ ((x : B) * (y : B))) =
      ∑ ij ∈ Finset.antidiagonal k,
        PowerSeries.coeff ij.1 (Φ (x : B)) * PowerSeries.coeff ij.2 (Φ (y : B)) := by
    rw [map_mul, PowerSeries.coeff_mul]
  refine Eq.trans
    (b := ∑ ij ∈ (Finset.antidiagonal k).attach,
      Ideal.AssociatedGraded.mk I (m + n - k)
        ⟨PowerSeries.coeff ij.1.1 (Φ (x : B)) *
          PowerSeries.coeff ij.1.2 (Φ (y : B)), hmem ij.1 ij.2⟩) ?_ ?_
  · rw [hF hk, ← map_sum]
    apply congrArg
    apply Subtype.ext
    simp only [Submodule.coe_sum]
    rw [hcoeff]
    exact (Finset.sum_attach (Finset.antidiagonal k)
      (fun ij => PowerSeries.coeff ij.1 (Φ (x : B)) *
        PowerSeries.coeff ij.2 (Φ (y : B)))).symm
  · rw [← Finset.sum_attach (Finset.antidiagonal k)
      (fun ij => F m ij.1 (Submodule.Quotient.mk x) *
        F n ij.2 (Submodule.Quotient.mk y))]
    refine Finset.sum_congr rfl fun ij _ => ?_
    have hsum : ij.1.1 + ij.1.2 = k := Finset.mem_antidiagonal.mp ij.2
    have hxmem := powerSeries_coeff_mem_ideal_pow_sub I Φ h0 m ij.1.1 x.property
    have hymem := powerSeries_coeff_mem_ideal_pow_sub I Φ h0 n ij.1.2 y.property
    by_cases hi : ij.1.1 ≤ m
    · by_cases hj : ij.1.2 ≤ n
      · have hdeg : m - ij.1.1 + (n - ij.1.2) = m + n - k := by omega
        rw [hF hi, hF hj, Ideal.AssociatedGraded.mk_mul_mk,
          Ideal.AssociatedGraded.mk_congr hdeg]
      · have hgt : n < ij.1.2 := by omega
        rw [hFlt hgt]
        simp only [AddMonoidHom.zero_apply, mul_zero]
        exact (Ideal.AssociatedGraded.mk_eq_zero_iff _).mpr
          (Ideal.pow_le_pow_right (by omega) (Ideal.mul_mem_right _ _ hxmem))
    · have hgt : m < ij.1.1 := by omega
      rw [hFlt hgt]
      simp only [AddMonoidHom.zero_apply, zero_mul]
      exact (Ideal.AssociatedGraded.mk_eq_zero_iff _).mpr
        (Ideal.pow_le_pow_right (by omega) (Ideal.mul_mem_left _ _ hymem))

/-- Assembling the descent maps into a graded algebra action: for `I Φ h0 F hF hFlt`
exactly as in `powerSeries_coeff_descent_mul`, there is a `B`-algebra map from the
associated graded ring to polynomials over it whose `k`-th coefficient on a degree-`n`
class is the descent map `F n k` of that class. -/
private theorem powerSeries_coeff_descent_algHom
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B)
    (Φ : B →ₐ[A] PowerSeries B)
    (h0 : ∀ b, PowerSeries.coeff 0 (Φ b) = b)
    (F : ∀ n, ℕ → I.GradedPiece n →+ I.AssociatedGraded)
    (hF : ∀ {n k : ℕ} (hk : k ≤ n) (x : ↥(I ^ n)),
      F n k (Submodule.Quotient.mk x) =
        Ideal.AssociatedGraded.mk I (n - k)
          ⟨PowerSeries.coeff k (Φ (x : B)),
            powerSeries_coeff_mem_ideal_pow_sub I Φ h0 n k x.property⟩)
    (hFlt : ∀ {n k : ℕ}, n < k → F n k = 0) :
    ∃ ρ : I.AssociatedGraded →ₐ[B] Polynomial I.AssociatedGraded,
      ∀ (n : ℕ) (x : ↥(I ^ n)) (k : ℕ),
        (ρ (Ideal.AssociatedGraded.mk I n x)).coeff k =
          F n k (Submodule.Quotient.mk x) := by
  let G : ∀ n, I.GradedPiece n →+ Polynomial I.AssociatedGraded := fun n =>
    { toFun := fun z => ∑ t ∈ Finset.range (n + 1), Polynomial.monomial t (F n t z)
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [map_add]
        rw [Finset.sum_add_distrib] }
  have hGcoeff : ∀ (n k : ℕ) (z : I.GradedPiece n), (G n z).coeff k = F n k z := by
    intro n k z
    have hsum : (G n z).coeff k =
        ∑ t ∈ Finset.range (n + 1), (Polynomial.monomial t (F n t z)).coeff k := by
      show (∑ t ∈ Finset.range (n + 1), Polynomial.monomial t (F n t z)).coeff k = _
      rw [← Polynomial.lcoeff_apply, map_sum]
      exact Finset.sum_congr rfl fun t _ => Polynomial.lcoeff_apply k _
    rw [hsum]
    by_cases hk : k ≤ n
    · rw [Finset.sum_eq_single k]
      · rw [Polynomial.coeff_monomial_apply, if_pos rfl]
      · intro t _ htk
        rw [Polynomial.coeff_monomial_apply, if_neg htk]
      · intro hknotin
        exfalso
        exact hknotin (Finset.mem_range.mpr (by omega))
    · have hgt : n < k := by omega
      rw [hFlt hgt]
      simp only [AddMonoidHom.zero_apply]
      apply Finset.sum_eq_zero
      intro t ht
      rw [Polynomial.coeff_monomial_apply]
      apply if_neg
      have htlt : t ≤ n := by
        have := Finset.mem_range.mp ht
        omega
      omega
  have hF00alg : ∀ b : B,
      F 0 0 (Submodule.Quotient.mk (⟨b, I.mem_pow_zero b⟩ : ↥(I ^ 0))) =
        algebraMap B I.AssociatedGraded b := by
    intro b
    rw [hF (le_refl 0) (⟨b, I.mem_pow_zero b⟩ : ↥(I ^ 0))]
    simp only [Nat.sub_zero, h0 b]
    exact Ideal.AssociatedGraded.mk_zero _
  have hone_piece : (GradedMonoid.GOne.one : I.GradedPiece 0) =
      Submodule.Quotient.mk (⟨1, I.mem_pow_zero 1⟩ : ↥(I ^ 0)) := by
    apply DirectSum.of_injective 0
    rw [← DirectSum.one_def, ← Ideal.AssociatedGraded.mk_apply,
      Ideal.AssociatedGraded.mk_zero_one]
  have hF_one : F 0 0 (GradedMonoid.GOne.one : I.GradedPiece 0) = 1 := by
    rw [hone_piece, hF00alg 1]
    exact map_one (algebraMap B I.AssociatedGraded)
  have honeG : G 0 GradedMonoid.GOne.one = 1 := by
    have hG0 : ∀ z : I.GradedPiece 0,
        G 0 z = Polynomial.monomial 0 (F 0 0 z) := by
      intro z
      show (∑ t ∈ Finset.range (0 + 1), Polynomial.monomial t (F 0 t z)) =
        Polynomial.monomial 0 (F 0 0 z)
      simp
    rw [hG0, hF_one, Polynomial.monomial_zero_one]
  have hmulG : ∀ {m n : ℕ} (x : I.GradedPiece m) (y : I.GradedPiece n),
      G (m + n) (GradedMonoid.GMul.mul x y) = G m x * G n y := by
    intro m n x y
    induction x using Submodule.Quotient.induction_on with | _ x =>
    induction y using Submodule.Quotient.induction_on with | _ y =>
    rw [Ideal.gradedGMul_mul, Ideal.gradedMul_mk]
    rw [Polynomial.ext_iff]
    intro k
    rw [hGcoeff, Polynomial.coeff_mul]
    simp only [hGcoeff]
    by_cases hk : k ≤ m + n
    · exact powerSeries_coeff_descent_mul I Φ h0 F hF hFlt hk x y
    · have hgt : m + n < k := by omega
      rw [hFlt hgt]
      simp only [AddMonoidHom.zero_apply]
      symm
      apply Finset.sum_eq_zero
      intro ij hij
      have hsum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
      by_cases hi : ij.1 ≤ m
      · have hj : n < ij.2 := by omega
        rw [hFlt hj]
        simp
      · have hm : m < ij.1 := by omega
        rw [hFlt hm]
        simp
  have hρmk : ∀ (n : ℕ) (x : ↥(I ^ n)) (k : ℕ),
      ((DirectSum.toSemiring G honeG hmulG)
        (Ideal.AssociatedGraded.mk I n x)).coeff k =
        F n k (Submodule.Quotient.mk x) := by
    intro n x k
    rw [Ideal.AssociatedGraded.mk_apply, DirectSum.toSemiring_of, hGcoeff]
  have hcomm : ∀ b : B,
      (DirectSum.toSemiring G honeG hmulG) (algebraMap B I.AssociatedGraded b) =
        algebraMap B (Polynomial I.AssociatedGraded) b := by
    intro b
    have halg : algebraMap B I.AssociatedGraded b =
        Ideal.AssociatedGraded.mk I 0 ⟨b, I.mem_pow_zero b⟩ :=
      (Ideal.AssociatedGraded.mk_zero ⟨b, I.mem_pow_zero b⟩).symm
    rw [halg, Polynomial.ext_iff]
    intro k
    rw [hρmk 0 ⟨b, I.mem_pow_zero b⟩ k, Polynomial.algebraMap_apply,
      Polynomial.coeff_C]
    by_cases hk : k = 0
    · subst hk
      simp [hF00alg b]
    · have h0k : 0 < k := by omega
      rw [hFlt h0k]
      simp [hk]
  refine ⟨{ toRingHom := DirectSum.toSemiring G honeG hmulG, commutes' := hcomm }, ?_⟩
  intro n x k
  exact hρmk n x k

/-- One scaled `B`-valued step: translating a point of the normal cone by
`r * algebraMap B R (δ x)` in degree one, for a single `B`-valued derivation `δ`. -/
private theorem affineNormalConeTangentTranslationScaled
    {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A B] [Algebra A R] [Algebra B R] [IsScalarTower A B R]
    [Algebra.Smooth A B] (I : Ideal B) (c : I.AssociatedGraded →ₐ[B] R)
    (δ : Derivation A B B) (r : R) :
    ∃ c' : I.AssociatedGraded →ₐ[B] R,
      ∀ x : ↥(I ^ 1), c' (Ideal.AssociatedGraded.mk I 1 x) =
        c (Ideal.AssociatedGraded.mk I 1 x) + r * algebraMap B R (δ (x : B)) := by
  obtain ⟨Φ, hΦ⟩ := exists_algHom_powser_coeff_zero_one_of_smooth δ
  have h0 : ∀ b : B, PowerSeries.coeff 0 (Φ b) = b := fun b => (hΦ b).1
  have h1 : ∀ b : B, PowerSeries.coeff 1 (Φ b) = δ b := fun b => (hΦ b).2
  have hex : ∀ n k : ℕ, ∃ f : I.GradedPiece n →+ I.AssociatedGraded,
      (∀ (hk : k ≤ n) (x : ↥(I ^ n)), f (Submodule.Quotient.mk x) =
        Ideal.AssociatedGraded.mk I (n - k)
          ⟨PowerSeries.coeff k (Φ (x : B)),
            powerSeries_coeff_mem_ideal_pow_sub I Φ h0 n k x.property⟩) ∧
      (n < k → f = 0) := by
    intro n k
    by_cases hk : k ≤ n
    · obtain ⟨f, hf⟩ := powerSeries_coeff_descent I Φ h0 n k hk
      exact ⟨f, fun _ x => hf x, fun hlt => absurd hk (not_le.mpr hlt)⟩
    · exact ⟨0, fun hk' _ => absurd hk' hk, fun _ => rfl⟩
  choose F hFprop using hex
  have hF : ∀ {n k : ℕ} (hk : k ≤ n) (x : ↥(I ^ n)),
      F n k (Submodule.Quotient.mk x) =
        Ideal.AssociatedGraded.mk I (n - k)
          ⟨PowerSeries.coeff k (Φ (x : B)),
            powerSeries_coeff_mem_ideal_pow_sub I Φ h0 n k x.property⟩ :=
    fun hk x => (hFprop _ _).1 hk x
  have hFlt : ∀ {n k : ℕ}, n < k → F n k = 0 := fun hlt => (hFprop _ _).2 hlt
  obtain ⟨ρ, hρ⟩ := powerSeries_coeff_descent_algHom I Φ h0 F hF hFlt
  refine ⟨(Polynomial.eval₂AlgHom c r (fun a => Commute.all (c a) r)).comp ρ, fun x => ?_⟩
  have hF0 : F 1 0 (Submodule.Quotient.mk x) = Ideal.AssociatedGraded.mk I 1 x := by
    rw [hF (by norm_num) x]
    have hsub : (⟨PowerSeries.coeff 0 (Φ (x : B)),
        powerSeries_coeff_mem_ideal_pow_sub I Φ h0 1 0 x.property⟩ : ↥(I ^ (1 - 0))) =
        ⟨(x : B), x.property⟩ := Subtype.ext (h0 (x : B))
    rw [hsub]
  have hF1 : F 1 1 (Submodule.Quotient.mk x) =
      algebraMap B I.AssociatedGraded (δ (x : B)) := by
    rw [hF (le_refl 1) x]
    have hmem : δ (x : B) ∈ I ^ (1 - 1) := by
      have hmem0 := powerSeries_coeff_mem_ideal_pow_sub I Φ h0 1 1 x.property
      rwa [h1 (x : B)] at hmem0
    have hsub : (⟨PowerSeries.coeff 1 (Φ (x : B)),
        powerSeries_coeff_mem_ideal_pow_sub I Φ h0 1 1 x.property⟩ : ↥(I ^ (1 - 1))) =
        ⟨δ (x : B), hmem⟩ := Subtype.ext (h1 (x : B))
    rw [hsub]
    exact Ideal.AssociatedGraded.mk_zero _
  have hpoly : ρ (Ideal.AssociatedGraded.mk I 1 x) =
      Polynomial.C (Ideal.AssociatedGraded.mk I 1 x) +
        Polynomial.C (algebraMap B I.AssociatedGraded (δ (x : B))) * Polynomial.X := by
    rw [Polynomial.ext_iff]
    intro k
    rw [hρ 1 x k]
    by_cases hk0 : k = 0
    · subst hk0
      rw [hF0]
      simp
    · by_cases hk1 : k = 1
      · subst hk1
        rw [hF1]
        simp
      · have hlt : 1 < k := by omega
        rw [hFlt hlt]
        simp only [AddMonoidHom.zero_apply, Polynomial.coeff_add, Polynomial.coeff_C,
          Polynomial.coeff_C_mul_X, hk0, hk1, if_false, add_zero]
  rw [AlgHom.comp_apply, hpoly, Polynomial.eval₂AlgHom_apply]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X, AlgHom.coe_toRingHom]
  rw [c.commutes (δ (x : B)), mul_comm]

/-- Translation by a relative tangent vector on the normal cone of a closed subscheme
of a smooth affine scheme. The degree-one formula characterizes the translated point. -/
@[blueprint "affine_normal_cone_tangent_translation"]
theorem affineNormalConeTangentTranslation
    {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A B] [Algebra A R] [Algebra B R] [IsScalarTower A B R]
    [Algebra.Smooth A B] (I : Ideal B) (c : I.AssociatedGraded →ₐ[B] R)
    (D : Derivation A B R) :
    ∃! c' : I.AssociatedGraded →ₐ[B] R,
      ∀ x : ↥(I ^ 1), c' (Ideal.AssociatedGraded.mk I 1 x) =
        c (Ideal.AssociatedGraded.mk I 1 x) + D (x : B) := by
  obtain ⟨n, δseq, rseq, hD⟩ := derivation_eq_sum_bvalued_of_smooth D
  have hexist : ∀ s : Finset (Fin n), ∃ c' : I.AssociatedGraded →ₐ[B] R,
      ∀ x : ↥(I ^ 1), c' (Ideal.AssociatedGraded.mk I 1 x) =
        c (Ideal.AssociatedGraded.mk I 1 x) +
          ∑ i ∈ s, rseq i * algebraMap B R (δseq i (x : B)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨c, fun x => ?_⟩
        simp
    | insert a s ha ih =>
        obtain ⟨c₁, hc₁⟩ := ih
        obtain ⟨c₂, hc₂⟩ := affineNormalConeTangentTranslationScaled I c₁ (δseq a) (rseq a)
        refine ⟨c₂, fun x => ?_⟩
        rw [hc₂ x, hc₁ x, Finset.sum_insert ha]
        ring
  obtain ⟨c', hc'⟩ := hexist Finset.univ
  have hex : ∀ x : ↥(I ^ 1), c' (Ideal.AssociatedGraded.mk I 1 x) =
      c (Ideal.AssociatedGraded.mk I 1 x) + D (x : B) := by
    intro x
    rw [hc' x, hD (x : B)]
  refine ⟨c', hex, fun y hy => ?_⟩
  have h0 : ∀ x : ↥(I ^ 0), y.toRingHom (Ideal.AssociatedGraded.mk I 0 x) =
      c'.toRingHom (Ideal.AssociatedGraded.mk I 0 x) := by
    intro x
    rw [Ideal.AssociatedGraded.mk_zero x]
    exact (y.commutes (x : B)).trans (c'.commutes (x : B)).symm
  have h1 : ∀ x : ↥(I ^ 1), y.toRingHom (Ideal.AssociatedGraded.mk I 1 x) =
      c'.toRingHom (Ideal.AssociatedGraded.mk I 1 x) := by
    intro x
    show y (Ideal.AssociatedGraded.mk I 1 x) = c' (Ideal.AssociatedGraded.mk I 1 x)
    rw [hy x, hex x]
  have hEq : y.toRingHom = c'.toRingHom :=
    HodgeAtoms.Stack.associatedGradedDegreeOneExt I h0 h1
  exact AlgHom.ext fun z => by
    have hz : y.toRingHom z = c'.toRingHom z := by rw [hEq]
    exact hz

end HodgeAtoms
