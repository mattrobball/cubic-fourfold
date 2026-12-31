module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.affine_local_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_ranks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_chart_cotangent_conormal_factor
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Data.List.GetD
import Mathlib.Tactic.LinearCombination
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.RingTheory.Kaehler.FormallyEtale
import TauCeti.RingTheory.Flat.Projective

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open scoped Pointwise

namespace HodgeAtoms

universe u

/-- Pushing a regular sequence forward along a ring isomorphism preserves regularity. -/
private lemma isRegular_map_ringEquiv {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) {rs : List A} (hrs : RingTheory.Sequence.IsRegular A rs) :
    RingTheory.Sequence.IsRegular B (rs.map e.toRingHom) := by
  let _ : Algebra A B := e.toRingHom.toAlgebra
  have hlin : B ≃ₗ[A] A :=
    { toFun := e.symm
      invFun := e
      left_inv := e.apply_symm_apply
      right_inv := e.symm_apply_apply
      map_add' := map_add e.symm
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, smul_eq_mul]
        change e.symm (e r * x) = r * e.symm x
        rw [map_mul, e.symm_apply_apply] }
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_linearEquiv A A hlin
  exact hrs.of_faithfullyFlat

/-- A regular sequence generating an ideal `I` of a commutative ring `R` yields a basis of the
conormal module `I / I²` over `R / I`, with no Noetherian hypothesis. -/
private lemma conormal_basis_of_regular {R : Type u} [CommRing R]
    (c : ℕ) (f : Fin c → R)
    (hreg : RingTheory.Sequence.IsRegular R (List.ofFn f)) :
    Nonempty (Module.Basis (Fin c) (R ⧸ Ideal.ofList (List.ofFn f))
      (Ideal.ofList (List.ofFn f)).Cotangent) := by
  classical
  let rs : List R := List.ofFn f
  let I : Ideal R := Ideal.ofList rs
  have hN : rs.length = c := by simp [rs]
  set s : ℕ → R := fun j => rs.getD j 0 with hs
  have hsucc : ∀ n, Ideal.span (s '' Set.Iio (n + 1)) =
      Ideal.span (s '' Set.Iio n) ⊔ Ideal.span {s n} := by
    intro n
    have hset : Set.Iio (n + 1) = insert n (Set.Iio n) := by
      ext i
      simp
    rw [hset, Set.image_insert_eq, Ideal.span_insert, sup_comm]
  have hsum_mem : ∀ n (a : ℕ → R),
      ∑ i ∈ Finset.range n, a i * s i ∈ Ideal.span (s '' Set.Iio n) := fun n a =>
    Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _
      (Ideal.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)
  have hcoeff : ∀ n {x : R}, x ∈ Ideal.span (s '' Set.Iio n) →
      ∃ a : ℕ → R, x = ∑ i ∈ Finset.range n, a i * s i := by
    intro n
    induction n with
    | zero =>
      intro x hx
      refine ⟨0, ?_⟩
      simpa using hx
    | succ n ih =>
      intro x hx
      rw [hsucc, Submodule.mem_sup] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      obtain ⟨a, rfl⟩ := ih hy
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hz
      refine ⟨Function.update a n d, ?_⟩
      rw [Finset.sum_range_succ, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]
  have htake : ∀ i, i ≤ c →
      Ideal.ofList (rs.take i) = Ideal.span (s '' Set.Iio i) := by
    intro i hi
    unfold Ideal.ofList
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio, List.mem_take_iff_getElem]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by omega, (List.getElem_eq_getD 0).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by omega, List.getElem_eq_getD 0⟩
  have hIJ : I = Ideal.span (s '' Set.Iio c) := by
    calc
      I = Ideal.ofList rs := rfl
      _ = Ideal.ofList (rs.take c) := by rw [← hN, List.take_length]
      _ = Ideal.span (s '' Set.Iio c) := htake c le_rfl
  have hreg' : ∀ i < c, ∀ x : R, s i * x ∈ Ideal.span (s '' Set.Iio i) →
      x ∈ Ideal.span (s '' Set.Iio i) := by
    intro i hi x hx
    have hr := hreg.toIsWeaklyRegular.regular_mod_prev i (by simpa [rs] using hi)
    have hsi : rs[i] = s i := List.getElem_eq_getD 0
    rw [htake i (Nat.le_of_lt hi), hsi] at hr
    have hJ : (Ideal.span (s '' Set.Iio i) • ⊤ : Submodule R R) =
        Ideal.span (s '' Set.Iio i) := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
    have h0 : (Submodule.Quotient.mk x :
        R ⧸ (Ideal.span (s '' Set.Iio i) • ⊤ : Submodule R R)) = 0 := by
      apply hr
      change s i • Submodule.Quotient.mk x = s i • 0
      rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hJ]
      exact hx
    rwa [Submodule.Quotient.mk_eq_zero, hJ] at h0
  have hquasi : ∀ n ≤ c, ∀ a : ℕ → R,
      ∑ i ∈ Finset.range n, a i * s i ∈ Ideal.span (s '' Set.Iio n) ^ 2 →
      ∀ i < n, a i ∈ Ideal.span (s '' Set.Iio n) := by
    intro n
    induction n with
    | zero => intro _ a _ i hi; exact absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
      intro hn a ha
      rw [hsucc] at ha ⊢
      have hle : (Ideal.span (s '' Set.Iio n) ⊔ Ideal.span {s n}) ^ 2 ≤
          Ideal.span (s '' Set.Iio n) ^ 2 ⊔
            Ideal.span {s n} * (Ideal.span (s '' Set.Iio n) ⊔ Ideal.span {s n}) := by
        rw [pow_two, pow_two, Ideal.sup_mul, Ideal.mul_sup]
        refine sup_le (sup_le le_sup_left ?_) le_sup_right
        rw [mul_comm]
        exact le_sup_of_le_right (Ideal.mul_mono_right le_sup_left)
      obtain ⟨k2, hk2, z, hz, hsum⟩ := Submodule.mem_sup.1 (hle ha)
      obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 hz
      rw [Finset.sum_range_succ] at hsum
      have hk2K : k2 ∈ Ideal.span (s '' Set.Iio n) := Ideal.pow_le_self two_ne_zero hk2
      have hmem : s n * (a n - y) ∈ Ideal.span (s '' Set.Iio n) := by
        have hEq : s n * (a n - y) = k2 - ∑ i ∈ Finset.range n, a i * s i := by
          linear_combination -hsum
        rw [hEq]
        exact Ideal.sub_mem _ hk2K (hsum_mem n a)
      have hk' : a n - y ∈ Ideal.span (s '' Set.Iio n) := hreg' n (by omega) _ hmem
      obtain ⟨d, hd⟩ := hcoeff n hk'
      have hsumK : ∑ i ∈ Finset.range n, (a i + s n * d i) * s i ∈
          Ideal.span (s '' Set.Iio n) ^ 2 := by
        have hEq : ∑ i ∈ Finset.range n, (a i + s n * d i) * s i = k2 := by
          simp only [add_mul, Finset.sum_add_distrib]
          rw [show ∑ i ∈ Finset.range n, s n * d i * s i =
              s n * ∑ i ∈ Finset.range n, d i * s i by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring]
          rw [← hd]
          linear_combination -hsum
        rw [hEq]
        exact hk2
      have hIH := ih (by omega) (fun i => a i + s n * d i) hsumK
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · have h1 : a i + s n * d i ∈
            Ideal.span (s '' Set.Iio n) ⊔ Ideal.span {s n} :=
          Ideal.mem_sup_left (hIH i hi)
        have h2 : s n * d i ∈ Ideal.span (s '' Set.Iio n) ⊔ Ideal.span {s n} :=
          Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
        simpa using Ideal.sub_mem _ h1 h2
      · rw [hi]
        have h1 : a n - y ∈ Ideal.span (s '' Set.Iio n) ⊔ Ideal.span {s n} :=
          Ideal.mem_sup_left hk'
        simpa using Ideal.add_mem _ h1 hy
  have hsI : ∀ j, j < c → s j ∈ I := fun j hj => by
    rw [hIJ]
    exact Ideal.subset_span ⟨j, hj, rfl⟩
  let g : Fin c → I.Cotangent := fun i => I.toCotangent ⟨s i, hsI i i.2⟩
  have hli : LinearIndependent (R ⧸ I) g := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin c → R,
        ∀ i, Ideal.Quotient.mk I (a₀ i) = a i :=
      ⟨fun i => (Ideal.Quotient.mk_surjective (a i)).choose,
        fun i => (Ideal.Quotient.mk_surjective (a i)).choose_spec⟩
    have ha' : I.toCotangent (∑ i, a₀ i • (⟨s i, hsI i i.2⟩ : I)) = 0 := by
      rw [map_sum, ← ha]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← ha₀ i, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
    rw [Ideal.toCotangent_eq_zero] at ha'
    simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] at ha'
    let a' : ℕ → R := fun j => if h : j < c then a₀ ⟨j, h⟩ else 0
    have hsum : ∑ i : Fin c, a₀ i * s i = ∑ j ∈ Finset.range c, a' j * s j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => a' j * s j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [a', i.2]
    rw [hsum, hIJ] at ha'
    have hai := hquasi c le_rfl a' ha' i i.2
    rw [← hIJ] at hai
    simp only [a', i.2, dite_true] at hai
    rw [← ha₀ i, Ideal.Quotient.eq_zero_iff_mem]
    exact hai
  have hsp : ⊤ ≤ Submodule.span (R ⧸ I) (Set.range g) := by
    rintro m -
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective m
    have hx2 : (x : R) ∈ Ideal.span (s '' Set.Iio c) := hIJ ▸ x.2
    obtain ⟨a, ha⟩ := hcoeff c hx2
    have hx : x = ∑ i : Fin c, a i • (⟨s i, hsI i i.2⟩ : I) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul]
      rw [ha, ← Fin.sum_univ_eq_sum_range (fun j => a j * s j)]
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, ← algebraMap_smul (R ⧸ I) (a i)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Module.Basis.mk hli hsp⟩

/-- If the kernel of an `Algebra.Extension R L` is generated by a regular sequence of length `c`,
then `ext.Cotangent` is `L`-linearly equivalent to `Fin c →₀ L`. -/
theorem extension_cotangent_equiv_finsupp_of_regular
    {R L : Type u} [CommRing R] [CommRing L] [Algebra R L]
    (ext : Algebra.Extension.{u} R L) (c : ℕ) (rs : List ext.Ring)
    (hrs : RingTheory.Sequence.IsRegular ext.Ring rs)
    (hker : ext.ker = Ideal.ofList rs) (hlen : rs.length = c) :
    Nonempty (ext.Cotangent ≃ₗ[L] (Fin c →₀ L)) := by
  let f : Fin c → ext.Ring := fun j => rs.get (j.cast hlen.symm)
  have hofFn : List.ofFn f = rs := by
    apply List.ext_getElem (by simp [hlen])
    intro i _ _
    simp [f]
  obtain ⟨bQ⟩ := conormal_basis_of_regular c f (hofFn.symm ▸ hrs)
  have hIeq : Ideal.ofList (List.ofFn f) = ext.ker := hofFn.symm ▸ hker.symm
  let eqQ : (ext.Ring ⧸ ext.ker) ≃+* L :=
    RingHom.quotientKerEquivOfSurjective ext.algebraMap_surjective
  have hbK : Nonempty (Module.Basis (Fin c) (ext.Ring ⧸ ext.ker) ext.ker.Cotangent) := by
    rw [← hIeq]
    exact ⟨bQ⟩
  obtain ⟨b⟩ := hbK
  let fKer : ext.Cotangent ≃ₗ[ext.Ring] ext.ker.Cotangent :=
    { __ := AddEquiv.refl _, map_smul' := Algebra.Extension.Cotangent.val_smul' }
  refine ⟨{
    toFun := fun z => (b.repr (fKer z)).mapRange eqQ (map_zero _)
    invFun := fun g => fKer.symm (b.repr.symm (g.mapRange eqQ.symm (map_zero _)))
    left_inv := fun z => by
      have h1 : ((b.repr (fKer z)).mapRange eqQ (map_zero _)).mapRange eqQ.symm (map_zero _) =
          b.repr (fKer z) := by
        ext j
        simp
      change fKer.symm (b.repr.symm (((b.repr (fKer z)).mapRange eqQ (map_zero _)).mapRange
        eqQ.symm (map_zero _))) = z
      rw [h1, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    right_inv := fun g => by
      ext j
      simp
    map_add' := fun z₁ z₂ => by
      rw [map_add, map_add, Finsupp.mapRange_add (fun x y => map_add eqQ x y)]
    map_smul' := fun l z => by
      obtain ⟨a, rfl⟩ := ext.algebraMap_surjective l
      have hsmul : fKer ((algebraMap ext.Ring L a) • z) =
          (Ideal.Quotient.mk ext.ker a) • (fKer z) := by
        rw [algebraMap_smul, map_smul, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
      change (b.repr (fKer ((algebraMap ext.Ring L a) • z))).mapRange eqQ (map_zero _) = _
      rw [hsmul, map_smul]
      ext j
      simp only [Finsupp.mapRange_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      change eqQ (Ideal.Quotient.mk ext.ker a * (b.repr (fKer z)) j) =
        algebraMap ext.Ring L a * eqQ ((b.repr (fKer z)) j)
      rw [map_mul]
      rfl }⟩

/-- Prepending `X - C b` to a regular sequence in `A` gives a regular sequence in `Polynomial A`. -/
private lemma isRegular_polynomial_X_sub_C_cons {A : Type u} [CommRing A]
    (b : A) (rs : List A) (hrs : RingTheory.Sequence.IsRegular A rs) :
    RingTheory.Sequence.IsRegular (Polynomial A)
      ((Polynomial.X - Polynomial.C b) :: rs.map Polynomial.C) := by
  rw [RingTheory.Sequence.isRegular_cons_iff']
  constructor
  · have hmon : (Polynomial.X - Polynomial.C b : Polynomial A).Monic :=
      Polynomial.monic_X_sub_C b
    intro p q hpq
    exact hmon.isRegular.left hpq
  · let ev : Polynomial A →+* A := Polynomial.evalRingHom b
    have hker : RingHom.ker ev = Ideal.span {Polynomial.X - Polynomial.C b} := by
      ext p
      rw [RingHom.mem_ker, Ideal.mem_span_singleton]
      change Polynomial.eval b p = 0 ↔ _
      exact Polynomial.dvd_iff_isRoot.symm
    have hev : Function.Surjective ev := fun a => ⟨Polynomial.C a, by simp [ev]⟩
    let e : (Polynomial A ⧸ Ideal.span {Polynomial.X - Polynomial.C b}) ≃+* A :=
      (Ideal.quotEquivOfEq hker.symm).trans
        (RingHom.quotientKerEquivOfSurjective hev)
    have he_mk : ∀ p : Polynomial A, e (Ideal.Quotient.mk _ p) = Polynomial.eval b p := fun p => by
      change (RingHom.quotientKerEquivOfSurjective hev)
        (Ideal.quotEquivOfEq hker.symm (Ideal.Quotient.mk _ p)) = ev p
      rw [Ideal.quotEquivOfEq_mk]
      exact RingHom.quotientKerEquivOfSurjective_apply_mk hev p
    have hsmulTop : ((Polynomial.X - Polynomial.C b) •
        (⊤ : Submodule (Polynomial A) (Polynomial A)) :
          Submodule (Polynomial A) (Polynomial A)) =
        Ideal.span {Polynomial.X - Polynomial.C b} := by
      ext p
      simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
        Ideal.mem_span_singleton, smul_eq_mul, dvd_iff_exists_eq_mul_right, eq_comm]
    let qEquiv0 : QuotSMulTop (Polynomial.X - Polynomial.C b) (Polynomial A) ≃ₗ[Polynomial A]
        (Polynomial A ⧸ Ideal.span {Polynomial.X - Polynomial.C b}) :=
      Submodule.quotEquivOfEq _ _ hsmulTop
    let qEquiv : QuotSMulTop (Polynomial.X - Polynomial.C b) (Polynomial A) ≃ₗ[
        Polynomial A ⧸ Ideal.span {Polynomial.X - Polynomial.C b}]
        (Polynomial A ⧸ Ideal.span {Polynomial.X - Polynomial.C b}) :=
      { qEquiv0.toAddEquiv with
        map_smul' := fun r x => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
          change qEquiv0 (a • x) = a • qEquiv0 x
          exact qEquiv0.map_smul a x }
    have hmap : ((rs.map Polynomial.C).map
        (Ideal.Quotient.mk (Ideal.span {Polynomial.X - Polynomial.C b}))) =
        rs.map e.symm.toRingHom := by
      rw [List.map_map]
      refine List.map_congr_left fun a _ => ?_
      apply e.injective
      change e (Ideal.Quotient.mk _ (Polynomial.C a)) = e (e.symm a)
      rw [he_mk, Polynomial.eval_C, e.apply_symm_apply]
    rw [hmap]
    have hreg_Q : RingTheory.Sequence.IsRegular
        (Polynomial A ⧸ Ideal.span {Polynomial.X - Polynomial.C b})
        (rs.map e.symm.toRingHom) := isRegular_map_ringEquiv e.symm hrs
    exact (qEquiv.symm.isRegular_congr _).mp hreg_Q

/-- Prepending `X j - C (b j)` to a regular sequence `rs` in `A` gives a regular sequence in
`MvPolynomial (Fin n) A`. -/
private lemma isRegular_mvPolynomial_X_sub_C_append {A : Type u} [CommRing A]
    (n : ℕ) (b : Fin n → A) (rs : List A) (hrs : RingTheory.Sequence.IsRegular A rs) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) A)
      ((List.ofFn fun j : Fin n => MvPolynomial.X j - MvPolynomial.C (b j)) ++
        rs.map MvPolynomial.C) := by
  induction n with
  | zero =>
    let e : A ≃+* MvPolynomial (Fin 0) A := (MvPolynomial.isEmptyRingEquiv A (Fin 0)).symm
    have hmap : ((List.ofFn fun j : Fin 0 => MvPolynomial.X j - MvPolynomial.C (b j)) ++
        rs.map MvPolynomial.C) = rs.map e.toRingHom := by
      simp only [List.ofFn_zero, List.nil_append]
      refine List.map_congr_left fun a _ => ?_
      rfl
    rw [hmap]
    exact isRegular_map_ringEquiv e hrs
  | succ n ih =>
    have htail := ih (fun j => b j.succ)
    have hpoly := isRegular_polynomial_X_sub_C_cons (MvPolynomial.C (b 0)) _ htail
    let e : Polynomial (MvPolynomial (Fin n) A) ≃+* MvPolynomial (Fin (n + 1)) A :=
      (MvPolynomial.finSuccEquiv A n).symm.toRingEquiv
    have hmapped := isRegular_map_ringEquiv e hpoly
    have heq : (((Polynomial.X - Polynomial.C (MvPolynomial.C (b 0))) ::
        ((List.ofFn fun j : Fin n => MvPolynomial.X j - MvPolynomial.C (b j.succ)) ++
          rs.map MvPolynomial.C).map Polynomial.C).map e.toRingHom) =
        (List.ofFn fun j : Fin (n + 1) => MvPolynomial.X j - MvPolynomial.C (b j)) ++
          rs.map MvPolynomial.C := by
      rw [List.map_cons, List.ofFn_succ, List.cons_append]
      congr 1
      · apply (MvPolynomial.finSuccEquiv A n).injective
        change (MvPolynomial.finSuccEquiv A n) ((MvPolynomial.finSuccEquiv A n).symm
            (Polynomial.X - Polynomial.C (MvPolynomial.C (b 0)))) =
          (MvPolynomial.finSuccEquiv A n) (MvPolynomial.X 0 - MvPolynomial.C (b 0))
        rw [AlgEquiv.apply_symm_apply, map_sub, MvPolynomial.finSuccEquiv_X_zero]
        congr 1
        exact ((MvPolynomial.finSuccEquiv A n).commutes (b 0)).symm
      · rw [List.map_append, List.map_append, List.map_map, List.map_map, List.map_ofFn]
        congr 1
        · refine congrArg List.ofFn (funext fun j => ?_)
          apply (MvPolynomial.finSuccEquiv A n).injective
          change (MvPolynomial.finSuccEquiv A n) ((MvPolynomial.finSuccEquiv A n).symm
              (Polynomial.C (MvPolynomial.X j - MvPolynomial.C (b j.succ)))) =
            (MvPolynomial.finSuccEquiv A n) (MvPolynomial.X j.succ - MvPolynomial.C (b j.succ))
          rw [AlgEquiv.apply_symm_apply, map_sub, map_sub, MvPolynomial.finSuccEquiv_X_succ]
          congr 1
          exact ((MvPolynomial.finSuccEquiv A n).commutes (b j.succ)).symm
        · rw [List.map_map]
          refine List.map_congr_left fun a _ => ?_
          apply (MvPolynomial.finSuccEquiv A n).injective
          change (MvPolynomial.finSuccEquiv A n) ((MvPolynomial.finSuccEquiv A n).symm
              (Polynomial.C (MvPolynomial.C a))) =
            (MvPolynomial.finSuccEquiv A n) (MvPolynomial.C a)
          rw [AlgEquiv.apply_symm_apply]
          exact ((MvPolynomial.finSuccEquiv A n).commutes a).symm
    rwa [heq] at hmapped

/-- The kernel of evaluating `MvPolynomial (Fin n) P₂` at `b` followed by `v : P₂ →+* L` is
generated by `X j - C (b j)` together with generators of `ker v`. -/
private lemma ker_comp_aeval_mvPolynomial {P₂ L : Type u} [CommRing P₂] [CommRing L]
    (n : ℕ) (b : Fin n → P₂) (v : P₂ →+* L) (rs : List P₂)
    (hker : RingHom.ker v = Ideal.ofList rs) :
    RingHom.ker (v.comp (MvPolynomial.aeval (R := P₂) b).toRingHom) =
      Ideal.ofList ((List.ofFn fun j : Fin n => MvPolynomial.X j - MvPolynomial.C (b j)) ++
        rs.map MvPolynomial.C) := by
  let Lgen : List (MvPolynomial (Fin n) P₂) :=
    (List.ofFn fun j : Fin n => MvPolynomial.X j - MvPolynomial.C (b j)) ++
      rs.map MvPolynomial.C
  let I : Ideal (MvPolynomial (Fin n) P₂) := Ideal.ofList Lgen
  have hXsub : ∀ j : Fin n, MvPolynomial.X j - MvPolynomial.C (b j) ∈ I := fun j => by
    apply Ideal.subset_span
    show (MvPolynomial.X j - MvPolynomial.C (b j)) ∈ Lgen
    exact List.mem_append_left _ ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩)
  have hCrs : ∀ r ∈ rs, MvPolynomial.C r ∈ I := fun r hr => by
    apply Ideal.subset_span
    show MvPolynomial.C r ∈ Lgen
    exact List.mem_append_right _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  have hCker : ∀ r ∈ RingHom.ker v, MvPolynomial.C r ∈ I := by
    intro r hr
    rw [hker] at hr
    have hle : Ideal.map MvPolynomial.C (Ideal.ofList rs) ≤ I := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.ofList] at ha
      refine Submodule.span_induction (fun x hx => ?_) ?_ ?_ ?_ ha
      · exact hCrs x hx
      · simp
      · intro x y _ _ hx hy; exact Ideal.add_mem _ hx hy
      · intro c x _ hx
        simpa [Ideal.mem_comap, map_mul] using Ideal.mul_mem_left _ (MvPolynomial.C c) hx
    exact hle (Ideal.mem_map_of_mem MvPolynomial.C hr)
  have hsub : ∀ p : MvPolynomial (Fin n) P₂,
      p - MvPolynomial.C (MvPolynomial.aeval b p) ∈ I := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp
    | add p q hp hq =>
      have : (p + q) - MvPolynomial.C (MvPolynomial.aeval b (p + q)) =
          (p - MvPolynomial.C (MvPolynomial.aeval b p)) +
            (q - MvPolynomial.C (MvPolynomial.aeval b q)) := by
        simp [map_add]; ring
      rw [this]
      exact Ideal.add_mem _ hp hq
    | mul_X p j hp =>
      have : p * MvPolynomial.X j - MvPolynomial.C (MvPolynomial.aeval b (p * MvPolynomial.X j)) =
          p * (MvPolynomial.X j - MvPolynomial.C (b j)) +
            MvPolynomial.C (b j) * (p - MvPolynomial.C (MvPolynomial.aeval b p)) := by
        simp [map_mul, MvPolynomial.aeval_X]; ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ p (hXsub j))
        (Ideal.mul_mem_left _ (MvPolynomial.C (b j)) hp)
  apply le_antisymm
  · intro p hp
    have hmem : MvPolynomial.C (MvPolynomial.aeval b p) ∈ I := hCker _ hp
    have h1 := Ideal.add_mem _ (hsub p) hmem
    have h2 : (p - MvPolynomial.C (MvPolynomial.aeval b p)) +
        MvPolynomial.C (MvPolynomial.aeval b p) = p := sub_add_cancel _ _
    rw [h2] at h1
    exact h1
  · change Ideal.span {r | r ∈ Lgen} ≤ _
    rw [Ideal.span_le]
    intro p hp
    change p ∈ Lgen at hp
    rcases List.mem_append.1 hp with h1 | h2
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 h1
      simp [RingHom.mem_ker]
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h2
      have : r ∈ RingHom.ker v := hker ▸ Ideal.subset_span hr
      simpa [RingHom.mem_ker] using this

/-- Given a surjective ring hom `π : E →+* L` whose kernel is generated by a regular sequence of
length `c`, `Spec.map π` is a regular closed immersion whose conormal sheaf is globally free of
rank `c`. -/
private lemma regular_and_conormalRank_of_regular_seq
    {S : Scheme.{u}} {R E L : Type u} [CommRing R] [CommRing E] [CommRing L]
    [Algebra R E] [Algebra R L]
    (base : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion base]
    (π : E →ₐ[R] L) (hπ : Function.Surjective π)
    (c : ℕ) (rs : List E) (hrs : RingTheory.Sequence.IsRegular E rs)
    (hker : RingHom.ker π.toRingHom = Ideal.ofList rs) (hlen : rs.length = c) :
    ∃ hreg : IsRegularClosedImmersion (Spec.map (CommRingCat.ofHom π.toRingHom)),
      ∀ w : Spec (CommRingCat.of L), ∃ U : (Spec (CommRingCat.of L)).Opens, w ∈ U ∧
        Nonempty
          (SheafOfModules.free (R := (Spec (CommRingCat.of L)).ringCatSheaf.over U)
            (ULift.{u} (Fin c)) ≅
            ((@Scheme.Hom.conormal _ _ (Spec.map (CommRingCat.ofHom π.toRingHom))
              (@IsImmersion.instOfIsClosedImmersion _ _ _ hreg.1)).obj).over U) := by
  have hi : IsClosedImmersion (Spec.map (CommRingCat.ofHom π.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hπ
  let U₀ : (Spec (CommRingCat.of E)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let eE := Scheme.ΓSpecIso (CommRingCat.of E)
  let eL := Scheme.ΓSpecIso (CommRingCat.of L)
  have hkey : ∀ x, ((Spec.map (CommRingCat.ofHom π.toRingHom)).appTop.hom x = 0 ↔
      π (eE.hom.hom x) = 0) := by
    intro x
    have nat : eL.hom.hom ((Spec.map (CommRingCat.ofHom π.toRingHom)).appTop.hom x) =
        π (eE.hom.hom x) :=
      congr($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom π.toRingHom)).hom x)
    rw [← nat]
    have hinj : Function.Injective eL.hom.hom :=
      (ConcreteCategory.bijective_of_isIso eL.hom).1
    exact ⟨fun h => by rw [h, map_zero], fun h => hinj (by rw [h, map_zero])⟩
  let rs' : List Γ(Spec (CommRingCat.of E), U₀) := rs.map eE.inv.hom
  have hIdeal : Ideal.ofList rs' = (Spec.map (CommRingCat.ofHom π.toRingHom)).ker.ideal U₀ := by
    rw [Scheme.Hom.ker_apply]
    ext x
    rw [RingHom.mem_ker]
    change _ ↔ (Spec.map (CommRingCat.ofHom π.toRingHom)).appTop.hom x = 0
    rw [hkey]
    have hmap : Ideal.ofList rs' = Ideal.map eE.inv.hom (Ideal.ofList rs) := by
      simp only [Ideal.ofList, Ideal.map_span, rs']
      congr 1
      ext y
      simp
    rw [hmap, ← hker]
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
        (ConcreteCategory.bijective_of_isIso eE.inv).2).mp hx
      have hEE : eE.hom.hom (eE.inv.hom y) = y := by simp [eE]
      rw [hEE]
      exact hy
    · intro hx
      refine (Ideal.mem_map_iff_of_surjective _
        (ConcreteCategory.bijective_of_isIso eE.inv).2).mpr ⟨eE.hom.hom x, hx, ?_⟩
      simp [eE]
  have hrs' : RingTheory.Sequence.IsRegular Γ(Spec (CommRingCat.of E), U₀) rs' :=
    isRegular_map_ringEquiv eE.symm.commRingCatIsoToRingEquiv hrs
  have hreg : IsRegularClosedImmersion (Spec.map (CommRingCat.ofHom π.toRingHom)) :=
    ⟨hi, fun _ => ⟨U₀, trivial, rs', hrs', hIdeal⟩⟩
  refine ⟨hreg, fun w => ⟨⊤, trivial, ?_⟩⟩
  let ext : Algebra.Extension.{u} R L := Algebra.Extension.ofSurjective π hπ
  obtain ⟨eCot⟩ := extension_cotangent_equiv_finsupp_of_regular ext c rs hrs hker hlen
  let eUlift : (ULift.{u} (Fin c) →₀ L) ≃ₗ[L] (Fin c →₀ L) :=
    Finsupp.domLCongr Equiv.ulift
  let eModFree : ModuleCat.of L (ULift.{u} (Fin c) →₀ L) ≅ ModuleCat.of L ext.Cotangent :=
    (eUlift.trans eCot.symm).toModuleIso
  let idE : Spec (CommRingCat.of ext.Ring) ⟶ Spec (CommRingCat.of E) :=
    𝟙 (Spec (CommRingCat.of E))
  have : IsIso idE := CategoryTheory.IsIso.id _
  have : IsOpenImmersion idE := IsOpenImmersion.of_isIso idE
  have hCon := HodgeAtoms.affineChartCotangentConormalFactor
    (R := R) (B := L) (S := S) (W := Spec (CommRingCat.of L)) (P := Spec (CommRingCat.of E))
    (i := Spec.map (CommRingCat.ofHom π.toRingHom))
    (Spec.map (CommRingCat.ofHom (algebraMap R E)) ≫ base) base ext
    idE (𝟙 (Spec (CommRingCat.of L)))
    (Category.id_comp _) (IsPullback.of_id_fst)
  obtain ⟨_, e₁, _, _⟩ := hCon
  let M : (Spec (CommRingCat.of L)).Modules :=
    (@Scheme.Hom.conormal _ _ (Spec.map (CommRingCat.ofHom π.toRingHom))
      (@IsImmersion.instOfIsClosedImmersion _ _ _ hreg.1)).obj
  let isoGlobal : M ≅ SheafOfModules.free (R := (Spec (CommRingCat.of L)).ringCatSheaf)
      (ULift.{u} (Fin c)) :=
    ((Scheme.Modules.pullbackId (Spec (CommRingCat.of L))).app M).symm ≪≫
      e₁ ≪≫
      (tilde.functor (CommRingCat.of L)).mapIso eModFree.symm ≪≫
      tildeFinsupp (R := CommRingCat.of L) (ULift.{u} (Fin c))
  let isoRestrict : M.restrict (⊤ : (Spec (CommRingCat.of L)).Opens).ι ≅
      SheafOfModules.free (ULift.{u} (Fin c)) :=
    (Scheme.Modules.restrictFunctorIsoPullback (⊤ : (Spec (CommRingCat.of L)).Opens).ι).app M ≪≫
      (Scheme.Modules.pullback (⊤ : (Spec (CommRingCat.of L)).Opens).ι).mapIso isoGlobal ≪≫
      SheafOfModules.pullbackObjFreeIso
        ((⊤ : (Spec (CommRingCat.of L)).Opens).ι.toRingCatSheafHom) (ULift.{u} (Fin c))
  exact ⟨(Scheme.Modules.overIsoFreeOfRestrictIsoFree M ⊤ isoRestrict).symm⟩

/-- Given a standard smooth `R`-algebra `P₁` of relative dimension `d₁` mapping to `L`, and a
smooth `R`-algebra `P₂` of relative dimension `d₂` surjecting onto `L` with kernel generated by a
regular sequence of length `d₂ - 1`, there exists a common smooth `LCICurveChart` and affine
presentation `T` over `base` with target `L` admitting lifts from both `P₁` and `P₂`. -/
theorem exists_commonSmoothRefinement
    {S C : Scheme.{u}} {f : C ⟶ S}
    {R P₁ P₂ L : Type u} [CommRing R] [CommRing P₁] [CommRing P₂] [CommRing L]
    [Algebra R P₁] [Algebra R P₂] [Algebra R L]
    [Algebra.Smooth R P₂]
    (d₁ d₂ : ℕ) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    [Algebra.IsStandardSmoothOfRelativeDimension d₁ R P₁]
    [SmoothOfRelativeDimension d₂ (Spec.map (CommRingCat.ofHom (algebraMap R P₂)))]
    (base : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion base]
    (eL : Spec (CommRingCat.of L) ⟶ C) [Etale eL]
    (heL : Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ base = eL ≫ f)
    (u : P₁ →ₐ[R] L)
    (v : P₂ →ₐ[R] L) (hv : Function.Surjective v)
    (rs : List P₂) (hrs : RingTheory.Sequence.IsRegular P₂ rs)
    (hker : RingHom.ker v.toRingHom = Ideal.ofList rs)
    (hlen : rs.length = d₂ - 1) :
    ∃ (D : LCICurveChart f) (T : AffineLCIChartPresentation D (B := L) base)
      (eW : D.W ≅ Spec (CommRingCat.of L))
      (lift₁ : P₁ →ₐ[R] T.extension.Ring) (lift₂ : P₂ →ₐ[R] T.extension.Ring),
      eW.hom ≫ eL = D.e ∧
      T.source ≫ eW.hom = 𝟙 (Spec (CommRingCat.of L)) ∧
      (∀ x, algebraMap T.extension.Ring L (lift₁ x) = u x) ∧
      (∀ y, algebraMap T.extension.Ring L (lift₂ y) = v y) := by
  classical
  have hNontrivL : Nontrivial L := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have htop : Ideal.ofList rs = ⊤ := by
      rw [← hker, Ideal.eq_top_iff_one, RingHom.mem_ker]
      exact Subsingleton.elim _ _
    have hsmul : Ideal.ofList rs • (⊤ : Submodule P₂ P₂) = ⊤ := by
      rw [htop, Ideal.smul_eq_mul, Ideal.mul_top]
    exact hrs.2 hsmul.symm
  -- Step 1: Etale coordinates `M = R[X_1, ..., X_{d₁}] → P₁` from `IsStandardSmoothOfRelativeDimension`.
  obtain ⟨ι, σ, hfinσ, hfinι, Psub, hdim⟩ :=
    (inferInstance : Algebra.IsStandardSmoothOfRelativeDimension d₁ R P₁).out
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype σ := Fintype.ofFinite σ
  have hcard : Fintype.card ((Set.range Psub.map)ᶜ : Set ι) = d₁ := by
    rw [Fintype.card_compl_set, Set.card_range_of_injective Psub.map_inj]
    simpa [Algebra.Presentation.dimension, Nat.card_eq_fintype_card] using hdim
  let eκ : Fin d₁ ≃ ((Set.range Psub.map)ᶜ : Set ι) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let a : Fin d₁ → P₁ := fun j => Psub.val (eκ j).1
  have : Algebra.Smooth R P₁ := by
    have : Algebra.IsStandardSmooth R P₁ :=
      Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d₁
    infer_instance
  let bK : Module.Basis (Fin d₁) P₁ Ω[P₁⁄R] := Psub.basisKaehler.reindex eκ.symm
  have hbK : ∀ j, bK j = KaehlerDifferential.D R P₁ (a j) := fun j => by
    simp [bK, a]
  have hetM : (MvPolynomial.aeval (R := R) a).toRingHom.Etale :=
    TauCeti.etale_aeval_of_basis a bK hbK
  -- Step 2: Lift `u (a j) ∈ L` to `b j ∈ P₂` via `v : P₂ ↠ L`, and form the regular sequence in
  -- `Q := MvPolynomial (Fin d₁) P₂`.
  choose b hb using fun j : Fin d₁ => hv (u (a j))
  let M := MvPolynomial (Fin d₁) R
  let Q := MvPolynomial (Fin d₁) P₂
  let seqPoly : List Q :=
    (List.ofFn fun j : Fin d₁ => MvPolynomial.X j - MvPolynomial.C (b j)) ++
      rs.map MvPolynomial.C
  have hregPoly : RingTheory.Sequence.IsRegular Q seqPoly :=
    isRegular_mvPolynomial_X_sub_C_append d₁ b rs hrs
  -- Step 3: Base change `M → P₁` (étale) to `Q → P₁ ⊗[R] P₂` (étale).
  let _ : Algebra M P₁ := (MvPolynomial.aeval (R := R) a).toRingHom.toAlgebra
  have : IsScalarTower R M P₁ :=
    IsScalarTower.of_algebraMap_eq fun r => by
      change algebraMap R P₁ r = (MvPolynomial.aeval a) (MvPolynomial.C r)
      simp
  have : Algebra.Etale M P₁ := RingHom.etale_algebraMap.mp hetM
  let _ : Algebra M Q := (MvPolynomial.map (algebraMap R P₂)).toAlgebra
  have : IsScalarTower R M Q :=
    IsScalarTower.of_algebraMap_eq fun r => by
      change MvPolynomial.C (algebraMap R P₂ r) = MvPolynomial.map (algebraMap R P₂) (MvPolynomial.C r)
      simp
  let ψRing : Q →+* P₁ ⊗[R] P₂ :=
    MvPolynomial.eval₂Hom
      (Algebra.TensorProduct.includeRight (R := R) (A := P₁) (B := P₂)).toRingHom
      (fun j => a j ⊗ₜ[R] (1 : P₂))
  let ψ' : Q →ₐ[R] P₁ ⊗[R] P₂ :=
    { toRingHom := ψRing
      commutes' := fun r => by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (algebraMap R P₂ r)) =
          algebraMap R (P₁ ⊗[R] P₂) r
        rw [MvPolynomial.eval₂Hom_C]
        change (1 : P₁) ⊗ₜ[R] (algebraMap R P₂ r) = (algebraMap R P₁ r) ⊗ₜ[R] (1 : P₂)
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          Algebra.algebraMap_eq_smul_one] }
  have hψ'_C : ∀ y : P₂, ψ' (MvPolynomial.C y) = (1 : P₁) ⊗ₜ[R] y := fun y => by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C y) = (1 : P₁) ⊗ₜ[R] y
    rw [MvPolynomial.eval₂Hom_C]
    rfl
  have hψ'_X : ∀ j : Fin d₁, ψ' (MvPolynomial.X j) = a j ⊗ₜ[R] (1 : P₂) := fun j => by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X j) = a j ⊗ₜ[R] (1 : P₂)
    rw [MvPolynomial.eval₂Hom_X']
  let _ : Algebra Q (P₁ ⊗[R] P₂) := ψ'.toRingHom.toAlgebra
  have : IsScalarTower R Q (P₁ ⊗[R] P₂) :=
    IsScalarTower.of_algebraMap_eq fun r => (ψ'.commutes r).symm
  have hψ'_map : ∀ m : M, (MvPolynomial.aeval a m) ⊗ₜ[R] (1 : P₂) =
      ψ' (MvPolynomial.map (algebraMap R P₂) m) := fun m => by
    induction m using MvPolynomial.induction_on with
    | C r =>
      simp only [MvPolynomial.aeval_C, MvPolynomial.map_C, hψ'_C]
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
    | add p q hp hq =>
      simp only [map_add, TensorProduct.add_tmul, hp, hq]
    | mul_X p j hp =>
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, hψ'_X, ← hp,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have : IsScalarTower M Q (P₁ ⊗[R] P₂) := by
    refine IsScalarTower.mk fun m q x => ?_
    change ψ' (MvPolynomial.map (algebraMap R P₂) m * q) * x = m • (ψ' q * x)
    rw [map_mul, ← hψ'_map m, mul_assoc]
    induction (ψ' q * x) using TensorProduct.inductionOn with
    | tmul p₁ p₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      change (algebraMap M P₁ m * p₁) ⊗ₜ[R] p₂ = (m • p₁) ⊗ₜ[R] p₂
      rw [Algebra.smul_def]
    | add y₁ y₂ h₁ h₂ =>
      rw [mul_add, smul_add, h₁, h₂]
  have hψ'_etale : Algebra.Etale Q (P₁ ⊗[R] P₂) := by
    let inclP₁ : P₁ →ₐ[M] (P₁ ⊗[R] P₂) :=
      { Algebra.TensorProduct.includeLeft (R := R) (A := P₁) (B := P₂) with
        commutes' := fun _ => rfl }
    let toF_R : Q ⊗[M] P₁ →ₐ[M] (P₁ ⊗[R] P₂) :=
      Algebra.TensorProduct.lift (IsScalarTower.toAlgHom M Q (P₁ ⊗[R] P₂)) inclP₁
        (fun _ _ => Commute.all _ _)
    let cHom : P₂ →ₐ[R] Q :=
      { toRingHom := MvPolynomial.C
        commutes' := fun _ => rfl }
    let inclRightR : P₁ →ₐ[R] Q ⊗[M] P₁ :=
      { toRingHom := (Algebra.TensorProduct.includeRight (R := M) (A := Q) (B := P₁)).toRingHom
        commutes' := fun r => by
          change (1 : Q) ⊗ₜ[M] (algebraMap R P₁ r) =
            (algebraMap R Q r) ⊗ₜ[M] (1 : P₁)
          rw [IsScalarTower.algebraMap_apply R M P₁, IsScalarTower.algebraMap_apply R M Q,
            Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            ← Algebra.algebraMap_eq_smul_one] }
    let inclLeftR : Q →ₐ[R] Q ⊗[M] P₁ :=
      { toRingHom := (Algebra.TensorProduct.includeLeft (R := M) (S := M) (A := Q) (B := P₁)).toRingHom
        commutes' := fun r => rfl }
    let invF_R : P₁ ⊗[R] P₂ →ₐ[R] Q ⊗[M] P₁ :=
      Algebra.TensorProduct.lift inclRightR (inclLeftR.comp cHom)
        (fun _ _ => Commute.all _ _)
    have hinv_ψ' : ∀ q : Q, invF_R (ψ' q) = q ⊗ₜ[M] (1 : P₁) := fun q => by
      induction q using MvPolynomial.induction_on with
      | C y =>
        rw [hψ'_C]
        simp [invF_R, inclLeftR, cHom]
        rfl
      | add p q hp hq =>
        simp only [map_add, hp, hq, TensorProduct.add_tmul]
      | mul_X p j hp =>
        simp only [map_mul, hψ'_X, hp]
        have hX : invF_R (a j ⊗ₜ[R] (1 : P₂)) = MvPolynomial.X j ⊗ₜ[M] (1 : P₁) := by
          simp only [invF_R, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
          change (1 : Q) ⊗ₜ[M] (a j) = MvPolynomial.X j ⊗ₜ[M] (1 : P₁)
          have ha : a j = algebraMap M P₁ (MvPolynomial.X j) := by
            change a j = MvPolynomial.aeval a (MvPolynomial.X j)
            simp
          rw [ha, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            ← Algebra.algebraMap_eq_smul_one]
          change MvPolynomial.map (algebraMap R P₂) (MvPolynomial.X j) ⊗ₜ[M] (1 : P₁) = _
          simp
        rw [hX, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    let eQP : Q ⊗[M] P₁ ≃ₐ[Q] (P₁ ⊗[R] P₂) :=
      AlgEquiv.ofAlgHom
        { toRingHom := toF_R.toRingHom
          commutes' := fun q => by
            change toF_R (q ⊗ₜ[M] 1) = algebraMap Q (P₁ ⊗[R] P₂) q
            simp [toF_R] }
        { toRingHom := invF_R.toRingHom
          commutes' := hinv_ψ' }
        (by
          ext z
          induction z using TensorProduct.inductionOn with
          | tmul p₁ p₂ =>
            change toF_R (invF_R (p₁ ⊗ₜ[R] p₂)) = p₁ ⊗ₜ[R] p₂
            simp only [invF_R, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply]
            change toF_R (((1 : Q) ⊗ₜ[M] p₁) * ((MvPolynomial.C p₂) ⊗ₜ[M] (1 : P₁))) = p₁ ⊗ₜ[R] p₂
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
            change ψ' (MvPolynomial.C p₂) * (p₁ ⊗ₜ[R] (1 : P₂)) = p₁ ⊗ₜ[R] p₂
            rw [hψ'_C, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
          | add x y hx hy =>
            simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at hx hy ⊢
            rw [hx, hy])
        (by
          apply Algebra.TensorProduct.ext'
          intro q p₁
          change invF_R (toF_R (q ⊗ₜ[M] p₁)) = q ⊗ₜ[M] p₁
          simp only [toF_R, Algebra.TensorProduct.lift_tmul, IsScalarTower.toAlgHom_apply, map_mul]
          have hp1 : invF_R (inclP₁ p₁) = (1 : Q) ⊗ₜ[M] p₁ := by
            change invF_R (p₁ ⊗ₜ[R] (1 : P₂)) = (1 : Q) ⊗ₜ[M] p₁
            simp [invF_R, inclRightR]
          change invF_R (ψ' q) * invF_R (inclP₁ p₁) = q ⊗ₜ[M] p₁
          rw [hinv_ψ', hp1, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
    exact Algebra.Etale.of_equiv eQP
  -- Step 4: Quotient `P₁ ⊗[R] P₂` by `J := Ideal.map ψ' (Ideal.ofList seqPoly)` and split off `L`.
  let μ : P₁ ⊗[R] P₂ →ₐ[R] L :=
    Algebra.TensorProduct.lift u v (fun _ _ => Commute.all _ _)
  have hμ_surj : Function.Surjective μ := fun l => by
    obtain ⟨y, rfl⟩ := hv l
    exact ⟨1 ⊗ₜ[R] y, by simp [μ]⟩
  have hμ_comp_ψ' : μ.toRingHom.comp ψ'.toRingHom =
      v.toRingHom.comp (MvPolynomial.aeval (R := P₂) b).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro y
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        hψ'_C, MvPolynomial.aeval_C]
      simp [μ]
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        hψ'_X, MvPolynomial.aeval_X]
      simp [μ, hb j]
  let I_Q : Ideal Q := Ideal.ofList seqPoly
  have hkerQ : RingHom.ker (v.toRingHom.comp (MvPolynomial.aeval (R := P₂) b).toRingHom) = I_Q :=
    ker_comp_aeval_mvPolynomial d₁ b v.toRingHom rs hker
  let J : Ideal (P₁ ⊗[R] P₂) := Ideal.map ψ'.toRingHom I_Q
  have hJ_le_ker : J ≤ RingHom.ker μ.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have hq' : q ∈ RingHom.ker (v.toRingHom.comp (MvPolynomial.aeval (R := P₂) b).toRingHom) :=
      hkerQ.symm ▸ hq
    rw [← hμ_comp_ψ'] at hq'
    exact hq'
  let Cring := (P₁ ⊗[R] P₂) ⧸ J
  let μbar : Cring →ₐ[R] L := Ideal.Quotient.liftₐ J μ (fun z hz => hJ_le_ker hz)
  have hμbar_surj : Function.Surjective μbar := fun l => by
    obtain ⟨z, rfl⟩ := hμ_surj l
    exact ⟨Ideal.Quotient.mk J z, rfl⟩
  let qToL : Q →+* L := v.toRingHom.comp (MvPolynomial.aeval (R := P₂) b).toRingHom
  have hqToL_surj : Function.Surjective qToL := fun l => by
    obtain ⟨y, rfl⟩ := hv l
    refine ⟨MvPolynomial.C y, ?_⟩
    change v (MvPolynomial.aeval b (MvPolynomial.C y)) = v y
    simp
  let _ : Algebra Q L := qToL.toAlgebra
  let lToC : L →+* Cring :=
    (Ideal.Quotient.lift I_Q ((Ideal.Quotient.mk J).comp ψ'.toRingHom) (fun q hq => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hq)).comp
        ((Ideal.quotEquivOfEq hkerQ).toRingHom.comp
          (RingHom.quotientKerEquivOfSurjective hqToL_surj).symm.toRingHom)
  have hlToC_q : ∀ q : Q, lToC (qToL q) = Ideal.Quotient.mk J (ψ' q) := fun q => by
    have h1 : (RingHom.quotientKerEquivOfSurjective hqToL_surj).symm (qToL q) =
        Ideal.Quotient.mk (RingHom.ker qToL) q := by
      apply (RingHom.quotientKerEquivOfSurjective hqToL_surj).injective
      rw [RingEquiv.apply_symm_apply]
      exact (RingHom.quotientKerEquivOfSurjective_apply_mk hqToL_surj q).symm
    dsimp only [lToC, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h1, Ideal.quotEquivOfEq_mk]
    rfl
  let _ : Algebra L Cring := lToC.toAlgebra
  have : IsScalarTower Q L Cring :=
    IsScalarTower.of_algebraMap_eq fun q => (hlToC_q q).symm
  have hμbar_comp_lToC : μbar.toRingHom.comp lToC = RingHom.id L := by
    ext l
    obtain ⟨q, rfl⟩ := hqToL_surj l
    change μbar (lToC (qToL q)) = qToL q
    rw [hlToC_q]
    change μ (ψ' q) = qToL q
    exact congrFun (congrArg DFunLike.coe hμ_comp_ψ') q
  have hLC_etale : Algebra.Etale L Cring := by
    let qToC_right : (P₁ ⊗[R] P₂) →ₐ[Q] Cring :=
      Ideal.Quotient.mkₐ Q J
    let eLC : L ⊗[Q] (P₁ ⊗[R] P₂) ≃ₐ[L] Cring :=
      AlgEquiv.ofAlgHom
        { toRingHom := (Algebra.TensorProduct.lift
            (IsScalarTower.toAlgHom Q L Cring) qToC_right
            (fun _ _ => Commute.all _ _)).toRingHom
          commutes' := fun l => by
            change lToC l * 1 = lToC l
            simp }
        { toRingHom := Ideal.Quotient.lift J
            ((Algebra.TensorProduct.includeRight (R := Q) (A := L) (B := P₁ ⊗[R] P₂)).toRingHom)
            (fun z hz => by
              refine Submodule.span_induction (fun x hx => ?_) ?_ ?_ ?_ hz
              · rcases hx with ⟨q, hq, rfl⟩
                change (1 : L) ⊗ₜ[Q] (ψ' q) = 0
                have h1 : (1 : L) ⊗ₜ[Q] (ψ' q) = (qToL q) ⊗ₜ[Q] (1 : P₁ ⊗[R] P₂) := by
                  change (1 : L) ⊗ₜ[Q] (algebraMap Q (P₁ ⊗[R] P₂) q) =
                    (algebraMap Q L q) ⊗ₜ[Q] (1 : P₁ ⊗[R] P₂)
                  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
                    TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one]
                have hq0 : qToL q = 0 := by
                  rw [← RingHom.mem_ker, hkerQ]
                  exact hq
                rw [h1, hq0, TensorProduct.zero_tmul]
              · simp
              · intro x y _ _ hx hy
                change (1 : L) ⊗ₜ[Q] x = 0 at hx
                change (1 : L) ⊗ₜ[Q] y = 0 at hy
                change (1 : L) ⊗ₜ[Q] (x + y) = 0
                rw [TensorProduct.tmul_add, hx, hy, add_zero]
              · intro c x _ hx
                change (1 : L) ⊗ₜ[Q] x = 0 at hx
                change (1 : L) ⊗ₜ[Q] (c * x) = 0
                have : (1 : L) ⊗ₜ[Q] (c * x) = ((1 : L) ⊗ₜ[Q] c) * ((1 : L) ⊗ₜ[Q] x) := by
                  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
                rw [this, hx, mul_zero])
          commutes' := fun l => by
            obtain ⟨q, rfl⟩ := hqToL_surj l
            change Ideal.Quotient.lift J _ _ (lToC (qToL q)) = (algebraMap L _) (qToL q)
            rw [hlToC_q]
            change (1 : L) ⊗ₜ[Q] (algebraMap Q (P₁ ⊗[R] P₂) q) = (algebraMap Q L q) ⊗ₜ[Q] 1
            rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
              TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one] }
        (by
          ext z
          induction z using Submodule.Quotient.induction_on with
          | _ x =>
            change lToC 1 * Ideal.Quotient.mk J x = Ideal.Quotient.mk J x
            simp)
        (by
          apply Algebra.TensorProduct.ext'
          intro l x
          obtain ⟨q, rfl⟩ := hqToL_surj l
          simp only [AlgHom.comp_apply, AlgHom.id_apply]
          change (Ideal.Quotient.lift J _ _) (lToC (qToL q) * Ideal.Quotient.mk J x) =
            qToL q ⊗ₜ[Q] x
          rw [hlToC_q, ← map_mul]
          change (1 : L) ⊗ₜ[Q] (ψ' q * x) = qToL q ⊗ₜ[Q] x
          change (1 : L) ⊗ₜ[Q] (q • x) = (algebraMap Q L q) ⊗ₜ[Q] x
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one])
    exact Algebra.Etale.of_equiv eLC
  let _ : Algebra Cring L := μbar.toRingHom.toAlgebra
  have hCL_etale : Algebra.Etale Cring L := by
    have : Etale (Spec.map (CommRingCat.ofHom lToC)) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr hLC_etale)
    have hcomp : Spec.map (CommRingCat.ofHom μbar.toRingHom) ≫
        Spec.map (CommRingCat.ofHom lToC) = 𝟙 (Spec (CommRingCat.of L)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hμbar_comp_lToC]
      exact Spec.map_id _
    have : Etale (Spec.map (CommRingCat.ofHom μbar.toRingHom) ≫
        Spec.map (CommRingCat.ofHom lToC)) := hcomp ▸ inferInstance
    have h3 : Etale (Spec.map (CommRingCat.ofHom μbar.toRingHom)) :=
      Etale.of_comp (Spec.map (CommRingCat.ofHom μbar.toRingHom))
        (Spec.map (CommRingCat.ofHom lToC))
    exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp h3)
  have : Module.Finite Cring L := Module.Finite.of_surjective
    (Algebra.linearMap Cring L) hμbar_surj
  have : Module.Projective Cring L :=
    (TauCeti.moduleProjective_iff_flat_and_finitePresentation Cring L).mpr
      ⟨inferInstance, inferInstance⟩
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property (Algebra.linearMap Cring L)
    LinearMap.id hμbar_surj
  let eC : Cring := sec 1
  have heC_one : μbar eC = 1 := LinearMap.congr_fun hsec 1
  have heC_ann : ∀ c : Cring, μbar c = 0 → c * eC = 0 := fun c hc => by
    have h1 : c • sec 1 = sec (c • (1 : L)) := (sec.map_smul c 1).symm
    have h2 : c • (1 : L) = 0 := by
      change μbar c * 1 = 0
      rw [hc, zero_mul]
    rw [h2, map_zero] at h1
    exact h1
  obtain ⟨h, hh⟩ := Ideal.Quotient.mk_surjective eC
  have hμh : μ h = 1 := by
    change μbar (Ideal.Quotient.mk J h) = 1
    rw [hh]
    exact heC_one
  -- Step 5: Localize `P₁ ⊗[R] P₂` away from `h`.
  let E := Localization.Away h
  have hμh_unit : IsUnit (μ.toRingHom h) := by
    change IsUnit (μ h)
    rw [hμh]
    exact isUnit_one
  let πRing : E →+* L := IsLocalization.Away.lift (g := μ.toRingHom) h hμh_unit
  have hπRing_eq : ∀ z : P₁ ⊗[R] P₂, πRing (algebraMap (P₁ ⊗[R] P₂) E z) = μ z := fun z =>
    IsLocalization.Away.lift_eq (g := μ.toRingHom) h hμh_unit z
  let π : E →ₐ[R] L :=
    { toRingHom := πRing
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_apply R (P₁ ⊗[R] P₂) E]
        change πRing (algebraMap (P₁ ⊗[R] P₂) E (algebraMap R (P₁ ⊗[R] P₂) r)) = algebraMap R L r
        rw [hπRing_eq]
        exact μ.commutes r }
  have hπ_surj : Function.Surjective π := fun l => by
    obtain ⟨z, rfl⟩ := hμ_surj l
    exact ⟨algebraMap (P₁ ⊗[R] P₂) E z, hπRing_eq z⟩
  let seqE : List E := seqPoly.map ((algebraMap (P₁ ⊗[R] P₂) E).comp ψ'.toRingHom)
  have hkerπ : RingHom.ker π.toRingHom = Ideal.ofList seqE := by
    have hJ_E : Ideal.ofList seqE = Ideal.map (algebraMap (P₁ ⊗[R] P₂) E) J := by
      dsimp only [J, I_Q]
      rw [Ideal.map_map, Ideal.ofList, Ideal.ofList, Ideal.map_span]
      congr 1
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, RingHom.coe_comp,
        Function.comp_apply, seqE]
    rw [hJ_E]
    apply le_antisymm
    · intro x hx
      obtain ⟨⟨z, s⟩, hzx⟩ := IsLocalization.surj (Submonoid.powers h) x
      rcases s with ⟨_, k, rfl⟩
      have hμz : μ z = 0 := by
        have h1 : π (x * algebraMap (P₁ ⊗[R] P₂) E (h ^ k)) = π (algebraMap (P₁ ⊗[R] P₂) E z) :=
          congrArg π hzx
        have hx0 : π x = 0 := hx
        rw [map_mul, hx0, zero_mul] at h1
        exact (hπRing_eq z).symm.trans h1.symm
      have hzh : z * h ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, hh]
        exact heC_ann (Ideal.Quotient.mk J z) hμz
      have hu : IsUnit (algebraMap (P₁ ⊗[R] P₂) E (h ^ (k + 1))) :=
        IsLocalization.map_units (S := E) (M := Submonoid.powers h) ⟨h ^ (k + 1), ⟨k + 1, rfl⟩⟩
      have hmul : x * algebraMap (P₁ ⊗[R] P₂) E (h ^ (k + 1)) =
          algebraMap (P₁ ⊗[R] P₂) E (z * h) := by
        rw [pow_succ, map_mul, map_mul, ← mul_assoc, hzx]
      have hmem : x * algebraMap (P₁ ⊗[R] P₂) E (h ^ (k + 1)) ∈
          Ideal.map (algebraMap (P₁ ⊗[R] P₂) E) J := by
        rw [hmul]
        exact Ideal.mem_map_of_mem _ hzh
      obtain ⟨u_inv, hu_inv⟩ := hu.exists_right_inv
      have hmem2 := Ideal.mul_mem_right u_inv _ hmem
      rwa [mul_assoc, hu_inv, mul_one] at hmem2
    · rw [Ideal.map_le_iff_le_comap]
      intro z hz
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change πRing (algebraMap (P₁ ⊗[R] P₂) E z) = 0
      rw [hπRing_eq]
      exact hJ_le_ker hz
  have hregE : RingTheory.Sequence.IsRegular E seqE := by
    have : Module.Flat Q (P₁ ⊗[R] P₂) := inferInstance
    have : Module.Flat (P₁ ⊗[R] P₂) E := IsLocalization.flat E (Submonoid.powers h)
    have : Module.Flat Q E := Module.Flat.trans Q (P₁ ⊗[R] P₂) E
    have hwk : RingTheory.Sequence.IsWeaklyRegular E seqE := by
      convert hregPoly.toIsWeaklyRegular.of_flat (R := Q) (S := E)
    refine ⟨hwk, ?_⟩
    intro htop
    have h1 : (1 : E) ∈ Ideal.ofList seqE := by
      have : Ideal.ofList seqE = ⊤ := by
        rw [Ideal.smul_eq_mul, Ideal.mul_top] at htop
        exact htop.symm
      rw [this]
      trivial
    rw [← hkerπ, RingHom.mem_ker, map_one] at h1
    exact zero_ne_one h1.symm
  have hlenE : seqE.length = (d₁ + d₂) - 1 := by
    simp only [seqE, seqPoly, List.length_map, List.length_append, List.length_ofFn, hlen]
    omega
  have hsm_P₁ : SmoothOfRelativeDimension d₁ (Spec.map (CommRingCat.ofHom (algebraMap R P₁))) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d₁)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap d₁).mpr inferInstance)
  have hsm_tp : SmoothOfRelativeDimension (d₁ + d₂)
      (Spec.map (CommRingCat.ofHom (algebraMap R (P₁ ⊗[R] P₂)))) := by
    have hpb : IsPullback
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := P₁) (B := P₂)).toRingHom))
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := P₁) (B := P₂)).toRingHom))
        (Spec.map (CommRingCat.ofHom (algebraMap R P₁)))
        (Spec.map (CommRingCat.ofHom (algebraMap R P₂))) := by
      have hpo := CommRingCat.isPushout_tensorProduct (CommRingCat.of R) (CommRingCat.of P₁)
        (CommRingCat.of P₂)
      exact (IsPushout.op hpo).map Scheme.Spec |>.flip
    have : SmoothOfRelativeDimension d₁
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := P₁) (B := P₂)).toRingHom)) :=
      MorphismProperty.of_isPullback hpb hsm_P₁
    have hcomp : Spec.map (CommRingCat.ofHom (algebraMap R (P₁ ⊗[R] P₂))) =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := P₁) (B := P₂)).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R P₂)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext fun r =>
        ((Algebra.TensorProduct.includeRight (R := R) (A := P₁) (B := P₂)).commutes r).symm)
    rw [hcomp]
    exact inferInstance
  have hsm_loc : SmoothOfRelativeDimension 0
      (Spec.map (CommRingCat.ofHom (algebraMap (P₁ ⊗[R] P₂) E))) := by
    have : Algebra.IsStandardSmoothOfRelativeDimension 0 (P₁ ⊗[R] P₂) E :=
      Algebra.IsStandardSmoothOfRelativeDimension.localization_away h
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 0)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 0).mpr inferInstance)
  have hsm_ER : SmoothOfRelativeDimension (d₁ + d₂)
      (Spec.map (CommRingCat.ofHom (algebraMap R E))) := by
    have hcomp : Spec.map (CommRingCat.ofHom (algebraMap R E)) =
        Spec.map (CommRingCat.ofHom (algebraMap (P₁ ⊗[R] P₂) E)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (P₁ ⊗[R] P₂))) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← IsScalarTower.algebraMap_eq R (P₁ ⊗[R] P₂) E]
    rw [hcomp]
    have h := (inferInstance : SmoothOfRelativeDimension (0 + (d₁ + d₂))
      (Spec.map (CommRingCat.ofHom (algebraMap (P₁ ⊗[R] P₂) E)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (P₁ ⊗[R] P₂)))))
    simpa using h
  have hsm_ES : SmoothOfRelativeDimension (d₁ + d₂)
      (Spec.map (CommRingCat.ofHom (algebraMap R E)) ≫ base) := by
    have : SmoothOfRelativeDimension 0 base := inferInstance
    have h := (inferInstance : SmoothOfRelativeDimension ((d₁ + d₂) + 0)
      (Spec.map (CommRingCat.ofHom (algebraMap R E)) ≫ base))
    simpa using h
  have hsm_algE : Algebra.Smooth R E := by
    have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R E))) :=
      SmoothOfRelativeDimension.smooth (d₁ + d₂) _
    have hsmR : (CommRingCat.ofHom (algebraMap R E)).hom.Smooth :=
      (HasRingHomProperty.Spec_iff (P := @Smooth)).mp inferInstance
    exact RingHom.smooth_algebraMap.mp hsmR
  obtain ⟨hregD, hconD⟩ :=
    regular_and_conormalRank_of_regular_seq base π hπ_surj ((d₁ + d₂) - 1) seqE hregE hkerπ hlenE
  have hcommD : Spec.map (CommRingCat.ofHom π.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap R E)) ≫ base) = eL ≫ f := by
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hπR : π.toRingHom.comp (algebraMap R E) = algebraMap R L := by
      ext r; exact π.commutes r
    rw [hπR]
    exact heL
  let D : LCICurveChart f :=
    { W := Spec (CommRingCat.of L)
      e := eL
      etale := inferInstance
      P := Spec (CommRingCat.of E)
      p := Spec.map (CommRingCat.ofHom (algebraMap R E)) ≫ base
      d := d₁ + d₂
      positive := by omega
      smooth := hsm_ES
      i := Spec.map (CommRingCat.ofHom π.toRingHom)
      regular := hregD
      comm := hcommD
      conormalRank := hconD }
  let T : AffineLCIChartPresentation D (B := L) base :=
    { extension := Algebra.Extension.ofSurjective π hπ_surj
      smooth := hsm_algE
      ambient := 𝟙 (Spec (CommRingCat.of E))
      ambientOpen := @IsOpenImmersion.of_isIso _ _ _ (CategoryTheory.IsIso.id _)
      source := 𝟙 (Spec (CommRingCat.of L))
      sourceOpen := @IsOpenImmersion.of_isIso _ _ _ (CategoryTheory.IsIso.id _)
      overBase := Category.id_comp _
      cartesian := IsPullback.of_id_fst }
  let lift₁ : P₁ →ₐ[R] T.extension.Ring :=
    (IsScalarTower.toAlgHom R (P₁ ⊗[R] P₂) E).comp
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := P₁) (B := P₂))
  let lift₂ : P₂ →ₐ[R] T.extension.Ring :=
    (IsScalarTower.toAlgHom R (P₁ ⊗[R] P₂) E).comp
      (Algebra.TensorProduct.includeRight (R := R) (A := P₁) (B := P₂))
  refine ⟨D, T, Iso.refl _, lift₁, lift₂, Category.id_comp _, Category.id_comp _, ?_, ?_⟩
  · intro x
    change πRing (algebraMap (P₁ ⊗[R] P₂) E (x ⊗ₜ[R] 1)) = u x
    rw [hπRing_eq]
    simp [μ]
  · intro y
    change πRing (algebraMap (P₁ ⊗[R] P₂) E (1 ⊗ₜ[R] y)) = v y
    rw [hπRing_eq]
    simp [μ]

/-- Compatible affine comparison data exist around every point of the target chart. -/
@[blueprint "chart_comparison_gluing.affine_local_data_cover"]
theorem chartComparisonAffineLocalData_cover
    {S C : Scheme.{u}} (f : C ⟶ S) (A B : LCICurveChart f)
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) :
    ∀ x : B.W, Nonempty (ChartComparisonAffineLocalData A B r hr x) := by
  classical
  intro x
  let _ : SmoothOfRelativeDimension A.d A.p := A.smooth
  let _ : SmoothOfRelativeDimension B.d B.p := B.smooth
  let _ : IsClosedImmersion A.i := A.regular.1
  let _ : IsClosedImmersion B.i := B.regular.1
  let y : A.W := r.base x
  -- Step 1: Standard-smooth affine chart `(W_S, W_A)` of `A.p` around `A.i y`.
  obtain ⟨W_S, hWS, W_A, hWA, hyA, eA, hstdA⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := A.d) (f := A.p) (A.i.base y)
  let R := Γ(S, W_S)
  let base : Spec (CommRingCat.of R) ⟶ S := hWS.fromSpec
  have : IsOpenImmersion base := hWS.isOpenImmersion_fromSpec
  let P_A := Γ(A.P, W_A)
  let _ : Algebra R P_A := (A.p.appLE W_S W_A eA).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension A.d R P_A :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap A.d).mp hstdA
  have hsmPA : Algebra.Smooth R P_A := by
    have : Algebra.IsStandardSmooth R P_A :=
      Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth A.d
    infer_instance
  let W_U : A.W.Opens := A.i ⁻¹ᵁ W_A
  have hWU : IsAffineOpen W_U := hWA.preimage A.i
  let K := Γ(A.W, W_U)
  let pA_to_K : P_A →+* K := (A.i.app W_A).hom
  have hpA_to_K_surj : Function.Surjective pA_to_K := A.i.app_surjective W_A hWA
  let _ : Algebra R K := (pA_to_K.comp (algebraMap R P_A)).toAlgebra
  let pA_alg : P_A →ₐ[R] K :=
    { toRingHom := pA_to_K
      commutes' := fun _ => rfl }
  have hAi_sq : hWU.fromSpec ≫ A.i = Spec.map (CommRingCat.ofHom pA_to_K) ≫ hWA.fromSpec := by
    have h1 := (IsAffineOpen.SpecMap_appLE_fromSpec A.i hWA hWU le_rfl).symm
    simpa [pA_to_K, Scheme.Hom.app_eq_appLE] using h1
  let U : AffineLCIChartPresentation A (B := K) base :=
    { extension := Algebra.Extension.ofSurjective pA_alg hpA_to_K_surj
      smooth := hsmPA
      ambient := hWA.fromSpec
      ambientOpen := hWA.isOpenImmersion_fromSpec
      source := hWU.fromSpec
      sourceOpen := hWU.isOpenImmersion_fromSpec
      overBase := (IsAffineOpen.SpecMap_appLE_fromSpec A.p hWS hWA eA).symm
      cartesian := (IsOpenImmersion.isPullback (Spec.map (CommRingCat.ofHom pA_to_K))
        hWU.fromSpec hWA.fromSpec A.i hAi_sq
        (by rw [hWA.opensRange_fromSpec, hWU.opensRange_fromSpec])).flip }
  have hyWU : y ∈ W_U := hyA
  -- Step 2: Affine open `W_B` of `B.P` around `B.i x`.
  obtain ⟨W_B0, hxB0, rs0, hrs0, hI0⟩ := B.regular.2 x
  have hpi_eq : B.p.base (B.i.base x) = A.p.base (A.i.base y) := by
    have h1 : (B.i ≫ B.p).base x = (r ≫ A.i ≫ A.p).base x := by
      rw [B.comm, A.comm, ← hr, Category.assoc]
    exact h1
  have hxWS : B.i.base x ∈ B.p ⁻¹ᵁ W_S := by
    show B.p.base (B.i.base x) ∈ W_S
    rw [hpi_eq]
    exact eA hyA
  let O_r : B.P.Opens :=
    ⟨(B.i.base '' (r ⁻¹ᵁ W_U : Set B.W)ᶜ)ᶜ,
      (B.i.isClosedEmbedding.isClosedMap _ (r ⁻¹ᵁ W_U).isOpen.isClosed_compl).isOpen_compl⟩
  have hOr_pre : B.i ⁻¹ᵁ O_r = r ⁻¹ᵁ W_U := by
    ext w
    change B.i.base w ∉ B.i.base '' (r ⁻¹ᵁ W_U : Set B.W)ᶜ ↔ w ∈ r ⁻¹ᵁ W_U
    constructor
    · intro h
      by_contra hw
      exact h ⟨w, hw, rfl⟩
    · rintro hw ⟨w', hw', hEq⟩
      exact hw' (B.i.isClosedEmbedding.injective hEq ▸ hw)
  have hxOr : B.i.base x ∈ O_r := by
    have : x ∈ B.i ⁻¹ᵁ O_r := hOr_pre.symm ▸ hyWU
    exact this
  let O_target : B.P.Opens := W_B0.1 ⊓ (B.p ⁻¹ᵁ W_S) ⊓ O_r
  have hxTarget : B.i.base x ∈ O_target := ⟨⟨hxB0, hxWS⟩, hxOr⟩
  obtain ⟨gB, hgB_le, hx_gB⟩ := W_B0.2.exists_basicOpen_le ⟨B.i.base x, hxTarget⟩ hxB0
  let W_B : B.P.Opens := B.P.basicOpen gB
  have hWB : IsAffineOpen W_B := W_B0.2.basicOpen gB
  have hWB_le_B0 : W_B ≤ W_B0.1 := B.P.basicOpen_le gB
  have hWB_le_S : W_B ≤ B.p ⁻¹ᵁ W_S := fun _ hz => (hgB_le hz).1.2
  have hWB_le_Or : W_B ≤ O_r := fun _ hz => (hgB_le hz).2
  let P_B := Γ(B.P, W_B)
  let _ : Algebra R P_B := (B.p.appLE W_S W_B hWB_le_S).hom.toAlgebra
  have hsm_PB_Spec : SmoothOfRelativeDimension B.d
      (Spec.map (CommRingCat.ofHom (algebraMap R P_B))) := by
    have hsm_bp : SmoothOfRelativeDimension B.d (hWB.fromSpec ≫ B.p) := by
      have : IsOpenImmersion hWB.fromSpec := hWB.isOpenImmersion_fromSpec
      have h := (inferInstance : SmoothOfRelativeDimension (0 + B.d) (hWB.fromSpec ≫ B.p))
      simpa using h
    have hsq : hWB.fromSpec ≫ B.p =
        Spec.map (CommRingCat.ofHom (algebraMap R P_B)) ≫ base :=
      (IsAffineOpen.SpecMap_appLE_fromSpec B.p hWS hWB hWB_le_S).symm
    have hpb : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R P_B))) (𝟙 _)
        base (hWB.fromSpec ≫ B.p) := by
      refine IsOpenImmersion.isPullback _ (𝟙 _) base (hWB.fromSpec ≫ B.p)
        (by rw [Category.id_comp, hsq]) ?_
      rw [hsq, Scheme.Hom.comp_preimage, Scheme.Hom.preimage_opensRange, Scheme.Hom.preimage_top]
      ext z
      simp [Scheme.Hom.opensRange]
    exact MorphismProperty.of_isPullback hpb.flip hsm_bp
  have hsmPB : Algebra.Smooth R P_B := by
    have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R P_B))) :=
      SmoothOfRelativeDimension.smooth B.d _
    exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp inferInstance)
  let W_V : B.W.Opens := B.i ⁻¹ᵁ W_B
  have hWV : IsAffineOpen W_V := hWB.preimage B.i
  have hxWV : x ∈ W_V := hx_gB
  let L := Γ(B.W, W_V)
  let pB_to_L : P_B →+* L := (B.i.app W_B).hom
  have hpB_to_L_surj : Function.Surjective pB_to_L := B.i.app_surjective W_B hWB
  let _ : Algebra R L := (pB_to_L.comp (algebraMap R P_B)).toAlgebra
  let pB_alg : P_B →ₐ[R] L :=
    { toRingHom := pB_to_L
      commutes' := fun _ => rfl }
  have hBi_sq : hWV.fromSpec ≫ B.i = Spec.map (CommRingCat.ofHom pB_to_L) ≫ hWB.fromSpec := by
    have h1 := (IsAffineOpen.SpecMap_appLE_fromSpec B.i hWB hWV le_rfl).symm
    simpa [pB_to_L, Scheme.Hom.app_eq_appLE] using h1
  let V : AffineLCIChartPresentation B (B := L) base :=
    { extension := Algebra.Extension.ofSurjective pB_alg hpB_to_L_surj
      smooth := hsmPB
      ambient := hWB.fromSpec
      ambientOpen := hWB.isOpenImmersion_fromSpec
      source := hWV.fromSpec
      sourceOpen := hWV.isOpenImmersion_fromSpec
      overBase := (IsAffineOpen.SpecMap_appLE_fromSpec B.p hWS hWB hWB_le_S).symm
      cartesian := (IsOpenImmersion.isPullback (Spec.map (CommRingCat.ofHom pB_to_L))
        hWV.fromSpec hWB.fromSpec B.i hBi_sq
        (by rw [hWB.opensRange_fromSpec, hWV.opensRange_fromSpec])).flip }
  have : IsOpenImmersion V.source := V.sourceOpen
  have : IsOpenImmersion U.source := U.sourceOpen
  -- Step 3: Induced étale `K → L` and `IsScalarTower R K L`.
  have hWV_le_rU : W_V ≤ r ⁻¹ᵁ W_U := by
    rw [← hOr_pre]
    exact fun w hw => hWB_le_Or hw
  let kToL : K →+* L := (r.appLE W_U W_V hWV_le_rU).hom
  let _ : Algebra K L := kToL.toAlgebra
  have hr_source : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = V.source ≫ r :=
    IsAffineOpen.SpecMap_appLE_fromSpec r hWU hWV hWV_le_rU
  have hRL_comm : Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ base = V.source ≫ B.e ≫ f := by
    calc
      Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ base
          = Spec.map (CommRingCat.ofHom pB_to_L) ≫
              (Spec.map (CommRingCat.ofHom (algebraMap R P_B)) ≫ base) := by
            rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      _ = Spec.map (CommRingCat.ofHom pB_to_L) ≫ (hWB.fromSpec ≫ B.p) := by
            congr 1
            exact (IsAffineOpen.SpecMap_appLE_fromSpec B.p hWS hWB hWB_le_S)
      _ = (Spec.map (CommRingCat.ofHom pB_to_L) ≫ hWB.fromSpec) ≫ B.p := by
            rw [Category.assoc]
      _ = (hWV.fromSpec ≫ B.i) ≫ B.p := by rw [← hBi_sq]
      _ = V.source ≫ B.e ≫ f := by rw [Category.assoc, B.comm]
  have : IsScalarTower R K L := by
    refine IsScalarTower.of_algebraMap_eq fun s => ?_
    have hRK : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ base = U.source ≫ A.e ≫ f := by
      calc
        Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ base
            = Spec.map (CommRingCat.ofHom pA_to_K) ≫
                (Spec.map (CommRingCat.ofHom (algebraMap R P_A)) ≫ base) := by
              rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        _ = Spec.map (CommRingCat.ofHom pA_to_K) ≫ (hWA.fromSpec ≫ A.p) := by
              congr 1
              exact (IsAffineOpen.SpecMap_appLE_fromSpec A.p hWS hWA eA)
        _ = (Spec.map (CommRingCat.ofHom pA_to_K) ≫ hWA.fromSpec) ≫ A.p := by
              rw [Category.assoc]
        _ = (hWU.fromSpec ≫ A.i) ≫ A.p := by rw [← hAi_sq]
        _ = U.source ≫ A.e ≫ f := by rw [Category.assoc, A.comm]
    have hSpec_eq : Spec.map (CommRingCat.ofHom ((algebraMap K L).comp (algebraMap R K))) ≫ base =
        Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ base := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hRK, hRL_comm, ← Category.assoc,
        hr_source, Category.assoc, ← Category.assoc r, hr]
    have hSpec_eq' : Spec.map (CommRingCat.ofHom ((algebraMap K L).comp (algebraMap R K))) =
        Spec.map (CommRingCat.ofHom (algebraMap R L)) :=
      (cancel_mono base).mp hSpec_eq
    have hHom_eq : CommRingCat.ofHom ((algebraMap K L).comp (algebraMap R K)) =
        CommRingCat.ofHom (algebraMap R L) :=
      Spec.map_injective hSpec_eq'
    exact (congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hHom_eq)) s).symm
  have : Algebra.Etale K L := by
    have : Etale (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source) := by
      rw [hr_source]
      infer_instance
    have h2 : Etale (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
      Etale.of_comp (Spec.map (CommRingCat.ofHom (algebraMap K L))) U.source
    exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp h2)
  -- Step 4: Regular sequence `rs_B` in `P_B` generating `ker pB_to_L`, and verify `rs_B.length = B.d - 1`.
  let resB : Γ(B.P, W_B0) →+* P_B := (B.P.presheaf.map (homOfLE hWB_le_B0).op).hom
  let _ : Algebra Γ(B.P, W_B0) P_B := resB.toAlgebra
  have : IsLocalization.Away gB P_B := W_B0.2.isLocalization_basicOpen gB
  let rs_B : List P_B := rs0.map resB
  have hker_PB : RingHom.ker pB_to_L = Ideal.ofList rs_B := by
    have hkerW : B.i.ker.ideal (B.P.affineBasicOpen gB) = Ideal.ofList rs_B := by
      rw [← B.i.ker.map_ideal_basicOpen W_B0 gB, ← hI0]
      simp only [Ideal.ofList, Ideal.map_span, rs_B]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
      rfl
    rw [← hkerW, Scheme.Hom.ker_apply]
    rfl
  have hpoint_mem : x ∈ V.source.opensRange := by
    rw [hWV.opensRange_fromSpec]
    exact hxWV
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Spec (CommRingCat.of L), V.source.base x₀ = x := by
    exact hpoint_mem
  have hreg_PB : RingTheory.Sequence.IsRegular P_B rs_B := by
    have hwk : RingTheory.Sequence.IsWeaklyRegular P_B rs_B :=
      hrs0.toIsWeaklyRegular.of_isLocalization P_B (Submonoid.powers gB)
    refine ⟨hwk, ?_⟩
    intro htop
    have h1 : (1 : P_B) ∈ RingHom.ker pB_to_L := by
      rw [hker_PB]
      have : Ideal.ofList rs_B = ⊤ := by
        rw [Ideal.smul_eq_mul, Ideal.mul_top] at htop
        exact htop.symm
      rw [this]
      trivial
    rw [RingHom.mem_ker, map_one] at h1
    exact x₀.2.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ Ideal.zero_mem _))
  have hlen_PB : rs_B.length = B.d - 1 := by
    have hIdL : Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ V.source = V.source ≫ 𝟙 B.W := by
      rw [Algebra.algebraMap_self]
      change Spec.map (𝟙 (CommRingCat.of L)) ≫ V.source = V.source ≫ 𝟙 B.W
      simp
    have : Algebra.Smooth R V.extension.Ring := V.smooth
    have : IsOpenImmersion V.ambient := V.ambientOpen
    have : IsClosedImmersion B.i := B.regular.1
    have hRks := affineOrientationComparisonAffineRanks
      (R := R) (B := L) (T := L) base B.p B.d (B.d - 1) B.i
      (hasConstantRank_of_free_cover _ _ B.conormalRank) V.source V.extension V.ambient
      V.overBase V.cartesian
    have hrk1 : Module.rankAtStalk (R := L) V.extension.Cotangent x₀ = B.d - 1 := by
      have hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
      have h1 := hRks.rank₁ x₀
      have h2 := congrFun (Module.rankAtStalk_eq_of_equiv
        (HomologicalComplex.doubleXIso₀
          (ModuleCat.ofHom (V.extension.cotangentComplex.baseChange L))
          hRel).toLinearEquiv) x₀
      have h3 := congrFun (Module.rankAtStalk_eq_of_equiv
        (TensorProduct.lid L V.extension.Cotangent)) x₀
      exact (h3.symm.trans h2.symm).trans h1
    obtain ⟨eMod⟩ := extension_cotangent_equiv_finsupp_of_regular V.extension rs_B.length rs_B
      hreg_PB hker_PB rfl
    have hrk2 : Module.rankAtStalk (R := L) V.extension.Cotangent x₀ = rs_B.length := by
      have h1 := congrFun (Module.rankAtStalk_eq_of_equiv eMod) x₀
      rw [h1]
      have h2 := congrFun (Module.rankAtStalk_eq_of_equiv
        (Finsupp.linearEquivFunOnFinite L L (Fin rs_B.length))) x₀
      rw [h2]
      have : Nontrivial L := ⟨⟨0, 1, fun h =>
        x₀.2.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ Ideal.zero_mem _))⟩⟩
      simp
      rfl
    exact hrk2.symm.trans hrk1
  -- Step 5: Build the common smooth refinement `(D, T)` using `exists_commonSmoothRefinement`.
  let uAlg : P_A →ₐ[R] L :=
    { toRingHom := (algebraMap K L).comp pA_to_K
      commutes' := fun s => by
        change algebraMap K L (algebraMap R K s) = algebraMap R L s
        exact (IsScalarTower.algebraMap_apply R K L s).symm }
  have heL_comm : Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ base = (V.source ≫ B.e) ≫ f := by
    rw [Category.assoc, hRL_comm]
  have : Etale (V.source ≫ B.e) := by
    have : Etale B.e := B.etale
    infer_instance
  obtain ⟨D, T, eW, lift₁, lift₂, heW_e, hT_eW, hlift₁, hlift₂⟩ :=
    exists_commonSmoothRefinement (S := S) (C := C) (f := f)
      (R := R) (P₁ := P_A) (P₂ := P_B) (L := L) A.d B.d A.positive B.positive
      base (V.source ≫ B.e) heL_comm uAlg pB_alg hpB_to_L_surj rs_B hreg_PB hker_PB hlen_PB
  let s : D.W ⟶ B.W := eW.hom ≫ V.source
  have : Etale s := inferInstance
  have hs : s ≫ B.e = D.e := by
    simpa [s, Category.assoc] using heW_e
  have hv_eq : T.source ≫ s = V.source := by
    rw [← Category.assoc, hT_eW, Category.id_comp]
  let liftU : U.extension.Hom T.extension :=
    { toRingHom := lift₁.toRingHom
      toRingHom_algebraMap := lift₁.commutes
      algebraMap_toRingHom := hlift₁ }
  let liftV : V.extension.Hom T.extension :=
    { toRingHom := lift₂.toRingHom
      toRingHom_algebraMap := lift₂.commutes
      algebraMap_toRingHom := hlift₂ }
  exact ⟨{
    R := R
    K := K
    L := L
    base := base
    U := U
    V := V
    D := D
    T := T
    s := s
    hs := hs
    hv := hv_eq
    hr_source := hr_source
    liftU := liftU
    liftV := liftV
    point_mem_source := hpoint_mem
  }⟩

end HodgeAtoms
