module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Algebra.MonoidAlgebra.Degree
import Mathlib.Data.Finsupp.Interval
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.Basic
import StacksFrontier.RingTheory.GradedAlgebra.IntegralClosure.Homogeneous
import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic

public noncomputable section

open Polynomial LaurentPolynomial

universe u v

namespace HodgeAtoms

variable {ι : Type v} {R S : Type u} [CommRing R] [CommRing S]

/-- Grade the coordinate ring of a split torus by an additive function on its characters: a
character is sent to itself times the power of the Laurent variable given by the function. -/
def torusWeightCoaction (l : (ι →₀ ℤ) →+ ℤ) :
    MonoidAlgebra R (Multiplicative (ι →₀ ℤ)) →+*
      LaurentPolynomial (MonoidAlgebra R (Multiplicative (ι →₀ ℤ))) :=
  (MonoidAlgebra.lift R (LaurentPolynomial (MonoidAlgebra R (Multiplicative (ι →₀ ℤ))))
    (Multiplicative (ι →₀ ℤ))
    { toFun := fun g => AddMonoidAlgebra.single (l g.toAdd) (MonoidAlgebra.single g 1)
      map_one' := by
        change AddMonoidAlgebra.single (l (Multiplicative.toAdd 1)) (MonoidAlgebra.single 1 1) = 1
        rw [toAdd_one, map_zero, ← MonoidAlgebra.one_def, ← AddMonoidAlgebra.one_def]
      map_mul' := fun g h => by
        change AddMonoidAlgebra.single (l (g * h).toAdd) (MonoidAlgebra.single (g * h) 1) =
          AddMonoidAlgebra.single (l g.toAdd) (MonoidAlgebra.single g 1) *
            AddMonoidAlgebra.single (l h.toAdd) (MonoidAlgebra.single h 1)
        rw [AddMonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
          toAdd_mul, map_add] }).toRingHom

theorem torusWeightCoaction_single (l : (ι →₀ ℤ) →+ ℤ) (g : Multiplicative (ι →₀ ℤ)) (r : R) :
    torusWeightCoaction l (MonoidAlgebra.single g r) =
      AddMonoidAlgebra.single (l g.toAdd) (MonoidAlgebra.single g r) := by
  change MonoidAlgebra.lift R _ _ _ (MonoidAlgebra.single g r) = _
  rw [MonoidAlgebra.lift_single]
  change r • AddMonoidAlgebra.single (l g.toAdd) (MonoidAlgebra.single g (1 : R)) = _
  rw [AddMonoidAlgebra.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- The component of a fixed weight keeps exactly the characters of that weight. -/
theorem torusWeightCoaction_coeff (l : (ι →₀ ℤ) →+ ℤ)
    (f : MonoidAlgebra R (Multiplicative (ι →₀ ℤ))) (k : ℤ) (g : Multiplicative (ι →₀ ℤ)) :
    ((torusWeightCoaction l f).coeff k).coeff g = if l g.toAdd = k then f.coeff g else 0 := by
  classical
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f h hf hh =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, hf, hh, MonoidAlgebra.coeff_add, Finsupp.add_apply]
    split_ifs <;> simp
  | single a r =>
    rw [torusWeightCoaction_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : a = g
    · subst h
      by_cases hk : l a.toAdd = k <;> simp [hk, MonoidAlgebra.coeff_single]
    · split_ifs <;> simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, h]

/-- The weight grading commutes with a change of the coefficient ring. -/
theorem torusWeightCoaction_map (l : (ι →₀ ℤ) →+ ℤ) (φ : R →+* S)
    (f : MonoidAlgebra R (Multiplicative (ι →₀ ℤ))) :
    AddMonoidAlgebra.mapRingHom ℤ (MonoidAlgebra.mapRingHom _ φ) (torusWeightCoaction l f) =
      torusWeightCoaction l (MonoidAlgebra.mapRingHom _ φ f) := by
  apply AddMonoidAlgebra.coeff_injective
  ext k g
  rw [AddMonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_mapRingHom,
    torusWeightCoaction_coeff, torusWeightCoaction_coeff, MonoidAlgebra.coeff_mapRingHom]
  split_ifs <;> simp

/-- Integral elements stay integral after passing to both sides along a commuting square. -/
theorem isIntegralElem_of_comm {A B A' B' : Type*} [CommRing A] [CommRing B] [CommRing A']
    [CommRing B'] {f : A →+* B} {f' : A' →+* B'} (a : A →+* A') (b : B →+* B')
    (h : ∀ x, b (f x) = f' (a x)) {x : B} (hx : f.IsIntegralElem x) : f'.IsIntegralElem (b x) := by
  obtain ⟨p, hp, h0⟩ := hx
  refine ⟨p.map a, hp.map a, ?_⟩
  rw [Polynomial.eval₂_map, ← RingHom.ext (f := b.comp f) (g := f'.comp a) h,
    ← Polynomial.hom_eval₂, h0, map_zero]

/-- The coefficients of an element of the coordinate ring of a split torus which is integral
over the torus with a smaller coefficient ring are integral over that ring. -/
theorem torusCoefficient_isIntegral [Finite ι] (φ : R →+* S)
    (f : MonoidAlgebra S (Multiplicative (ι →₀ ℤ)))
    (hf : (MonoidAlgebra.mapRingHom (Multiplicative (ι →₀ ℤ)) φ).IsIntegralElem f)
    (g : Multiplicative (ι →₀ ℤ)) : φ.IsIntegralElem (f.coeff g) := by
  classical
  have := Fintype.ofFinite ι
  let Φ := MonoidAlgebra.mapRingHom (Multiplicative (ι →₀ ℤ)) φ
  have step (l : (ι →₀ ℤ) →+ ℤ) (h : MonoidAlgebra S (Multiplicative (ι →₀ ℤ)))
      (hh : Φ.IsIntegralElem h) (k : ℤ) : Φ.IsIntegralElem ((torusWeightCoaction l h).coeff k) := by
    letI := Φ.toAlgebra
    exact Stacks.coeff_isIntegral _ (isIntegralElem_of_comm (f := Φ)
      (torusWeightCoaction l) (torusWeightCoaction l)
      (fun x => (torusWeightCoaction_map l φ x).symm) hh) k
  have key (s : Finset ι) : ∃ h, Φ.IsIntegralElem h ∧
      ∀ a, h.coeff a = if ∀ i ∈ s, a.toAdd i = g.toAdd i then f.coeff a else 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨f, hf, by simp⟩
    | insert i s hi ih =>
      obtain ⟨h, hh, hc⟩ := ih
      refine ⟨_, step (Finsupp.applyAddHom i) h hh (g.toAdd i), fun a => ?_⟩
      rw [torusWeightCoaction_coeff, hc]
      simp only [Finsupp.applyAddHom_apply, Finset.mem_insert, forall_eq_or_imp]
      split_ifs <;> simp_all
  obtain ⟨h, hh, hc⟩ := key Finset.univ
  have hs : h = MonoidAlgebra.single g (f.coeff g) := by
    apply MonoidAlgebra.coeff_injective
    ext a
    rw [hc, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hga : g = a
    · subst hga; simp
    · rw [if_neg hga, if_neg]
      intro H
      exact hga (Multiplicative.toAdd.injective (Finsupp.ext fun i => (H i (Finset.mem_univ i)).symm))
  have hu : Φ.IsIntegralElem (MonoidAlgebra.single (g⁻¹) (1 : S)) := by
    have := Φ.isIntegralElem_map (x := MonoidAlgebra.single (g⁻¹) (1 : R))
    simpa [Φ] using this
  have hm := RingHom.IsIntegralElem.mul Φ hu hh
  rw [hs, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul] at hm
  have := isIntegralElem_of_comm (f := Φ) (f' := φ)
    (MonoidAlgebra.augmentation R _) (MonoidAlgebra.augmentation S _)
    (fun x => MonoidAlgebra.augmentation_mapRingHom _ φ x) hm
  rwa [MonoidAlgebra.augmentation_single] at this

/-- Over all domains, the roots of one monic polynomial with Laurent polynomial coefficients
have bounded degree. -/
theorem laurentRoot_degree_bound (p : Polynomial (LaurentPolynomial R)) (hp : p.Monic) :
    ∃ N : ℕ, ∀ (S : Type u) [CommRing S] [IsDomain S] (φ : R →+* S) (w : LaurentPolynomial S),
      p.eval₂ (AddMonoidAlgebra.mapRingHom ℤ φ) w = 0 → ∀ k ∈ w.coeff.support, k ≤ N := by
  classical
  let D : ℤ → WithBot ℤ := WithBot.some
  have hadd (a b : ℤ) : D (a + b) = D a + D b := WithBot.coe_add a b
  let N : ℕ := (Finset.range p.natDegree).sup fun i =>
    (p.coeff i).coeff.support.sup Int.natAbs
  refine ⟨N, ?_⟩
  intro S _ _ φ w h0 k hk
  by_contra hlt
  have hne : w.coeff.support.Nonempty := ⟨k, hk⟩
  let m := w.coeff.support.max' hne
  have hm : m ∈ w.coeff.support := Finset.max'_mem _ _
  have hNm : (N : ℤ) < m := (not_le.mp hlt).trans_le (Finset.le_max' _ _ hk)
  have hw : w.supDegree D ≤ D m := Finset.sup_le fun a ha =>
    WithBot.coe_le_coe.mpr (Finset.le_max' _ _ ha)
  have hmem {f : LaurentPolynomial S} {c : ℤ} (hf : f.supDegree D ≤ D c) {a : ℤ}
      (ha : a ∈ f.coeff.support) : a ≤ c :=
    WithBot.coe_le_coe.mp ((Finset.le_sup (f := D) ha).trans hf)
  have pow (i : ℕ) : (w ^ i).supDegree D ≤ D (i * m) ∧
      (w ^ i).coeff (i * m) = w.coeff m ^ i := by
    induction i with
    | zero =>
      refine ⟨Finset.sup_le fun a ha => ?_, ?_⟩
      · rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at ha
        have := Finsupp.support_single_subset ha
        simp_all [D]
      · rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul, AddMonoidAlgebra.one_def,
          AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    | succ i ih =>
      have he : ((i + 1 : ℕ) : ℤ) * m = i * m + m := by push_cast; ring
      rw [he, pow_succ, pow_succ, hadd]
      refine ⟨(AddMonoidAlgebra.supDegree_mul_le hadd).trans (add_le_add ih.1 hw), ?_⟩
      have hu : UniqueAdd (w ^ i).coeff.support w.coeff.support (i * m) m := by
        intro a b ha hb hab
        have h1 := hmem ih.1 ha
        have h2 := hmem hw hb
        constructor <;> linarith
      rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu, ih.2]
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one,
    one_mul] at h0
  have hc := congrArg (fun x : LaurentPolynomial S => x.coeff (p.natDegree * m)) h0
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, (pow p.natDegree).2,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  have hz : (∑ i ∈ Finset.range p.natDegree,
      (AddMonoidAlgebra.mapRingHom ℤ φ) (p.coeff i) * w ^ i).coeff (p.natDegree * m) = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_contra hcne
    have hin := Finset.mem_range.mp hi
    have h1 : ((AddMonoidAlgebra.mapRingHom ℤ φ) (p.coeff i)).supDegree D ≤ D N := by
      refine Finset.sup_le fun a ha => WithBot.coe_le_coe.mpr ?_
      have ha' : a ∈ (p.coeff i).coeff.support := by
        rw [Finsupp.mem_support_iff] at ha ⊢
        intro h
        exact ha (by rw [AddMonoidAlgebra.coeff_mapRingHom, h, map_zero])
      have h2 : a.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) ha').trans
        (Finset.le_sup (f := fun i => (p.coeff i).coeff.support.sup Int.natAbs) hi)
      omega
    have h2 := (AddMonoidAlgebra.supDegree_mul_le hadd
      (p := (AddMonoidAlgebra.mapRingHom ℤ φ) (p.coeff i)) (q := w ^ i)).trans
        (add_le_add h1 (pow i).1)
    have h3 : D (p.natDegree * m) ≤ _ := Finset.le_sup (f := D) (Finsupp.mem_support_iff.mpr hcne)
    have h4 := h3.trans h2
    rw [← hadd] at h4
    have h5 : (p.natDegree : ℤ) * m ≤ N + i * m := WithBot.coe_le_coe.mp h4
    have h6 : ((i : ℤ) + 1) * m ≤ p.natDegree * m :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hin) (by omega)
    nlinarith
  rw [hz, zero_add] at hc
  have hd : p.natDegree ≠ 0 := by
    intro h
    rw [h, pow_zero] at hc
    exact one_ne_zero hc
  exact (Finsupp.mem_support_iff.mp hm) ((pow_eq_zero_iff hd).mp hc)

/-- Over all domains, the roots of one monic polynomial with coefficients in the coordinate
ring of a split torus involve only characters in one finite set. -/
theorem torusRoot_support_bound [Finite ι]
    (p : Polynomial (MonoidAlgebra R (Multiplicative (ι →₀ ℤ)))) (hp : p.Monic) :
    ∃ W : Finset (Multiplicative (ι →₀ ℤ)), ∀ (S : Type u) [CommRing S] [IsDomain S]
      (φ : R →+* S) (f : MonoidAlgebra S (Multiplicative (ι →₀ ℤ))),
      p.eval₂ (MonoidAlgebra.mapRingHom _ φ) f = 0 → f.coeff.support ⊆ W := by
  classical
  have := Fintype.ofFinite ι
  have bound (l : (ι →₀ ℤ) →+ ℤ) : ∃ N : ℕ, ∀ (S : Type u) [CommRing S] [IsDomain S]
      (φ : R →+* S) (f : MonoidAlgebra S (Multiplicative (ι →₀ ℤ))),
      p.eval₂ (MonoidAlgebra.mapRingHom _ φ) f = 0 →
        ∀ g ∈ f.coeff.support, l g.toAdd ≤ N := by
    obtain ⟨N, hN⟩ := laurentRoot_degree_bound (p.map (torusWeightCoaction l)) (hp.map _)
    refine ⟨N, fun S _ _ φ f h0 g hg => ?_⟩
    refine hN (MonoidAlgebra S (Multiplicative (ι →₀ ℤ))) (MonoidAlgebra.mapRingHom _ φ)
      (torusWeightCoaction l f) ?_ _ (Finsupp.mem_support_iff.mpr fun h => ?_)
    · rw [Polynomial.eval₂_map, ← RingHom.ext
        (f := (torusWeightCoaction l).comp (MonoidAlgebra.mapRingHom _ φ))
        (g := (AddMonoidAlgebra.mapRingHom ℤ (MonoidAlgebra.mapRingHom _ φ)).comp
          (torusWeightCoaction l)) (fun x => (torusWeightCoaction_map l φ x).symm),
        ← Polynomial.hom_eval₂, h0, map_zero]
    · have h2 := torusWeightCoaction_coeff l f (l g.toAdd) g
      rw [h, if_pos rfl] at h2
      exact (Finsupp.mem_support_iff.mp hg) h2.symm
  choose N hN using fun i => bound (Finsupp.applyAddHom i)
  choose N' hN' using fun i => bound (-(Finsupp.applyAddHom i))
  let c : ι →₀ ℤ := Finsupp.equivFunOnFinite.symm fun i => max (N i : ℤ) (N' i)
  refine ⟨(Finset.Icc (-c) c).map Multiplicative.ofAdd.toEmbedding, ?_⟩
  intro S _ _ φ f h0 g hg
  refine Finset.mem_map.mpr ⟨g.toAdd, Finset.mem_Icc.mpr ⟨fun i => ?_, fun i => ?_⟩, rfl⟩
  · have h := hN' i S φ f h0 g hg
    simp only [AddMonoidHom.neg_apply, Finsupp.applyAddHom_apply] at h
    change -(max (N i : ℤ) (N' i)) ≤ g.toAdd i
    exact neg_le.mp (h.trans (le_max_right _ _))
  · have h := hN i S φ f h0 g hg
    simp only [Finsupp.applyAddHom_apply] at h
    exact h.trans (le_max_left _ _)

end HodgeAtoms
