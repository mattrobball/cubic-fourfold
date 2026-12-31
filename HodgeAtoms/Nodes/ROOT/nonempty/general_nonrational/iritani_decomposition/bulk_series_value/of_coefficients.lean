module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value.monomial_sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value.bulk_free_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual_public.LaurentConeBulkActual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_linear_subst.bulk_free_ext_abstract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.bulk_weight_derivative
import Mathlib.CategoryTheory.EqToHom

/-!
A criterion for the value of a bulk series in terms of coefficients.
-/

public noncomputable section

open scoped BigOperators TensorProduct DirectSum
open TauCeti

set_option quotPrecheck false

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "Idx[" d "]" =>
  (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
local notation "Mon[" d "," τ "," n "]" =>
  ((Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n),
    Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τ n).support) : Idx[d])
local notation "Scal[" data "," s "]" =>
  degreewiseCompletionCanonicalMap (data).quotData ((s ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1)
local notation "Curve[" data "," β "]" =>
  degreewiseCompletionCanonicalMap (data).quotData
    ((1 ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] 1)
local notation "Bulk[" data "," d "," a "]" =>
  degreewiseCompletionCanonicalMap (data).quotData
    ((1 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d a)
local notation "Word[" b "," ν "]" =>
  (List.map (fun a => b (Subtype.val a) ^ (Prod.fst ν) a) (Finset.sort (Prod.fst ν).support)).prod *
    (List.map (fun a => b (Subtype.val a)) (Finset.sort (Prod.snd ν))).prod

open scoped Classical in
/-- In the cone-bulk completion, the image of a bulk generator in an even degree commutes with
the image of every bulk generator. -/
theorem bulkGenerator_commute_of_even
    {S : Type} [CommRing S] [Algebra ℂ S] {M : Type} [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (j k : {a : ℕ // 0 < a}) (hj : Even (d j)) :
    Commute (degreewiseCompletionCanonicalMap data.quotData
        ((1 : S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗ₜ[ℂ] natBulkGenerator ℂ d j))
      (degreewiseCompletionCanonicalMap data.quotData
        ((1 : S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)) := by
  classical
  have hu₂ : ∀ w : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
      ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ),
      ((MvPolynomial.X (⟨j, hj⟩ : {a : {n : ℕ // 0 < n} // Even (d a)}) ⊗ₜ[ℂ]
          (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) * w =
        w * (MvPolynomial.X (⟨j, hj⟩ : {a : {n : ℕ // 0 < n} // Even (d a)}) ⊗ₜ[ℂ]
          (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ ihw₁ ihw₂ => rw [mul_add, add_mul, ihw₁, ihw₂]
    | tmul f ω =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        mul_comm f (MvPolynomial.X _)]
  have hu : ∀ v : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)),
      ((1 : S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗ₜ[ℂ]
          (MvPolynomial.X (⟨j, hj⟩ : {a : {n : ℕ // 0 < n} // Even (d a)}) ⊗ₜ[ℂ]
            (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))) * v =
        v * ((1 : S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗ₜ[ℂ]
          (MvPolynomial.X (⟨j, hj⟩ : {a : {n : ℕ // 0 < n} // Even (d a)}) ⊗ₜ[ℂ]
            (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))) := by
    intro v
    haveI : LeftDistribClass (S ⊗[ℂ] AddMonoidAlgebra ℂ M ⊗[ℂ]
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
          ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) :=
      ⟨(inferInstance : Distrib (S ⊗[ℂ] AddMonoidAlgebra ℂ M ⊗[ℂ]
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
          ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))).left_distrib⟩
    haveI : RightDistribClass (S ⊗[ℂ] AddMonoidAlgebra ℂ M ⊗[ℂ]
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
          ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) :=
      ⟨(inferInstance : Distrib (S ⊗[ℂ] AddMonoidAlgebra ℂ M ⊗[ℂ]
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
          ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))).right_distrib⟩
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
    | tmul p w =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        hu₂ w]
  rw [natBulkGenerator_of_even ℂ d j hj]
  show degreewiseCompletionCanonicalMap data.quotData
      ((1 : S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗ₜ[ℂ]
        (MvPolynomial.X (⟨j, hj⟩ : {a : {n : ℕ // 0 < n} // Even (d a)}) ⊗ₜ[ℂ]
          (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))) *
      degreewiseCompletionCanonicalMap data.quotData
        ((1 : S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗ₜ[ℂ] natBulkGenerator ℂ d k) =
    degreewiseCompletionCanonicalMap data.quotData
        ((1 : S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗ₜ[ℂ] natBulkGenerator ℂ d k) *
      degreewiseCompletionCanonicalMap data.quotData
        ((1 : S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗ₜ[ℂ]
          (MvPolynomial.X (⟨j, hj⟩ : {a : {n : ℕ // 0 < n} // Even (d a)}) ⊗ₜ[ℂ]
            (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))))
  rw [← map_mul, ← map_mul, hu (1 ⊗ₜ[ℂ] natBulkGenerator ℂ d k)]

open scoped Classical in
/-- Splitting the product of powers over a list into its even part times its odd part, when
every even factor commutes with every factor. -/
theorem list_prod_even_odd_split {A : Type*} [Monoid A] {K : Type*} (isEven : K → Bool)
    (f : K → A) (m : K → ℕ) (hcomm : ∀ i j, isEven i = true → Commute (f i) (f j))
    (l : List K) :
    (l.map fun i => f i ^ m i).prod =
      ((l.filter isEven).map fun i => f i ^ m i).prod *
        ((l.filter fun i => !isEven i).map fun i => f i ^ m i).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    classical
    rw [List.map_cons, List.prod_cons, List.filter_cons, List.filter_cons]
    by_cases hi : isEven i = true
    · rw [if_pos hi, if_neg (by simp [hi]), List.map_cons, List.prod_cons, ih,
        ← mul_assoc]
    · rw [if_neg hi, if_pos (by simp [hi]), List.map_cons, List.prod_cons, ih]
      have hEo : Commute (f i ^ m i)
          ((l.filter isEven).map fun j => f j ^ m j).prod := by
        refine Commute.list_prod_right _ _ fun x hx => ?_
        rw [List.mem_map] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        rw [List.mem_filter] at hj
        exact (Commute.pow_pow (hcomm j i hj.2) _ _).symm
      rw [← mul_assoc, hEo, mul_assoc]

open scoped Classical in
/-- The product over the support of `n` in `K`-order of `b (τ i) ^ n i`, where `τ` is strictly
monotone and each odd `n i` at most `1`, equals the even word times the odd word of the bulk
monomial: the even generators commute with everything and are collected in their sorted order,
and the odd ones keep their order. -/
theorem prod_map_pow_eq_word
    {A : Type*} [Monoid A] {K : Type*} [LinearOrder K]
    (d : {a : ℕ // 0 < a} → ℕ) (τ : K ↪ {a : ℕ // 0 < a}) (hτ : StrictMono τ)
    (b : {a : ℕ // 0 < a} → A)
    (hcomm : ∀ j k : {a : ℕ // 0 < a}, Even (d j) → Commute (b j) (b k))
    (n : K →₀ ℕ) (hodd : ∀ i, Odd (d (τ i)) → n i ≤ 1) :
    (n.support.sort.map fun i => b (τ i) ^ n i).prod =
      (List.map (fun a : {a : {n : ℕ // 0 < n} // Even (d a)} => b (Subtype.val a) ^
          (Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n)) a)
        (Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n)).support.sort).prod *
      (List.map (fun a : {a : {n : ℕ // 0 < n} // Odd (d a)} => b (Subtype.val a))
        (Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τ n).support).sort).prod := by
  classical
  have himg : (Finsupp.mapDomain τ n).support = n.support.image ⇑τ :=
    Finsupp.mapDomain_support_of_injective τ.injective n
  have hm_apply : ∀ i, (Finsupp.mapDomain τ n) (τ i) = n i := fun i =>
    Finsupp.mapDomain_apply_of_injective τ.injective n i
  -- the even and odd index embeddings
  let eEmb : {i : K // Even (d (τ i))} ↪ {a : {n : ℕ // 0 < n} // Even (d a)} :=
    ⟨fun i => ⟨τ i, i.2⟩, fun i j h =>
      Subtype.ext (τ.injective (Subtype.ext_iff.mp h))⟩
  let oEmb : {i : K // Odd (d (τ i))} ↪ {a : {n : ℕ // 0 < n} // Odd (d a)} :=
    ⟨fun i => ⟨τ i, i.2⟩, fun i j h =>
      Subtype.ext (τ.injective (Subtype.ext_iff.mp h))⟩
  have hesm : StrictMono eEmb := fun i j h => by
    have h' : τ i.1 < τ j.1 := hτ (show i.1 < j.1 from h)
    show (⟨τ i, i.2⟩ : {a : {n : ℕ // 0 < n} // Even (d a)}) < ⟨τ j, j.2⟩
    exact h'
  have hosm : StrictMono oEmb := fun i j h => by
    have h' : τ i.1 < τ j.1 := hτ (show i.1 < j.1 from h)
    show (⟨τ i, i.2⟩ : {a : {n : ℕ // 0 < n} // Odd (d a)}) < ⟨τ j, j.2⟩
    exact h'
  have hfilter : ∀ (s : Finset K) (p : K → Prop) [DecidablePred p],
      (s.sort.filter fun i => decide (p i)) = (s.filter p).sort := by
    intro s p _
    have hn1 : (s.sort.filter fun i => decide (p i)).Nodup :=
      (Finset.sort_nodup s _).filter (fun i => decide (p i))
    have hn2 : (s.filter p).sort.Nodup := Finset.sort_nodup _ _
    have hto : (s.sort.filter fun i => decide (p i)).toFinset = (s.filter p).sort.toFinset := by
      ext x
      simp [Finset.mem_filter]
    have hp : List.Perm (s.sort.filter fun i => decide (p i)) (s.filter p).sort := by
      have h := List.toFinset_eq_iff_perm_dedup.mp hto
      rwa [List.dedup_eq_self.mpr hn1, List.dedup_eq_self.mpr hn2] at h
    have hsp1 : (s.sort.filter fun i => decide (p i)).Pairwise (· ≤ ·) :=
      (Finset.pairwise_sort s _).filter (fun i => decide (p i))
    have hsp2 : (s.filter p).sort.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    exact List.Perm.eq_of_sortedLE hsp1.sortedLE hsp2.sortedLE hp
  -- the filtered support list is the mapped sorted subtype
  have hfilterMap {s : Finset K} {p : K → Prop} [DecidablePred p] :
      (s.subtype p).map (Function.Embedding.subtype p) = s.filter p := by
    ext x
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Finset.mem_subtype] at ha
      exact ⟨ha, a.2⟩
    · rintro ⟨hxs, hpx⟩
      exact ⟨⟨x, hpx⟩, Finset.mem_subtype.mpr hxs, rfl⟩
  have hfilterSort {s : Finset K} {p : K → Prop} [DecidablePred p] :
      (s.filter p).sort = (s.subtype p).sort.map (Function.Embedding.subtype p) := by
    rw [← hfilterMap]
    exact (StrictMonoOn.map_finsetSort (Function.Embedding.subtype p) (s.subtype p)
      (fun a _ b _ h => h)).symm
  -- the two index finsets as mapped finsets
  have hEven : (Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n)).support =
      (Finset.subtype (fun i => Even (d (τ i))) n.support).map eEmb := by
    rw [Finsupp.support_subtypeDomain, himg]
    ext a
    constructor
    · intro ha
      rw [Finset.mem_subtype] at ha
      obtain ⟨i, hi, hτi⟩ := Finset.mem_image.mp ha
      have hev : Even (d (⇑τ i)) := by rw [hτi]; exact a.2
      refine Finset.mem_map.mpr ⟨⟨i, hev⟩, ?_, ?_⟩
      · exact Finset.mem_subtype.mpr hi
      · exact Subtype.ext hτi
    · intro hma
      obtain ⟨b, hb, heq⟩ := Finset.mem_map.mp hma
      rw [Finset.mem_subtype] at hb
      have hτ' : ⇑τ b.1 = ↑a := congrArg Subtype.val heq
      exact Finset.mem_subtype.mpr (Finset.mem_image.mpr ⟨b.1, hb, hτ'⟩)
  have hOdd : Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τ n).support =
      (Finset.subtype (fun i => Odd (d (τ i))) n.support).map oEmb := by
    rw [himg]
    ext a
    constructor
    · intro ha
      rw [Finset.mem_subtype] at ha
      obtain ⟨i, hi, hτi⟩ := Finset.mem_image.mp ha
      have ho' : Odd (d (⇑τ i)) := by rw [hτi]; exact a.2
      refine Finset.mem_map.mpr ⟨⟨i, ho'⟩, ?_, ?_⟩
      · exact Finset.mem_subtype.mpr hi
      · exact Subtype.ext hτi
    · intro hma
      obtain ⟨b, hb, heq⟩ := Finset.mem_map.mp hma
      rw [Finset.mem_subtype] at hb
      have hτ' : ⇑τ b.1 = ↑a := congrArg Subtype.val heq
      exact Finset.mem_subtype.mpr (Finset.mem_image.mpr ⟨b.1, hb, hτ'⟩)
  -- the sorted lists
  have hsortedEven : (Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n)).support.sort =
      ((Finset.subtype (fun i => Even (d (τ i))) n.support).sort).map eEmb := by
    rw [hEven]
    exact (StrictMonoOn.map_finsetSort eEmb _ (hesm.strictMonoOn _)).symm
  have hsortedOdd : (Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τ n).support).sort =
      ((Finset.subtype (fun i => Odd (d (τ i))) n.support).sort).map oEmb := by
    rw [hOdd]
    exact (StrictMonoOn.map_finsetSort oEmb _ (hosm.strictMonoOn _)).symm
  -- an odd support element has exponent 1
  have hn1 : ∀ i ∈ (n.support.sort.filter fun i => ! decide (Even (d (τ i)))), n i = 1 := by
    intro i hi
    have hf := List.mem_filter.mp hi
    have hfalse : decide (Even (d (τ i))) = false := by simpa using hf.2
    have ho : Odd (d (τ i)) := Nat.not_even_iff_odd.mp (of_decide_eq_false hfalse)
    have hle : n i ≤ 1 := hodd i ho
    have hpos : 0 < n i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((Finset.mem_sort (· ≤ ·)).mp hf.1))
    omega
  have hff : (n.support.sort.filter fun i => ! decide (Even (d (τ i)))) =
      (n.support.sort.filter fun i => decide (Odd (d (τ i)))) := by
    apply List.filter_congr
    intro i _
    by_cases h : Even (d (τ i))
    · have hno : ¬ Odd (d (τ i)) := Nat.not_odd_iff_even.mpr h
      simp [h, hno]
    · have ho : Odd (d (τ i)) := Nat.not_even_iff_odd.mp h
      simp [h, ho]
  -- the mapped lists with the actual exponents
  have hmapEven : (n.support.sort.filter fun i => decide (Even (d (τ i)))).map
        (fun i => b (τ i) ^ n i) =
      (List.map (fun a : {a : {n : ℕ // 0 < n} // Even (d a)} => b (Subtype.val a) ^
          (Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n)) a)
        (Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n)).support.sort) := by
    rw [hfilter, hfilterSort, List.map_map, hsortedEven, List.map_map]
    apply List.map_congr_left
    intro i _
    show b (τ ↑i) ^ n ↑i =
      b (Subtype.val (eEmb i)) ^ (Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n)) (eEmb i)
    rw [Finsupp.subtypeDomain_apply]
    show b (τ ↑i) ^ n ↑i = b (τ ↑i) ^ (Finsupp.mapDomain τ n) (τ ↑i)
    rw [hm_apply]
  have hmapOdd : (n.support.sort.filter fun i => ! decide (Even (d (τ i)))).map
        (fun i => b (τ i) ^ n i) =
      (List.map (fun a : {a : {n : ℕ // 0 < n} // Odd (d a)} => b (Subtype.val a))
        (Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τ n).support).sort) := by
    have hstep : (n.support.sort.filter fun i => ! decide (Even (d (τ i)))).map
          (fun i => b (τ i) ^ n i) =
        (n.support.sort.filter fun i => ! decide (Even (d (τ i)))).map (fun i => b (τ i)) := by
      apply List.map_congr_left
      intro i hi
      show b (τ i) ^ n i = b (τ i)
      rw [hn1 i hi, pow_one]
    rw [hstep, hff, hfilter, hfilterSort, List.map_map, hsortedOdd, List.map_map]
    apply List.map_congr_left
    intro i _
    rfl
  calc (n.support.sort.map fun i => b (τ i) ^ n i).prod
      = ((n.support.sort.filter fun i => decide (Even (d (τ i)))).map fun i => b (τ i) ^ n i).prod *
        ((n.support.sort.filter fun i => ! decide (Even (d (τ i)))).map
          fun i => b (τ i) ^ n i).prod :=
        list_prod_even_odd_split (fun i => decide (Even (d (τ i)))) (fun i => b (τ i)) n
          (fun i j hi => hcomm (τ i) (τ j) (of_decide_eq_true hi)) n.support.sort
    _ = (List.map (fun a : {a : {n : ℕ // 0 < n} // Even (d a)} => b (Subtype.val a) ^
            (Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n)) a)
          (Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n)).support.sort).prod *
        (List.map (fun a : {a : {n : ℕ // 0 < n} // Odd (d a)} => b (Subtype.val a))
          (Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τ n).support).sort).prod := by
        rw [hmapEven, hmapOdd]

/-- An element `y` whose coefficients are those of the series `x`, at the curve classes `curve t` and the
monomials in the bulk variables `τIndex i`, and which has no other coefficients, is the value of `x` at
these bulk variables. -/
theorem isBulkSeriesValue_of_coefficients
    (r : ℕ) (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {k : ℕ // 0 < k} → ℕ)
    (data : ConeBulkCompletionData ℂ (blowupLaurent ℂ (r : ℤ)).1
      (blowupLaurent ℂ (r : ℤ)).2.2.2.1 C degC wt d)
    {A : AlgCat.{0} ℂ} (hA : A = coneBulkCompletedAlgebra data)
    {τ : TopologicalSpace A} {z a : A} {Q : C → A} {b : {k : ℕ // 0 < k} → A}
    (hcoords : LaurentConeBulkCoordinatesOn (if Even (r : ℤ) then -2 else -1)
      (blowupLaurent ℂ (r : ℤ)) C degC wt d data A τ z a Q b)
    (ops : @LaurentConeBulkOperators A _ _ τ C _ d z a Q b)
    (hfin : ∀ B : ℝ, {c | wt c < B}.Finite)
    {K D : Type} [LinearOrder K] (curve : D → C) (hcurve : Function.Injective curve)
    (τIndex : K ↪ {k : ℕ // 0 < k}) (hτ : StrictMono τIndex)
    (x : D → (K →₀ ℕ) → ℤ → ℤ → ℂ) (y : A)
    (hx : ∀ t n, (¬ ∀ i, Odd (d (τIndex i)) → n i ≤ 1) → ∀ k ζ, x t n k ζ = 0)
    (hxy : ∀ t n, (∀ i, Odd (d (τIndex i)) → n i ≤ 1) → ∀ k ζ, x t n k ζ =
      if 0 ≤ ζ then (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 ζ.toNat k (coneBulkCoefficient data (curve t)
        Mon[d,τIndex,n] ((CategoryTheory.eqToIso hA).toAlgEquiv y)) else 0)
    (hy : ∀ c (ν : Idx[d]), (c ∉ Set.range curve ∨ (∃ k ∈ ν.1.support, k.val ∉ Set.range τIndex) ∨
      ∃ k ∈ ν.2, k.val ∉ Set.range τIndex) →
      coneBulkCoefficient data c ν ((CategoryTheory.eqToIso hA).toAlgEquiv y) = 0) :
    IsBulkSeriesValue ops
      (fun c k ζ v => if 0 ≤ ζ then (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 ζ.toNat k
        (coneBulkCoefficient data c (0, ∅) ((CategoryTheory.eqToIso hA).toAlgEquiv v)) else 0)
      curve (fun i => b (τIndex i)) x y := by
  classical
  cases hA
  cases eq_of_heq hcoords.2.1
  obtain rfl := eq_of_heq hcoords.2.2.1
  obtain rfl := eq_of_heq hcoords.2.2.2.1
  obtain rfl := eq_of_heq hcoords.2.2.2.2.1
  obtain rfl := eq_of_heq hcoords.2.2.2.2.2
  have he0 : ∀ z : coneBulkCompletedAlgebra data,
      (CategoryTheory.eqToIso (rfl : coneBulkCompletedAlgebra data = coneBulkCompletedAlgebra data)).toAlgEquiv z = z :=
    fun z => rfl
  rw [he0] at hxy hy
  letI : TopologicalSpace ↥(coneBulkCompletedAlgebra data) :=
    degreewiseCompletionTopology data.quotData
  have hdegA : (if Even (r : ℤ) then (-2 : ℤ) else -1) < 0 := by split_ifs <;> decide
  set lam : D × (K →₀ ℕ) → ↑(coneBulkCompletedAlgebra data) :=
    fun t => if hAllow : (∀ i, Odd (d (τIndex i)) → t.2 i ≤ 1)
      then Scal[data, coneBulkCoefficient data (curve t.1) Mon[d,τIndex,t.2] y]
        * Curve[data, curve t.1]
      else 0 with hlam
  refine (isBulkSeriesValue_iff _ _ _ _ _ _).mpr ⟨lam, ?_, ?_, ?_⟩
  · intro t k
    show ops.bulkDerivative k (if hAllow : (∀ i, Odd (d (τIndex i)) → t.2 i ≤ 1)
        then Scal[data, coneBulkCoefficient data (curve t.1) Mon[d,τIndex,t.2] y]
          * Curve[data, curve t.1]
        else 0) = 0
    by_cases hAllow : (∀ i, Odd (d (τIndex i)) → t.2 i ≤ 1)
    · rw [dif_pos hAllow, ops.bulkDerivative_mul]
      have hScal : ops.bulkDerivative k (Scal[data, coneBulkCoefficient data (curve t.1)
          Mon[d, τIndex, t.2] y]) = 0 := by
        have hS := bulkDerivative_canonicalScalar_eq_zero
          (if Even (r : ℤ) then (-2 : ℤ) else -1) hdegA (blowupLaurent ℂ (r : ℤ))
          C degC wt d data ops k (coneBulkCoefficient data (curve t.1) Mon[d, τIndex, t.2] y)
        rw [laurentConeBulkScalar_apply] at hS
        exact hS
      have hCurve : ops.bulkDerivative k (Curve[data, curve t.1]) = 0 := by
        have hC := ops.bulkDerivative_Q k (curve t.1)
        rwa [laurentConeBulkGenerators_curve _ _ _ _ _ _ _ (curve t.1)] at hC
      rw [hScal, hCurve]
      simp
    · rw [dif_neg hAllow, map_zero]
  · intro t c k ζ
    show (if 0 ≤ ζ then (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 ζ.toNat k
        (coneBulkCoefficient data c (0, ∅) (if hAllow : (∀ i, Odd (d (τIndex i)) → t.2 i ≤ 1)
          then Scal[data, coneBulkCoefficient data (curve t.1) Mon[d,τIndex,t.2] y]
            * Curve[data, curve t.1]
          else 0)) else 0) =
      ite (c = curve t.1) (x t.1 t.2 k ζ) 0
    by_cases hAllow : (∀ i, Odd (d (τIndex i)) → t.2 i ≤ 1)
    · rw [dif_pos hAllow]
      let s_t : (blowupLaurent ℂ (r : ℤ)).1 :=
        coneBulkCoefficient data (curve t.1) Mon[d, τIndex, t.2] y
      have h1B : (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
          ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)) =
          ((MvPolynomial.basisMonomials {a : {n : ℕ // 0 < n} // Even (d a)} ℂ).tensorProduct
            (Finsupp.basisSingleOne (R := ℂ) (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra)
            (0, ∅) := by
        rw [Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials,
          show (Finsupp.basisSingleOne (R := ℂ) (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra ∅ = 1 from
            (ExteriorAlgebra.basis_apply _ _).trans (ExteriorAlgebra.ιMulti_zero_apply _)]
        rfl
      have hrepr : ((MvPolynomial.basisMonomials {a : {n : ℕ // 0 < n} // Even (d a)} ℂ).tensorProduct
          (Finsupp.basisSingleOne (R := ℂ) (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra).repr
          1 (0, ∅) = 1 := by
        rw [h1B, Module.Basis.repr_self, Finsupp.single_eq_same]
      have hSC : coneBulkCoefficient data c (0, ∅)
          (Scal[data, s_t] * Curve[data, curve t.1]) =
          if c = curve t.1 then s_t else 0 := by
        have hmul : Scal[data, s_t] * Curve[data, curve t.1] =
            degreewiseCompletionCanonicalMap data.quotData
              ((s_t ⊗ₜ[ℂ] AddMonoidAlgebra.single (curve t.1) (1 : ℂ)) ⊗ₜ[ℂ] 1) := by
          rw [show Scal[data, s_t] = degreewiseCompletionCanonicalMap data.quotData
                ((s_t ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1) from rfl,
            show Curve[data, curve t.1] = degreewiseCompletionCanonicalMap data.quotData
                ((1 ⊗ₜ[ℂ] AddMonoidAlgebra.single (curve t.1) (1 : ℂ)) ⊗ₜ[ℂ] 1) from rfl,
            ← map_mul]
          congr 1
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [hmul, finiteConeBulkCoefficientCanonical, coneTensorCoefficient_tmul, hrepr, one_smul,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hc : c = curve t.1
        · rw [if_pos hc.symm, if_pos hc, one_smul]
        · rw [if_neg (show ¬ curve t.1 = c from fun h => hc h.symm), if_neg hc, zero_smul]
      show (if 0 ≤ ζ then (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 ζ.toNat k
          (coneBulkCoefficient data c (0, ∅) (Scal[data, s_t] * Curve[data, curve t.1])) else 0) =
        ite (c = curve t.1) (x t.1 t.2 k ζ) 0
      rw [hSC]
      by_cases hζ : 0 ≤ ζ
      · rw [if_pos hζ]
        by_cases hc : c = curve t.1
        · rw [hxy t.1 t.2 hAllow k ζ, if_pos hc, if_pos hc, if_pos hζ]
        · rw [if_neg hc, map_zero, if_neg hc]
      · rw [if_neg hζ]
        by_cases hc : c = curve t.1
        · rw [if_pos hc, hxy t.1 t.2 hAllow k ζ, if_neg hζ]
        · rw [if_neg hc]
    · rw [dif_neg hAllow]
      rw [map_zero, map_zero, hx t.1 t.2 hAllow k ζ]
      split_ifs <;> rfl
  · -- the monomial-sum clause
    classical
    set S := {t : D × (K →₀ ℕ) | ∀ i, Odd (d (τIndex i)) → t.2 i ≤ 1}
    set Incl := (fun t : ↥S => (curve t.1.1, Mon[d, τIndex, t.1.2])) with hIncl_def
    have hInl : Function.Injective Incl := by
      intro a₁ a₂ h
      have hu : a₁.1.1 = a₂.1.1 := hcurve (congrArg Prod.fst h)
      have hM : Mon[d, τIndex, a₁.1.2] = Mon[d, τIndex, a₂.1.2] := congrArg Prod.snd h
      have hn : a₁.1.2 = a₂.1.2 := by
        ext i
        by_cases hi : Odd (d (τIndex i))
        · have hA₁ := a₁.2 i hi
          have hA₂ := a₂.2 i hi
          have hτmem : ∀ n : K →₀ ℕ,
              (⟨τIndex i, hi⟩ : {a : {k // 0 < k} // Odd (d a)}).val ∈
                (Finsupp.mapDomain τIndex n).support ↔ i ∈ n.support := by
            intro n
            rw [Finsupp.mapDomain_support_of_injective τIndex.injective, Finset.mem_image]
            constructor
            · rintro ⟨i', hi', heq⟩
              exact τIndex.injective heq ▸ hi'
            · intro hi'
              exact ⟨i, hi', rfl⟩
          have hsupp : ⟨τIndex i, hi⟩ ∈
                Finset.subtype (fun j => Odd (d j))
                  (Finsupp.mapDomain τIndex a₁.1.2).support ↔
              ⟨τIndex i, hi⟩ ∈
                Finset.subtype (fun j => Odd (d j))
                  (Finsupp.mapDomain τIndex a₂.1.2).support := by
            rw [show Finset.subtype (fun j => Odd (d j))
                  (Finsupp.mapDomain τIndex a₂.1.2).support =
                Finset.subtype (fun j => Odd (d j))
                  (Finsupp.mapDomain τIndex a₁.1.2).support from
              (congrArg Prod.snd hM).symm]
          rw [Finset.mem_subtype] at hsupp
          rw [Finset.mem_subtype] at hsupp
          rw [hτmem] at hsupp
          rw [hτmem] at hsupp
          have hiff : a₁.1.2 i ≠ 0 ↔ a₂.1.2 i ≠ 0 := by
            rw [← Finsupp.mem_support_iff, ← Finsupp.mem_support_iff]
            exact hsupp
          rcases Nat.eq_zero_or_pos (a₁.1.2 i) with h1z | h1p
          · have h2z : a₂.1.2 i = 0 := by
              by_contra h2nz
              exact hiff.mpr h2nz h1z
            rw [h1z, h2z]
          · have h2p : 0 < a₂.1.2 i := pos_of_ne_zero (hiff.mp h1p.ne')
            rw [show a₁.1.2 i = 1 by omega, show a₂.1.2 i = 1 by omega]
        · have hee : Even (d (τIndex i)) := Nat.not_odd_iff_even.mp hi
          have hfst : Finsupp.subtypeDomain (fun j => Even (d j))
                (Finsupp.mapDomain τIndex a₁.1.2) =
              Finsupp.subtypeDomain (fun j => Even (d j))
                (Finsupp.mapDomain τIndex a₂.1.2) :=
            congrArg Prod.fst hM
          have h1 := congrArg (fun f => f ⟨τIndex i, hee⟩) hfst
          simpa [Finsupp.subtypeDomain_apply,
            Finsupp.mapDomain_apply_of_injective τIndex.injective] using h1
      exact Subtype.ext (Prod.ext hu hn)
    have hsumF : HasSum (fun u : C × Idx[d] =>
        Scal[data, coneBulkCoefficient data u.1 u.2 y] * Curve[data, u.1] *
          Word[(fun a => Bulk[data, d, a]), u.2]) y :=
      hasSum_coneBulk_monomials data hfin y
    have hbuild : ∀ (m : {a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ)
        (E : Finset {a : {n : ℕ // 0 < n} // Odd (d a)}),
        (∀ a ∈ m.support, ∃ i, τIndex i = a.val) →
        (∀ a ∈ E, ∃ i, τIndex i = a.val) →
        ∃ n : K →₀ ℕ, (∀ i, Odd (d (τIndex i)) → n i ≤ 1) ∧ Mon[d, τIndex, n] = (m, E) := by
      intro m E hm₀ hE₀
      classical
      let iE : {a // a ∈ E} → K := fun a => Classical.choose (hE₀ a.1 a.2)
      have hiE : ∀ a : {a // a ∈ E}, τIndex (iE a) = a.1.1 :=
        fun a => Classical.choose_spec (hE₀ a.1 a.2)
      have hiEinj : ∀ a b : {a // a ∈ E}, iE a = iE b → a = b := by
        intro a b h
        have hval : a.1.1 = b.1.1 := by rw [← hiE a, ← hiE b, h]
        exact Subtype.ext (Subtype.ext hval)
      let n₁ : K →₀ ℕ := Finsupp.comapDomain τIndex m.extendDomain τIndex.injective.injOn
      let n₂ : K →₀ ℕ := ∑ a : {a // a ∈ E}, Finsupp.single (iE a) 1
      have hn₁_apply : ∀ i, n₁ i = m.extendDomain (τIndex i) := fun i =>
        Finsupp.comapDomain_apply τIndex m.extendDomain τIndex.injective.injOn i
      have hn₂_apply : ∀ i, n₂ i = (Finset.univ.filter fun a : {a // a ∈ E} => iE a = i).card := by
        intro i
        show (∑ a : {a // a ∈ E}, Finsupp.single (iE a) (1 : ℕ)) i = _
        simp only [Finset.sum_apply', Finsupp.single_apply, Finset.sum_boole]
        rfl
      have hfilter_singleton : ∀ a₀ : {a // a ∈ E},
          (Finset.univ.filter fun a : {a // a ∈ E} => iE a = iE a₀) = {a₀} := by
        intro a₀
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hiEinj a a₀ h, fun h => by rw [h]⟩
      have hn₂_self : ∀ a₀ : {a // a ∈ E}, n₂ (iE a₀) = 1 := by
        intro a₀
        rw [hn₂_apply, hfilter_singleton a₀, Finset.card_singleton]
      have hn₂_map : ∀ b : {n : ℕ // 0 < n}, (Finsupp.mapDomain τIndex n₂) b =
          if ∃ a ∈ E, a.val = b then 1 else 0 := by
        intro b
        rw [Finsupp.mapDomain_apply]
        show ∑ i ∈ n₂.support, Finsupp.single (τIndex i) (n₂ i) b = _
        by_cases hb : ∃ a ∈ E, a.val = b
        · obtain ⟨a₀, ha₀, rfl⟩ := hb
          have ha₀mem : iE ⟨a₀, ha₀⟩ ∈ n₂.support :=
            Finsupp.mem_support_iff.mpr (by rw [hn₂_self ⟨a₀, ha₀⟩]; exact one_ne_zero)
          rw [Finset.sum_eq_single_of_mem (iE ⟨a₀, ha₀⟩) ha₀mem ?_, hiE ⟨a₀, ha₀⟩,
            Finsupp.single_eq_same, hn₂_self ⟨a₀, ha₀⟩, if_pos ⟨a₀, ha₀, rfl⟩]
          intro i hi' hne
          rw [Finsupp.single_apply]
          by_cases hτ : τIndex i = a₀.val
          · exact absurd (τIndex.injective (hτ.trans (hiE ⟨a₀, ha₀⟩).symm)) hne
          · rw [if_neg hτ]
        · rw [if_neg hb]
          refine Finset.sum_eq_zero fun i hi' => ?_
          rw [Finsupp.single_apply]
          by_cases hτ : τIndex i = b
          · exfalso
            have hne : n₂ i ≠ 0 := Finsupp.mem_support_iff.mp hi'
            rw [hn₂_apply] at hne
            obtain ⟨a', ha'⟩ := Finset.card_pos.mp (pos_of_ne_zero hne)
            rw [Finset.mem_filter] at ha'
            exact hb ⟨a'.1, a'.2, by rw [← hiE a', ha'.2, hτ]⟩
          · rw [if_neg hτ]
      have hmap_add : ∀ f g : K →₀ ℕ,
          Finsupp.mapDomain τIndex (f + g) =
            Finsupp.mapDomain τIndex f + Finsupp.mapDomain τIndex g := fun f g =>
        Finsupp.mapDomain_add
      have hsub_add : ∀ (f g : {n : ℕ // 0 < n} →₀ ℕ) (P : {n : ℕ // 0 < n} → Prop)
          [DecidablePred P],
          Finsupp.subtypeDomain P (f + g) =
            Finsupp.subtypeDomain P f + Finsupp.subtypeDomain P g := by
        intro f g P _
        ext a
        rw [Finsupp.subtypeDomain_apply, Finsupp.add_apply, Finsupp.add_apply,
          Finsupp.subtypeDomain_apply, Finsupp.subtypeDomain_apply]
      have h1OfEven : ∀ i (hi : Even (d (τIndex i))), n₁ i = m ⟨τIndex i, hi⟩ := by
        intro i hi
        rw [hn₁_apply, Finsupp.extendDomain_apply, dif_pos hi]
      have hOddOfOdd : ∀ i, Odd (d (τIndex i)) → n₁ i = 0 := by
        intro i hi
        rw [hn₁_apply, Finsupp.extendDomain_apply,
          dif_neg (fun he => (Nat.not_even_iff_odd.mpr hi) he)]
      refine ⟨n₁ + n₂, ?_, ?_⟩
      · intro i hi
        rw [Finsupp.add_apply, hOddOfOdd i hi, zero_add, hn₂_apply]
        exact Finset.card_le_one.mpr fun a ha a' ha' =>
          hiEinj a a' ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp ha').2.symm)
      · show (Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τIndex (n₁ + n₂)),
            Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τIndex (n₁ + n₂)).support) =
          (m, E)
        have hEven : Finsupp.subtypeDomain (fun j => Even (d j))
            (Finsupp.mapDomain τIndex (n₁ + n₂)) = m := by
          rw [hmap_add, hsub_add]
          ext a
          rw [Finsupp.add_apply, Finsupp.subtypeDomain_apply, Finsupp.subtypeDomain_apply]
          have h2 : (Finsupp.mapDomain τIndex n₂) a.val = 0 := by
            rw [hn₂_map, if_neg]
            rintro ⟨a₀, -, hb⟩
            exact (Nat.not_even_iff_odd.mpr (hb ▸ a₀.2)) a.2
          rw [h2, add_zero]
          by_cases hr : a.val ∈ Set.range τIndex
          · obtain ⟨i, hi⟩ := hr
            rw [← hi, Finsupp.mapDomain_apply_of_injective τIndex.injective n₁ i,
              h1OfEven i (hi ▸ a.2)]
            congr 1
            exact Subtype.ext hi
          · have h1 : (Finsupp.mapDomain τIndex n₁) a.val = 0 := by
              rw [Finsupp.mapDomain_apply]
              refine Finset.sum_eq_zero fun i _ => ?_
              show Finsupp.single (τIndex i) (n₁ i) a.val = 0
              rw [Finsupp.single_apply]
              by_cases hτ : a.val = τIndex i
              · exact absurd ⟨i, hτ.symm⟩ hr
              · rw [if_neg (fun hc => hτ hc.symm)]
            rw [h1]
            by_cases hma : m a = 0
            · exact hma.symm
            · obtain ⟨i, hi⟩ := hm₀ a (Finsupp.mem_support_iff.mpr hma)
              exact absurd ⟨i, hi⟩ hr
        have hOdd : Finset.subtype (fun j => Odd (d j))
            (Finsupp.mapDomain τIndex (n₁ + n₂)).support = E := by
          ext a
          rw [Finset.mem_subtype]
          constructor
          · intro hmem
            have h1 : (Finsupp.mapDomain τIndex n₁) a.val = 0 := by
              rw [Finsupp.mapDomain_apply]
              refine Finset.sum_eq_zero fun i hi' => ?_
              show Finsupp.single (τIndex i) (n₁ i) a.val = 0
              rw [Finsupp.single_apply]
              by_cases hτ : τIndex i = a.val
              · exfalso
                have hne : n₁ i ≠ 0 := Finsupp.mem_support_iff.mp hi'
                rw [hn₁_apply, Finsupp.extendDomain_apply] at hne
                by_cases he : Even (d (τIndex i))
                · rw [dif_pos he] at hne
                  rw [hτ] at he
                  exact Nat.not_even_iff_odd.mpr a.2 he
                · rw [dif_neg he] at hne
                  exact hne rfl
              · rw [if_neg hτ]
            rw [Finsupp.mem_support_iff, hmap_add, Finsupp.add_apply, h1, zero_add,
              hn₂_map] at hmem
            by_contra hne
            have hne' : ¬ ∃ a₀ ∈ E, a₀.val = a.val := by
              rintro ⟨a₀, ha₀, hb⟩
              rw [Subtype.ext hb] at ha₀
              exact hne ha₀
            rw [if_neg hne'] at hmem
            exact hmem rfl
          · intro haE
            rw [Finsupp.mem_support_iff, hmap_add, Finsupp.add_apply]
            have h1 : (Finsupp.mapDomain τIndex n₁) a.val = 0 := by
              rw [Finsupp.mapDomain_apply]
              refine Finset.sum_eq_zero fun i hi' => ?_
              show Finsupp.single (τIndex i) (n₁ i) a.val = 0
              rw [Finsupp.single_apply]
              by_cases hτ : τIndex i = a.val
              · exfalso
                have hne : n₁ i ≠ 0 := Finsupp.mem_support_iff.mp hi'
                rw [hOddOfOdd i (hτ ▸ a.2)] at hne
                exact hne rfl
              · rw [if_neg hτ]
            rw [h1, zero_add, hn₂_map, if_pos ⟨a, haE, rfl⟩]
            exact one_ne_zero
        rw [hEven, hOdd]
    have hvan : ∀ u : C × Idx[d], u ∉ Set.range Incl →
        (fun u : C × Idx[d] => Scal[data, coneBulkCoefficient data u.1 u.2 y] *
          Curve[data, u.1] * Word[(fun a => Bulk[data, d, a]), u.2]) u = 0 := by
      intro u hu
      obtain ⟨c, m, E⟩ := u
      have hkill : coneBulkCoefficient data c (m, E) y = 0 →
          Scal[data, coneBulkCoefficient data c (m, E) y] * Curve[data, c] *
            Word[(fun a => Bulk[data, d, a]), (m, E)] = 0 := by
        intro h
        rw [h]
        have h0 : Scal[data, (0 : (blowupLaurent ℂ (r : ℤ)).1)] =
            (0 : degreewiseBulkCoordinateCompletion data.quotData) := by
          rw [show Scal[data, (0 : (blowupLaurent ℂ (r : ℤ)).1)] =
              degreewiseCompletionCanonicalMap data.quotData
                ((0 ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1) from rfl,
            TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero]
        rw [h0]
        simp
      by_cases hc : c ∈ Set.range curve
      · obtain ⟨t, ht⟩ := hc
        subst ht
        by_cases h1 : ∃ a ∈ m.support, a.val ∉ Set.range τIndex
        · exact hkill (hy _ _ (Or.inr (Or.inl h1)))
        · by_cases h2 : ∃ a ∈ E, a.val ∉ Set.range τIndex
          · exact hkill (hy _ _ (Or.inr (Or.inr h2)))
          · push_neg at h1 h2
            obtain ⟨n₀, hAllow₀, hMon₀⟩ := hbuild m E
              (fun a ha => h1 a ha) (fun a ha => h2 a ha)
            exact absurd ⟨⟨⟨t, n₀⟩, hAllow₀⟩, Prod.ext rfl hMon₀⟩ hu
      · exact hkill (hy _ _ (Or.inl hc))
    have hgen : ∀ k : {k : ℕ // 0 < k},
        (laurentConeBulkGenerators (if Even (r : ℤ) then -2 else -1) (blowupLaurent ℂ (r : ℤ))
          C degC wt d data).2.2.2 k = Bulk[data, d, k] :=
      fun k => laurentConeBulkGenerators_bulk _ _ _ _ _ _ _ k
    have hiff := Function.Injective.hasSum_iff (g := Incl) (a := y) hInl hvan
    have hIncl : ∀ t : ↥S, Incl t = (curve t.1.1, Mon[d,τIndex,t.1.2]) := fun t => rfl
    have h_eq : ∀ t : ↥S,
        Scal[data, coneBulkCoefficient data (curve t.1.1) Mon[d,τIndex,t.1.2] y] *
            Curve[data, curve t.1.1] *
          Word[(fun a => Bulk[data, d, a]), Mon[d,τIndex,t.1.2]] =
        (if hAllow : (∀ i, Odd (d (τIndex i)) → t.1.2 i ≤ 1)
          then Scal[data, coneBulkCoefficient data (curve t.1.1) Mon[d,τIndex,t.1.2] y]
            * Curve[data, curve t.1.1]
          else 0)
        * ((t.1.2.support.sort).map fun i =>
            (laurentConeBulkGenerators (if Even (r : ℤ) then -2 else -1) (blowupLaurent ℂ (r : ℤ))
              C degC wt d data).2.2.2 (τIndex i) ^ t.1.2 i).prod := by
      intro t
      have hAllow : ∀ i, Odd (d (τIndex i)) → t.1.2 i ≤ 1 := t.2
      have hWord := prod_map_pow_eq_word d τIndex hτ (fun j => Bulk[data, d, j])
        (fun j k hj => bulkGenerator_commute_of_even data j k hj) t.1.2 hAllow
      rw [dif_pos hAllow, ← hWord]
      congr 1
    have hsumS : HasSum (fun t : ↥S =>
        (if hAllow : (∀ i, Odd (d (τIndex i)) → t.1.2 i ≤ 1)
          then Scal[data, coneBulkCoefficient data (curve t.1.1) Mon[d,τIndex,t.1.2] y]
            * Curve[data, curve t.1.1]
          else 0)
        * ((t.1.2.support.sort).map fun i =>
            (laurentConeBulkGenerators (if Even (r : ℤ) then -2 else -1) (blowupLaurent ℂ (r : ℤ))
              C degC wt d data).2.2.2 (τIndex i) ^ t.1.2 i).prod) y := by
      have h1 := hiff.mpr hsumF
      simp only [Function.comp_def, hIncl] at h1
      rw [funext h_eq] at h1
      exact h1
    have hsupp : Function.support (fun t : D × (K →₀ ℕ) =>
        (if hAllow : (∀ i, Odd (d (τIndex i)) → t.2 i ≤ 1)
          then Scal[data, coneBulkCoefficient data (curve t.1) Mon[d,τIndex,t.2] y]
            * Curve[data, curve t.1]
          else 0)
        * ((t.2.support.sort).map fun i =>
            (laurentConeBulkGenerators (if Even (r : ℤ) then -2 else -1) (blowupLaurent ℂ (r : ℤ))
              C degC wt d data).2.2.2 (τIndex i) ^ t.2 i).prod) ⊆ S := by
      intro t ht
      by_contra hnt
      have hnt' : ¬ ∀ i, Odd (d (τIndex i)) → t.2 i ≤ 1 := hnt
      exact ht (by simp only [Function.mem_support, not_not, dif_neg hnt', zero_mul])
    exact (hasSum_subtype_iff_of_support_subset (s := S) hsupp).mp hsumS

end HodgeAtoms
