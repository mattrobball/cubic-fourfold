module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_system
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.triangular

public section

open scoped BigOperators

namespace HodgeAtoms

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

variable {H : Type} [AddCommGroup H] [Module ℂ H] {M : Type} [AddCommMonoid M]
  [Finset.HasAntidiagonal M] (d : {a : ℕ // 0 < a} → ℕ)

/-- The convolution with a kernel is additive in the family. -/
theorem bulkKernelConvolution_add (K : M → BulkIndex[d] → (H →ₗ[ℂ] H))
    (f f' : M → BulkIndex[d] → H) :
    bulkKernelConvolution d K (f + f') = bulkKernelConvolution d K f + bulkKernelConvolution d K f' := by
  refine funext₂ fun q m => ?_
  rw [Pi.add_apply, Pi.add_apply, bulkKernelConvolution_def, bulkKernelConvolution_def,
    bulkKernelConvolution_def]
  simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]

section

variable (wt : M →+ ℝ) (hwt : ∀ q, 0 ≤ wt q) (hwtpos : ∀ q : M, q ≠ 0 → 0 < wt q)
  (hcan : ∀ a b c : M, a + c = b + c → a = b)
  (K : M → BulkIndex[d] → (H →ₗ[ℂ] H)) (hK : K 0 (0, ∅) = LinearMap.id)

include wt hwt hwtpos hcan hK

/-- The convolution with a unipotent kernel is injective on families of coefficients. -/
theorem bulkKernelConvolution_injective : Function.Injective (bulkKernelConvolution d K) := by
  intro f f' hff
  have hsub : bulkKernelConvolution d K (f - f') = 0 := by
    have h := bulkKernelConvolution_add d K (f - f') f'
    rw [sub_add_cancel, hff] at h
    exact right_eq_add.mp h
  refine funext₂ fun q m => sub_eq_zero.mp ?_
  have hv : VanishesBelow d (f - f') q m :=
    (bulkKernelConvolution_vanishesBelow_iff d wt hwt hwtpos hcan K hK (f - f') q m).mp
      (vanishesBelow_intro d fun q' m' _ _ _ => congrFun (congrFun hsub q') m')
  have h := bulkKernelConvolution_lead d hcan K hK (f - f') q m hv
  rw [hsub] at h
  exact h.symm

/-- The convolution with a unipotent kernel is surjective on families of coefficients. -/
theorem bulkKernelConvolution_surjective : Function.Surjective (bulkKernelConvolution d K) := by
  classical
  intro v
  let F : (∀ _ : M × BulkIndex[d], H) →+ (M × BulkIndex[d] → H) :=
    AddMonoidHom.mk' (fun u j => bulkKernelConvolution d K (fun q m => u (q, m)) j.1 j.2)
      fun u u' => funext fun j =>
        congrFun (congrFun (bulkKernelConvolution_add d K (fun q m => u (q, m)) fun q m => u' (q, m))
          j.1) j.2
  have hlead (u : M × BulkIndex[d] → H) (j : M × BulkIndex[d])
      (h : ∀ i : M × BulkIndex[d], ((∃ e, e + i.1 = j.1) ∧ i.2 ≤ j.2 ∧ i ≠ j) → u i = 0) :
      F u j = u j :=
    bulkKernelConvolution_lead d hcan K hK (fun q m => u (q, m)) j.1 j.2
      (vanishesBelow_intro d fun q' m' hq hm hne => h (q', m') ⟨hq, hm, hne⟩)
  obtain ⟨u, hu⟩ := exists_solution_of_wellFounded_triangular
    (bulkIndexBelow_wellFounded d wt hwt hwtpos hcan) (U := fun _ => H) (fun _ => ⊤) F
    (fun _ _ => AddSubgroup.mem_top _) (fun u j h h0 => (hlead u j h).trans h0)
    (fun j v _ => ⟨fun i => if i = j then v else 0, fun i hi => if_neg hi.2.2,
      (hlead (fun i => if i = j then v else 0) j fun i hi => if_neg hi.2.2).trans (if_pos rfl)⟩)
    (fun j => v j.1 j.2) (fun _ => AddSubgroup.mem_top _)
  exact ⟨fun q m => u (q, m), funext₂ fun q m => congrFun hu (q, m)⟩

/-- Leading value of a conjugated shift. Let `g` be the family obtained from `f` by a shift which
is, on the convolution with the kernel, a sum of a map `A` of the value at the same index and of
maps of the values translated by nonzero curve exponents. If `f` vanishes below an index then so
does `g`, and the value of `g` there is `A` of the value of `f`. -/
theorem conjugatedShift_lead (A A₁ A₂ : H →+ H) (a₁ a₂ : M) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (f g : M → BulkIndex[d] → H)
    (hg : ∀ q m, bulkKernelConvolution d K g q m =
      A (bulkKernelConvolution d K f q m) +
        A₁ (curveTranslate a₁ (bulkKernelConvolution d K f) q m) +
        A₂ (curveTranslate a₂ (bulkKernelConvolution d K f) q m))
    (q : M) (m : BulkIndex[d]) (hf : VanishesBelow d f q m) :
    VanishesBelow d g q m ∧ g q m = A (f q m) := by
  have htr (a : M) (ha : a ≠ 0) (q' : M) (m' : BulkIndex[d])
      (h : VanishesBelow d (bulkKernelConvolution d K f) q' m') :
      curveTranslate a (bulkKernelConvolution d K f) q' m' = 0 := by
    by_cases hq : ∃ q'', q'' + a = q'
    · obtain ⟨q'', rfl⟩ := hq
      rw [curveTranslate_add hcan]
      refine h.eq_zero d q'' m' ⟨a, add_comm _ _⟩ le_rfl fun hcon => ha ?_
      have h1 : q'' = q'' + a := congrArg Prod.fst hcon
      exact hcan a 0 q'' (by rw [zero_add, add_comm]; exact h1.symm)
    · exact curveTranslate_eq_zero _ _ _ _ hq
  have hval (q' : M) (m' : BulkIndex[d]) (h : VanishesBelow d f q' m') :
      bulkKernelConvolution d K g q' m' = A (f q' m') := by
    have h' := (bulkKernelConvolution_vanishesBelow_iff d wt hwt hwtpos hcan K hK f q' m').mpr h
    rw [hg, htr a₁ ha₁ q' m' h', htr a₂ ha₂ q' m' h', map_zero, map_zero, add_zero, add_zero,
      bulkKernelConvolution_lead d hcan K hK f q' m' h]
  have hv : VanishesBelow d g q m :=
    (bulkKernelConvolution_vanishesBelow_iff d wt hwt hwtpos hcan K hK g q m).mp
      (vanishesBelow_intro d fun q' m' hq hm hne => by
        rw [hval q' m' (hf.of_le d wt hwt hwtpos hcan hq hm), hf.eq_zero d q' m' hq hm hne,
          map_zero])
  exact ⟨hv, (bulkKernelConvolution_lead d hcan K hK g q m hv).symm.trans (hval q m hf)⟩

/-- Divisibility of a conjugated inverse shift. In the situation of the leading value, with
translations by `a` and by `b + a`, suppose the value map `A` kills the kernel at every curve
exponent which is not a translate by `a`, on a set `E` containing the values of `f`. Then `g` is the
translate by `a` of a family `s`; and if `f` vanishes below an index then so does `s`, whose value
there is `A` of the kernel at `a` applied to the value of `f`, plus `A₁` of the value of `f`. -/
theorem conjugatedShift_divisible (A A₁ A₂ : H →+ H) (a b : M) (hb : b ≠ 0) (E : Set H)
    (hE : ∀ v ∈ E, ∀ e μ, (¬ ∃ e', e' + a = e) → A (K e μ v) = 0)
    (f g : M → BulkIndex[d] → H) (hfE : ∀ q m, f q m ∈ E)
    (hg : ∀ q m, bulkKernelConvolution d K g q m =
      A (bulkKernelConvolution d K f q m) +
        A₁ (curveTranslate a (bulkKernelConvolution d K f) q m) +
        A₂ (curveTranslate (b + a) (bulkKernelConvolution d K f) q m)) :
    ∃ s : M → BulkIndex[d] → H, g = curveTranslate a s ∧
      ∀ q m, VanishesBelow d f q m →
        VanishesBelow d s q m ∧ s q m = A (K a (0, ∅) (f q m)) + A₁ (f q m) := by
  have hzero (q : M) (m : BulkIndex[d]) (h : ¬ ∃ q', q' + a = q) :
      bulkKernelConvolution d K g q m = 0 := by
    rw [hg, curveTranslate_eq_zero a _ q m h, curveTranslate_eq_zero (b + a) _ q m
      (fun ⟨q', hq'⟩ => h ⟨q' + b, (add_assoc _ _ _).trans hq'⟩), map_zero, map_zero, add_zero,
      add_zero]
    refine bulkKernelConvolution_map_eq_zero d A K f q m fun e q' μ m' he _ =>
      hE _ (hfE q' m') e μ fun ⟨e', he'⟩ => h ⟨e' + q', ?_⟩
    rw [← he, ← he', add_right_comm]
  obtain ⟨s, hs⟩ := bulkKernelConvolution_surjective d wt hwt hwtpos hcan K hK
    fun q m => bulkKernelConvolution d K g (q + a) m
  refine ⟨s, bulkKernelConvolution_injective d wt hwt hwtpos hcan K hK ?_, ?_⟩
  · rw [bulkKernelConvolution_translate d hcan, hs]
    refine funext₂ fun q m => ?_
    by_cases h : ∃ q', q' + a = q
    · obtain ⟨q', rfl⟩ := h
      rw [curveTranslate_add hcan]
    · rw [curveTranslate_eq_zero a _ q m h, hzero q m h]
  · have hval (q : M) (m : BulkIndex[d]) (h : VanishesBelow d f q m) :
        bulkKernelConvolution d K s q m = A (K a (0, ∅) (f q m)) + A₁ (f q m) := by
      have h' := (bulkKernelConvolution_vanishesBelow_iff d wt hwt hwtpos hcan K hK f q m).mpr h
      have h1 : A (bulkKernelConvolution d K f (q + a) m) = A (K a (0, ∅) (f q m)) := by
        rw [add_comm q a]
        refine bulkKernelConvolution_map_eq_single d A hcan K f a q m fun e q' μ m' he hm hne => ?_
        by_cases hea : ∃ e', e' + a = e
        · obtain ⟨e', rfl⟩ := hea
          have he' : e' + q' = q := hcan _ _ a (by rw [add_right_comm, he, add_comm])
          rw [h.eq_zero d q' m' ⟨e', he'⟩ hm fun hcon => hne.elim (fun h => h (congrArg Prod.fst hcon))
            (fun h => h (congrArg Prod.snd hcon)), map_zero, map_zero]
        · exact hE _ (hfE q' m') e μ hea
      have h2 : curveTranslate (b + a) (bulkKernelConvolution d K f) (q + a) m = 0 := by
        by_cases hq : ∃ q', q' + (b + a) = q + a
        · obtain ⟨q', hq'⟩ := hq
          have hq'' : q' + b = q := hcan _ _ a ((add_assoc _ _ _).trans hq')
          rw [← hq', curveTranslate_add hcan]
          refine h'.eq_zero d q' m ⟨b, (add_comm _ _).trans hq''⟩ le_rfl fun hcon => hb ?_
          have h3 : q' = q := congrArg Prod.fst hcon
          exact hcan b 0 q' (by rw [zero_add, add_comm, hq'', h3])
        · exact curveTranslate_eq_zero _ _ _ _ hq
      have h3 : bulkKernelConvolution d K s q m = bulkKernelConvolution d K g (q + a) m :=
        congrFun (congrFun hs q) m
      rw [h3, hg, h1, h2, curveTranslate_add hcan, map_zero, add_zero,
        bulkKernelConvolution_lead d hcan K hK f q m h]
    intro q m h
    have hv : VanishesBelow d s q m :=
      (bulkKernelConvolution_vanishesBelow_iff d wt hwt hwtpos hcan K hK s q m).mp
        (vanishesBelow_intro d fun q' m' hq hm hne => by
          rw [hval q' m' (h.of_le d wt hwt hwtpos hcan hq hm), h.eq_zero d q' m' hq hm hne, map_zero,
            map_zero, map_zero, add_zero])
    exact ⟨hv, (bulkKernelConvolution_lead d hcan K hK s q m hv).symm.trans (hval q m h)⟩

omit wt hwt hwtpos hK in
/-- A conjugated shift commutes with the translations of the curve exponents. -/
theorem conjugatedShift_translate (A A₁ A₂ : H →+ H) (a₁ a₂ a : M)
    (f g : M → BulkIndex[d] → H)
    (hg : ∀ q m, bulkKernelConvolution d K g q m =
      A (bulkKernelConvolution d K f q m) +
        A₁ (curveTranslate a₁ (bulkKernelConvolution d K f) q m) +
        A₂ (curveTranslate a₂ (bulkKernelConvolution d K f) q m)) (q : M) (m : BulkIndex[d]) :
    bulkKernelConvolution d K (curveTranslate a g) q m =
      A (bulkKernelConvolution d K (curveTranslate a f) q m) +
        A₁ (curveTranslate a₁ (bulkKernelConvolution d K (curveTranslate a f)) q m) +
        A₂ (curveTranslate a₂ (bulkKernelConvolution d K (curveTranslate a f)) q m) := by
  rw [bulkKernelConvolution_translate d hcan, bulkKernelConvolution_translate d hcan,
    curveTranslate_comm hcan a₁ a, curveTranslate_comm hcan a₂ a]
  by_cases h : ∃ q', q' + a = q
  · obtain ⟨q', rfl⟩ := h
    simp only [curveTranslate_add hcan]
    exact hg q' m
  · simp only [curveTranslate_eq_zero a _ q m h, map_zero, add_zero]

end

end HodgeAtoms
