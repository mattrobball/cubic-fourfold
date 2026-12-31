module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkProfile
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkProfile.apply.api
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open scoped Classical

namespace HodgeAtoms

/-- The number of positions of a tuple whose label does not lie in `S` is the sum of the
multiplicities of the labels outside `S`. -/
theorem card_filter_notMem_eq_sum {J : Type*} [Fintype J] [LinearOrder J]
    {m : ℕ} (S : Finset J) (I : J → ℕ) (ℓ : Fin m → J) (hℓ : bulkProfile ℓ = I) :
    (Finset.univ.filter (fun a : Fin m => ℓ a ∉ S)).card =
      ∑ j : J, if j ∈ S then 0 else I j := by
  classical
  have hcount_ofFn : ∀ j : J, (List.ofFn ℓ).count j = bulkProfile ℓ j := by
    intro j
    rw [List.count_ofFn, bulkProfile_apply]
  have hlen_filter : ∀ (p : J → Prop) [DecidablePred p] (l : List J),
      (l.filter (fun j => decide (p j))).length =
        ∑ j : J, if p j then l.count j else 0 := by
    intro p _ l
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hcount : ∀ j : J, (x :: xs).count j = xs.count j + (if j = x then 1 else 0) := by
        intro j
        by_cases h : j = x
        · subst h
          rw [List.count_cons_self]
          simp
        · rw [List.count_cons_of_ne (Ne.symm h)]
          simp [h]
      have hdelta : (∑ j : J, if p j then (if j = x then (1 : ℕ) else 0) else 0) =
          if p x then 1 else 0 := by
        rw [Finset.sum_eq_single x]
        · by_cases hp : p x <;> simp [hp]
        · intro j _ hj
          by_cases hp : p j <;> simp [hp, hj]
        · intro hx
          exact absurd (Finset.mem_univ x) hx
      have hR : (∑ j : J, if p j then (x :: xs).count j else 0) =
          (∑ j : J, if p j then xs.count j else 0) + (if p x then 1 else 0) := by
        rw [← hdelta, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [hcount j]
        by_cases hp : p j <;> simp [hp]
      by_cases hp : p x
      · have hf : List.filter (fun j => decide (p j)) (x :: xs) =
            x :: List.filter (fun j => decide (p j)) xs := by
          simp [hp]
        rw [hf, List.length_cons, ih, hR]
        simp [hp]
      · have hf : List.filter (fun j => decide (p j)) (x :: xs) =
            List.filter (fun j => decide (p j)) xs := by
          simp [hp]
        rw [hf, ih, hR]
        simp [hp]
  have h1 : (Finset.univ.filter (fun a : Fin m => ℓ a ∉ S)).card =
      (List.ofFn ℓ).countP (fun j => decide (j ∉ S)) := by
    rw [List.countP_ofFn]
    congr 1
  rw [h1, List.countP_eq_length_filter, hlen_filter (fun j => j ∉ S) (List.ofFn ℓ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcount_ofFn j]
  by_cases hj : j ∈ S
  · simp [hj]
  · simp [hj, hℓ]

/-- The tuple obtained from `ℓ` by deleting the entries whose labels lie in `S`, keeping the
remaining entries in their original order, with an explicit target length `m'`. -/
noncomputable def restrictTupleAt {J : Type*} [Fintype J] [LinearOrder J]
    (S : Finset J) {m m' : ℕ} (ℓ : Fin m → J)
    (hcard : (Finset.univ.filter (fun a : Fin m => ℓ a ∉ S)).card = m') :
    Fin m' → J :=
  fun i => ℓ ((Finset.univ.filter (fun a : Fin m => ℓ a ∉ S)).orderEmbOfFin hcard i)

/-- Deleting the entries in `S` from a tuple leaves the profile with the `S`-labels set to
zero. -/
theorem bulkProfile_restrictTupleAt {J : Type*} [Fintype J] [LinearOrder J]
    (S : Finset J) (I : J → ℕ) {m m' : ℕ} (ℓ : Fin m → J)
    (hℓ : bulkProfile ℓ = I)
    (hcard : (Finset.univ.filter (fun a : Fin m => ℓ a ∉ S)).card = m') :
    bulkProfile (restrictTupleAt S ℓ hcard) = fun j => if j ∈ S then 0 else I j := by
  classical
  let A : Finset (Fin m) := Finset.univ.filter (fun a : Fin m => ℓ a ∉ S)
  have hA : A.card = m' := hcard
  have hrt : ∀ i : Fin m', restrictTupleAt S ℓ hcard i = ℓ (A.orderEmbOfFin hA i) := by
    intro i
    rfl
  funext j
  rw [bulkProfile_apply]
  by_cases hj : j ∈ S
  · have hzero : (if j ∈ S then 0 else I j) = 0 := by simp [hj]
    rw [hzero]
    refine Finset.card_eq_zero.mpr ?_
    rw [Finset.filter_eq_empty_iff]
    intro i _
    rw [hrt i]
    have hmem := Finset.orderEmbOfFin_mem A hA i
    have hmem' : ℓ (A.orderEmbOfFin hA i) ∉ S := (Finset.mem_filter.mp hmem).2
    exact fun hEq => hmem' (hEq ▸ hj)
  · have hR : (if j ∈ S then 0 else I j) = I j := by simp [hj]
    rw [hR, ← congrFun hℓ j, bulkProfile_apply]
    refine Finset.card_bij (fun i _ => A.orderEmbOfFin hA i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h := (Finset.mem_filter.mp hi).2
      rw [hrt i] at h
      exact h
    · intro i₁ _ i₂ _ h
      have hv := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := A) (h := hA) (h' := hA)).mp h
      exact Fin.ext hv
    · intro a ha
      have hℓa : ℓ a = j := (Finset.mem_filter.mp ha).2
      have haA : a ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hmemS
        exact hj (hℓa ▸ hmemS)
      let i : Fin m' := (A.orderIsoOfFin hA).symm ⟨a, haA⟩
      have hiEmb : A.orderEmbOfFin hA i = a := by
        rw [← Finset.coe_orderIsoOfFin_apply A hA i]
        simp [i]
      have hiSrc : i ∈ Finset.univ.filter
          (fun i : Fin m' => restrictTupleAt S ℓ hcard i = j) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hrt i, hiEmb, hℓa]
      exact ⟨i, hiSrc, hiEmb⟩

/-- Deleting the label `t` and then `S` (with `t ∉ S`) is the same as deleting
`insert t S`. -/
theorem restrictTupleAt_insert {J : Type*} [Fintype J] [LinearOrder J]
    (S : Finset J) {t : J} (ht : t ∉ S) (I : J → ℕ) {m m1 m' : ℕ}
    (ℓ : Fin m → J) (hℓ : bulkProfile ℓ = I)
    (hcard_t : (Finset.univ.filter (fun a : Fin m => ℓ a ∉ ({t} : Finset J))).card = m1)
    (hcard' : (Finset.univ.filter (fun a : Fin m1 =>
        restrictTupleAt {t} ℓ hcard_t a ∉ S)).card = m')
    (hcard_ins : (Finset.univ.filter (fun a : Fin m => ℓ a ∉ insert t S)).card = m') :
    restrictTupleAt (insert t S) ℓ hcard_ins =
      restrictTupleAt S (restrictTupleAt {t} ℓ hcard_t) hcard' := by
  classical
  let P : Finset (Fin m) := Finset.univ.filter (fun a : Fin m => ℓ a ∉ ({t} : Finset J))
  let A : Finset (Fin m) := Finset.univ.filter (fun a : Fin m => ℓ a ∉ insert t S)
  let B : Finset (Fin m1) := Finset.univ.filter (fun a : Fin m1 =>
    restrictTupleAt {t} ℓ hcard_t a ∉ S)
  have hP : P.card = m1 := hcard_t
  have hA : A.card = m' := hcard_ins
  have hB : B.card = m' := hcard'
  have hPval : ∀ b : Fin m1, restrictTupleAt {t} ℓ hcard_t b =
      ℓ (P.orderEmbOfFin hP b) := by
    intro b
    rfl
  have hvals : ∀ i : Fin m', P.orderEmbOfFin hP (B.orderEmbOfFin hB i) ∈ A := by
    intro i
    have hBmem := Finset.orderEmbOfFin_mem B hB i
    have hBneS : restrictTupleAt {t} ℓ hcard_t (B.orderEmbOfFin hB i) ∉ S :=
      (Finset.mem_filter.mp hBmem).2
    have hPmem := Finset.orderEmbOfFin_mem P hP (B.orderEmbOfFin hB i)
    have hPneT : ℓ (P.orderEmbOfFin hP (B.orderEmbOfFin hB i)) ∉ ({t} : Finset J) :=
      (Finset.mem_filter.mp hPmem).2
    have hval : ℓ (P.orderEmbOfFin hP (B.orderEmbOfFin hB i)) =
        restrictTupleAt {t} ℓ hcard_t (B.orderEmbOfFin hB i) := (hPval _).symm
    change P.orderEmbOfFin hP (B.orderEmbOfFin hB i) ∈
      Finset.univ.filter (fun a : Fin m => ℓ a ∉ insert t S)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    rcases Finset.mem_insert.mp hmem with hEq | hS
    · exact hPneT (Finset.mem_singleton.mpr hEq)
    · exact hBneS (hval ▸ hS)
  have hfun : (fun i : Fin m' => P.orderEmbOfFin hP (B.orderEmbOfFin hB i)) =
      A.orderEmbOfFin hA := by
    apply Finset.orderEmbOfFin_unique
    · exact hvals
    · exact (P.orderEmbOfFin hP).strictMono.comp (B.orderEmbOfFin hB).strictMono
  funext i
  have hL : restrictTupleAt (insert t S) ℓ hcard_ins i = ℓ (A.orderEmbOfFin hA i) := rfl
  have hR : restrictTupleAt S (restrictTupleAt {t} ℓ hcard_t) hcard' i =
      restrictTupleAt {t} ℓ hcard_t (B.orderEmbOfFin hB i) := rfl
  rw [hL, hR, hPval]
  exact congrArg ℓ (congrFun hfun i).symm


/-- Inserting copies of one label `t` into tuples over the other labels: each reduced tuple
of length `m'` has `Nat.choose m m'` preimages among the tuples of profile `I` whose
reduced tuple is obtained by deleting `t`. -/
theorem sum_interleavings_insert
    {J : Type*} [Fintype J] [LinearOrder J]
    (t : J) (n : ℕ) (I' : J → ℕ)
    (I Ired : J → ℕ)
    (hI : I = fun j => if j = t then n else I' j)
    (hIred : ∀ j, Ired j = if j ∈ ({t} : Finset J) then 0 else I j)
    (m m' : ℕ) (hm : m = ∑ j : J, I j) (hm' : m' = ∑ j : J, Ired j)
    (hcard : ∀ (ℓ : Fin m → J), bulkProfile ℓ = I →
      (Finset.univ.filter (fun a : Fin m => ℓ a ∉ ({t} : Finset J))).card = m')
    (F : (Fin m' → J) → ℂ) :
    (∑ ℓ : {ℓ : Fin m → J // bulkProfile ℓ = I},
        F (restrictTupleAt {t} ℓ.1 (hcard ℓ.1 ℓ.2)))
      = (Nat.choose m m' : ℂ) *
        ∑ lam : {lam : Fin m' → J // bulkProfile lam = Ired}, F lam.1 := by
  classical
  have hIapply : ∀ j : J, I j = if j = t then n else I' j := fun j => by rw [hI]
  have hm_add : m = m' + n := by
    have hIred' : Ired = fun j => if j = t then 0 else I' j := by
      funext j
      rw [hIred j]
      by_cases hj : j = t
      · subst j
        simp
      · simp [hIapply, hj]
    have hm'eq : m' = ∑ j : J, if j = t then 0 else I' j := by
      rw [hm', hIred']
    have hmeq : m = ∑ j : J, if j = t then n else I' j := by
      rw [hm]
      exact Finset.sum_congr rfl fun j _ => hIapply j
    rw [hmeq, hm'eq]
    calc ∑ j : J, (if j = t then n else I' j)
        = ∑ j : J, ((if j = t then n else 0) + (if j = t then 0 else I' j)) := by
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : j = t <;> simp [hj]
      _ = (∑ j : J, if j = t then n else 0) +
            ∑ j : J, (if j = t then 0 else I' j) := by
            rw [Finset.sum_add_distrib]
      _ = n + ∑ j : J, (if j = t then 0 else I' j) := by
            have ht : (∑ j : J, if j = t then n else 0) = n := by
              rw [Finset.sum_eq_single t]
              · simp
              · intro j _ hj
                simp [hj]
              · intro h
                exact absurd (Finset.mem_univ t) h
            rw [ht]
      _ = (∑ j : J, if j = t then 0 else I' j) + n := by omega
  let Tty := {ℓ : Fin m → J // bulkProfile ℓ = I}
  let Lty := {lam : Fin m' → J // bulkProfile lam = Ired}
  let Aty := {A : Finset (Fin m) // A.card = m'}
  let Apre (ℓ : Tty) : Finset (Fin m) :=
    Finset.univ.filter (fun a : Fin m => ℓ.1 a ∉ ({t} : Finset J))
  have hred_len : ∀ ℓ : Tty, (Apre ℓ).card = m' := fun ℓ => hcard ℓ.1 ℓ.2
  have hrt : ∀ (ℓ : Tty) (i : Fin m'),
      restrictTupleAt {t} ℓ.1 (hcard ℓ.1 ℓ.2) i =
        ℓ.1 ((Apre ℓ).orderEmbOfFin (hcard ℓ.1 ℓ.2) i) := by
    intro ℓ i
    rfl
  have hlam_profile : ∀ ℓ : Tty,
      bulkProfile (restrictTupleAt {t} ℓ.1 (hcard ℓ.1 ℓ.2)) = Ired := by
    intro ℓ
    rw [bulkProfile_restrictTupleAt ({t} : Finset J) I ℓ.1 ℓ.2 (hcard ℓ.1 ℓ.2)]
    funext j
    exact (hIred j).symm
  have hlam_ne_t : ∀ (lam : Lty) (i : Fin m'), lam.1 i ≠ t := by
    intro lam i hi
    have h0 : bulkProfile lam.1 t = 0 := by
      rw [lam.2, hIred t]
      simp
    rw [bulkProfile_apply] at h0
    have hpos : 0 < (Finset.univ.filter fun a : Fin m' => lam.1 a = t).card := by
      refine Finset.card_pos.mpr ⟨i, ?_⟩
      simp [hi]
    omega
  let fillTuple (A : Aty) (lam : Lty) : Fin m → J :=
    fun a => if ha : a ∈ A.1 then
      lam.1 ((A.1.orderIsoOfFin A.2).symm ⟨a, ha⟩) else t
  have hfill_profile : ∀ (A : Aty) (lam : Lty), bulkProfile (fillTuple A lam) = I := by
    intro A lam
    funext j
    rw [bulkProfile_apply]
    by_cases hj : j = t
    · subst j
      have hfilter_eq : (Finset.univ.filter fun a : Fin m => fillTuple A lam a = t) =
          Finset.univ \ A.1 := by
        ext a
        rw [Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · intro h
          refine ⟨Finset.mem_univ _, ?_⟩
          intro ha
          have h' := h.2
          simp only [fillTuple] at h'
          simp [ha] at h'
          exact hlam_ne_t lam _ h'
        · intro h
          have ha : a ∉ A.1 := h.2
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [fillTuple]
          simp [ha]
      rw [hfilter_eq, Finset.card_univ_sdiff, Fintype.card_fin, A.2]
      have hsub : m - m' = n := by omega
      have hIt : I t = n := by rw [hIapply t]; simp
      rw [hsub, hIt]
    · have hIredj : Ired j = I j := by
        rw [hIred j]
        simp [hj]
      have hIj_eq : I j = (Finset.univ.filter fun i : Fin m' => lam.1 i = j).card := by
        rw [← hIredj, ← congrFun lam.2 j, bulkProfile_apply]
      rw [hIj_eq]
      have hmem_of : ∀ a : Fin m, fillTuple A lam a = j → a ∈ A.1 := by
        intro a hval
        by_contra ha
        simp only [fillTuple] at hval
        simp [ha] at hval
        exact hj hval.symm
      refine Finset.card_bij
        (fun a ha => (A.1.orderIsoOfFin A.2).symm
          ⟨a, hmem_of a (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_
      · intro a ha
        have hval := (Finset.mem_filter.mp ha).2
        have hmem := hmem_of a hval
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hfill : fillTuple A lam a =
            lam.1 ((A.1.orderIsoOfFin A.2).symm ⟨a, hmem⟩) := by
          simp only [fillTuple]
          simp [hmem]
        rw [← hfill, hval]
      · intro a₁ _ a₂ _ h
        have hv := congrArg
          (fun i : Fin m' => ((A.1.orderIsoOfFin A.2) i).1) h
        simpa using hv
      · intro i hi
        have hlami : lam.1 i = j := (Finset.mem_filter.mp hi).2
        refine ⟨((A.1.orderIsoOfFin A.2) i).1, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hmem : ((A.1.orderIsoOfFin A.2) i).1 ∈ A.1 :=
            ((A.1.orderIsoOfFin A.2) i).2
          have hfill : fillTuple A lam ((A.1.orderIsoOfFin A.2) i).1 = lam.1 i := by
            simp only [fillTuple]
            simp only [hmem, dif_pos]
            rw [show (A.1.orderIsoOfFin A.2).symm
                ⟨((A.1.orderIsoOfFin A.2) i).1, hmem⟩ = i by
              have hsub : (⟨((A.1.orderIsoOfFin A.2) i).1, hmem⟩ : A.1) =
                  (A.1.orderIsoOfFin A.2) i := by
                apply Subtype.ext
                rfl
              rw [hsub]
              exact (A.1.orderIsoOfFin A.2).symm_apply_apply i]
          rw [hfill, hlami]
        · change (A.1.orderIsoOfFin A.2).symm ((A.1.orderIsoOfFin A.2) i) = i
          exact (A.1.orderIsoOfFin A.2).symm_apply_apply i
  let Aof (ℓ : Tty) : Aty :=
    ⟨Apre ℓ, hcard ℓ.1 ℓ.2⟩
  let r (ℓ : Tty) : Lty :=
    ⟨restrictTupleAt {t} ℓ.1 (hcard ℓ.1 ℓ.2), hlam_profile ℓ⟩
  let fill (p : Aty × Lty) : Tty :=
    ⟨fillTuple p.1 p.2, hfill_profile p.1 p.2⟩
  have hAof_fill : ∀ (A : Aty) (lam : Lty), Aof (fill (A, lam)) = A := by
    intro A lam
    apply Subtype.ext
    change (Finset.univ.filter (fun a : Fin m => fillTuple A lam a ∉ ({t} : Finset J))) = A.1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hne
      by_contra ha
      exact hne (by simp only [fillTuple]; simp [ha])
    · intro ha
      have hfill : fillTuple A lam a = lam.1 ((A.1.orderIsoOfFin A.2).symm ⟨a, ha⟩) := by
        simp only [fillTuple]
        simp [ha]
      rw [hfill]
      exact hlam_ne_t lam _
  have hr_fill : ∀ (A : Aty) (lam : Lty), r (fill (A, lam)) = lam := by
    intro A lam
    apply Subtype.ext
    funext i
    let ℓ : Tty := fill (A, lam)
    have hS : Apre ℓ = A.1 := by
      have h := congrArg Subtype.val (hAof_fill A lam)
      simpa only [Aof, Apre, ℓ, fill] using h
    have hEmb : (Apre ℓ).orderEmbOfFin
        (hcard ℓ.1 ℓ.2) i =
        A.1.orderEmbOfFin A.2 i := by
      have hunique : (fun j : Fin m' =>
          (Apre ℓ).orderEmbOfFin (hcard ℓ.1 ℓ.2) j) =
          A.1.orderEmbOfFin A.2 := by
        apply Finset.orderEmbOfFin_unique
        · intro j
          rw [← hS]
          exact Finset.orderEmbOfFin_mem (Apre ℓ) _ j
        · exact ((Apre ℓ).orderEmbOfFin (hcard ℓ.1 ℓ.2)).strictMono
      exact congrFun hunique i
    show restrictTupleAt {t} ℓ.1 (hcard ℓ.1 ℓ.2) i = lam.1 i
    rw [hrt ℓ i, hEmb]
    have hmem : A.1.orderEmbOfFin A.2 i ∈ A.1 :=
      Finset.orderEmbOfFin_mem A.1 A.2 i
    change fillTuple A lam (A.1.orderEmbOfFin A.2 i) = lam.1 i
    simp only [fillTuple]
    simp only [hmem, dif_pos]
    have hsymm : (A.1.orderIsoOfFin A.2).symm ⟨A.1.orderEmbOfFin A.2 i, hmem⟩ = i := by
      have hsub : (⟨A.1.orderEmbOfFin A.2 i, hmem⟩ : A.1) =
          (A.1.orderIsoOfFin A.2) i := by
        apply Subtype.ext
        exact (Finset.coe_orderIsoOfFin_apply A.1 A.2 i).symm
      rw [hsub]
      exact (A.1.orderIsoOfFin A.2).symm_apply_apply i
    exact congrArg lam.1 hsymm
  have hleft : ∀ ℓ : Tty, fill (Aof ℓ, r ℓ) = ℓ := by
    intro ℓ
    apply Subtype.ext
    funext a
    let A := Aof ℓ
    let lam := r ℓ
    by_cases ha : a ∈ A.1
    · change fillTuple A lam a = ℓ.1 a
      simp only [fillTuple]
      simp only [ha, dif_pos]
      have hlamval : lam.1 = restrictTupleAt {t} ℓ.1 (hcard ℓ.1 ℓ.2) := rfl
      rw [hlamval]
      rw [show restrictTupleAt {t} ℓ.1 (hcard ℓ.1 ℓ.2)
          ((A.1.orderIsoOfFin A.2).symm ⟨a, ha⟩) = ℓ.1 a by
        rw [hrt ℓ ((A.1.orderIsoOfFin A.2).symm ⟨a, ha⟩)]
        congr 1
        rw [← Finset.coe_orderIsoOfFin_apply A.1 A.2 ((A.1.orderIsoOfFin A.2).symm ⟨a, ha⟩)]
        simp]
    · change fillTuple A lam a = ℓ.1 a
      simp only [fillTuple]
      simp only [ha, dif_neg, not_false_eq_true]
      have hmem : a ∉ Apre ℓ := by
        simpa only [A, Aof] using ha
      simp only [Apre, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, not_not] at hmem
      exact hmem.symm
  have hright : ∀ p : Aty × Lty, (Aof (fill p), r (fill p)) = p := by
    intro p
    refine Prod.ext ?_ ?_
    · exact hAof_fill p.1 p.2
    · exact hr_fill p.1 p.2
  let e : Tty ≃ Aty × Lty :=
    { toFun := fun ℓ => (Aof ℓ, r ℓ)
      invFun := fill
      left_inv := hleft
      right_inv := hright }
  have hcardAty : Fintype.card Aty = Nat.choose m m' := by
    change Fintype.card {A : Finset (Fin m) // A.card = m'} = Nat.choose m m'
    rw [Fintype.card_subtype]
    rw [show (Finset.univ.filter (fun A : Finset (Fin m) => A.card = m'))
        = Finset.powersetCard m' Finset.univ by
      ext A
      simp [Finset.mem_powersetCard]]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc (∑ ℓ : Tty, F (restrictTupleAt {t} ℓ.1 (hcard ℓ.1 ℓ.2)))
      = ∑ ℓ : Tty, F (r ℓ).1 := rfl
    _ = ∑ p : Aty × Lty, F p.2.1 := by
        refine Fintype.sum_equiv e
          (fun ℓ : Tty => F (r ℓ).1)
          (fun p : Aty × Lty => F p.2.1) ?_
        intro ℓ
        rfl
    _ = ∑ A : Aty, ∑ lam : Lty, F lam.1 := by
        rw [Fintype.sum_prod_type]
    _ = (Fintype.card Aty : ℂ) * ∑ lam : Lty, F lam.1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Nat.choose m m' : ℂ) *
        ∑ lam : {lam : Fin m' → J // bulkProfile lam = Ired}, F lam.1 := by
        rw [hcardAty]
/-- Average over all ordered tuples of profile `I`: deleting the labels in `S` averages
`F` over the reduced tuples with profile `Ired`, with the interleaving factor. -/
theorem sum_interleavings
    {J : Type*} [Fintype J] [LinearOrder J]
    (S : Finset J) (I Ired : J → ℕ)
    (hIred : ∀ j, Ired j = if j ∈ S then 0 else I j)
    (m m' : ℕ) (hm : m = ∑ j : J, I j) (hm' : m' = ∑ j : J, Ired j)
    (hcard : ∀ (ℓ : Fin m → J), bulkProfile ℓ = I →
      (Finset.univ.filter (fun a : Fin m => ℓ a ∉ S)).card = m')
    (F : (Fin m' → J) → ℂ) :
    (∑ ℓ : {ℓ : Fin m → J // bulkProfile ℓ = I},
        F (restrictTupleAt S ℓ.1 (hcard ℓ.1 ℓ.2)))
      = ((m.factorial : ℂ) / ((m'.factorial : ℂ) * ∏ j ∈ S, ((I j).factorial : ℂ))) *
        ∑ lam : {lam : Fin m' → J // bulkProfile lam = Ired}, F lam.1 := by
  classical
  revert I Ired hIred m m' hm hm' hcard F
  induction S using Finset.induction_on with
  | empty =>
      intro I Ired hIred m m' hm hm' hcard F
      have hIred_eq : Ired = I := by
        funext j
        rw [hIred j]
        simp
      subst Ired
      subst m
      subst m'
      have hrt_empty : ∀ ℓ : {ℓ : Fin (∑ j : J, I j) → J // bulkProfile ℓ = I},
          restrictTupleAt (∅ : Finset J) ℓ.1 (hcard ℓ.1 ℓ.2) = ℓ.1 := by
        intro ℓ
        funext i
        have hA_mem : ∀ a : Fin (∑ j : J, I j), a ∈
            Finset.univ.filter
              (fun a : Fin (∑ j : J, I j) => ℓ.1 a ∉ (∅ : Finset J)) := by
          intro a
          simp
        have hfun : (fun x : Fin (∑ j : J, I j) => x) =
            (Finset.univ.filter
              (fun a : Fin (∑ j : J, I j) => ℓ.1 a ∉ (∅ : Finset J))).orderEmbOfFin
              (hcard ℓ.1 ℓ.2) := by
          apply Finset.orderEmbOfFin_unique
          · exact hA_mem
          · exact strictMono_id
        have hi : i = (Finset.univ.filter
            (fun a : Fin (∑ j : J, I j) => ℓ.1 a ∉ (∅ : Finset J))).orderEmbOfFin
            (hcard ℓ.1 ℓ.2) i := congrFun hfun i
        change ℓ.1 ((Finset.univ.filter
            (fun a : Fin (∑ j : J, I j) => ℓ.1 a ∉ (∅ : Finset J))).orderEmbOfFin
            (hcard ℓ.1 ℓ.2) i) = ℓ.1 i
        rw [← hi]
      have hsum_eq : (∑ ℓ : {ℓ : Fin (∑ j : J, I j) → J // bulkProfile ℓ = I},
          F (restrictTupleAt (∅ : Finset J) ℓ.1 (hcard ℓ.1 ℓ.2))) =
          ∑ ℓ : {ℓ : Fin (∑ j : J, I j) → J // bulkProfile ℓ = I}, F ℓ.1 := by
        apply Finset.sum_congr rfl
        intro ℓ _
        rw [hrt_empty ℓ]
      rw [hsum_eq, Finset.prod_empty, mul_one]
      have hfac : ((∑ j : J, I j).factorial : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (∑ j : J, I j)
      rw [div_self hfac, one_mul]
  | insert t S' htS' ih =>
      intro I Ired hIred m m' hm hm' hcard F
      let Idel : J → ℕ := fun j => if j ∈ ({t} : Finset J) then 0 else I j
      let m1 : ℕ := ∑ j : J, Idel j
      have hIeq : I = fun j => if j = t then I t else I j := by
        funext j
        by_cases hj : j = t <;> simp [hj]
      have hIred_Idel : ∀ j, Idel j = if j ∈ ({t} : Finset J) then 0 else I j := by
        intro j
        rfl
      have hcard_t : ∀ (ℓ : Fin m → J), bulkProfile ℓ = I →
          (Finset.univ.filter (fun a : Fin m => ℓ a ∉ ({t} : Finset J))).card = m1 := by
        intro ℓ hℓ
        rw [card_filter_notMem_eq_sum ({t} : Finset J) I ℓ hℓ]
      have hcard' : ∀ (lam : Fin m1 → J), bulkProfile lam = Idel →
          (Finset.univ.filter (fun a : Fin m1 => lam a ∉ S')).card = m' := by
        intro lam hlam
        rw [card_filter_notMem_eq_sum S' Idel lam hlam, hm']
        apply Finset.sum_congr rfl
        intro j _
        rw [hIred j]
        by_cases hjt : j = t
        · subst j
          simp [Idel, htS']
        · by_cases hjS : j ∈ S'
          · have hmem : j ∈ insert t S' := Finset.mem_insert.mpr (Or.inr hjS)
            simp [Idel, hjt, hjS, hmem]
          · have hmem : j ∉ insert t S' := by
              rw [Finset.mem_insert]
              rintro (h | h)
              · exact hjt h
              · exact hjS h
            simp [Idel, hjt, hjS, hmem]
      let G : (Fin m1 → J) → ℂ := fun lam =>
        if hp : bulkProfile lam = Idel then
          F (restrictTupleAt S' lam (hcard' lam hp))
        else 0
      have hstep : ∀ ℓ : {ℓ : Fin m → J // bulkProfile ℓ = I},
          G (restrictTupleAt {t} ℓ.1 (hcard_t ℓ.1 ℓ.2)) =
            F (restrictTupleAt (insert t S') ℓ.1 (hcard ℓ.1 ℓ.2)) := by
        intro ℓ
        let lam : Fin m1 → J := restrictTupleAt {t} ℓ.1 (hcard_t ℓ.1 ℓ.2)
        have hlam_prof : bulkProfile lam = Idel := by
          have hprof := bulkProfile_restrictTupleAt ({t} : Finset J) I ℓ.1 ℓ.2
            (hcard_t ℓ.1 ℓ.2)
          simpa [lam, Idel] using hprof
        dsimp only [G]
        rw [dif_pos hlam_prof]
        congr 1
        exact (restrictTupleAt_insert S' htS' I ℓ.1 ℓ.2 (hcard_t ℓ.1 ℓ.2)
          (hcard' lam hlam_prof) (hcard ℓ.1 ℓ.2)).symm
      have hsingle := sum_interleavings_insert t (I t) I I Idel hIeq hIred_Idel
        m m1 hm rfl hcard_t G
      have hLHS : (∑ ℓ : {ℓ : Fin m → J // bulkProfile ℓ = I},
          F (restrictTupleAt (insert t S') ℓ.1 (hcard ℓ.1 ℓ.2))) =
          ∑ ℓ : {ℓ : Fin m → J // bulkProfile ℓ = I},
            G (restrictTupleAt {t} ℓ.1 (hcard_t ℓ.1 ℓ.2)) := by
        apply Finset.sum_congr rfl
        intro ℓ _
        exact (hstep ℓ).symm
      have hinner : (∑ lam : {lam : Fin m1 → J // bulkProfile lam = Idel}, G lam.1) =
          ∑ lam : {lam : Fin m1 → J // bulkProfile lam = Idel},
            F (restrictTupleAt S' lam.1 (hcard' lam.1 lam.2)) := by
        apply Finset.sum_congr rfl
        intro lam _
        dsimp only [G]
        rw [dif_pos lam.2]
      have hIred_restrict : ∀ j : J,
          Ired j = if j ∈ S' then 0 else Idel j := by
        intro j
        rw [hIred j]
        by_cases hjt : j = t
        · subst j
          have hnot : t ∉ S' := htS'
          simp [Idel, hnot]
        · have hmem : j ∈ insert t S' ↔ j ∈ S' := by
            rw [Finset.mem_insert]
            constructor
            · rintro (h | h)
              · exact absurd h hjt
              · exact h
            · intro h
              exact Or.inr h
          by_cases hjS : j ∈ S'
          · have h' := hmem.mpr hjS
            simp [Idel, hjt, hjS, h']
          · have h' : j ∉ insert t S' := fun h => hjS (hmem.mp h)
            simp [Idel, hjt, hjS, h']
      have hih := ih Idel Ired hIred_restrict m1 m' rfl hm' hcard' F
      have hm_split : m = m1 + I t := by
        rw [hm]
        calc ∑ j : J, I j
            = ∑ j : J, ((if j = t then I t else 0) +
                (if j ∈ ({t} : Finset J) then 0 else I j)) := by
                apply Finset.sum_congr rfl
                intro j _
                by_cases hj : j = t
                · subst j
                  simp
                · simp [hj]
          _ = (∑ j : J, if j = t then I t else 0) +
                ∑ j : J, (if j ∈ ({t} : Finset J) then 0 else I j) := by
                rw [Finset.sum_add_distrib]
          _ = I t + m1 := by
                have ht : (∑ j : J, if j = t then I t else 0) = I t := by
                  rw [Finset.sum_eq_single t]
                  · simp
                  · intro j _ hj
                    simp [hj]
                  · intro h
                    exact absurd (Finset.mem_univ t) h
                rw [ht]
          _ = m1 + I t := by omega
      have hprod_insert : (∏ j ∈ insert t S', ((I j).factorial : ℂ)) =
          ((I t).factorial : ℂ) * ∏ j ∈ S', ((Idel j).factorial : ℂ) := by
        rw [Finset.prod_insert htS']
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        have hjt : j ≠ t := fun h => htS' (h ▸ hj)
        have hEq : Idel j = I j := by simp [Idel, hjt]
        rw [hEq]
      have hcoeff : (Nat.choose m m1 : ℂ) *
          ((m1.factorial : ℂ) / ((m'.factorial : ℂ) *
            ∏ j ∈ S', ((Idel j).factorial : ℂ))) =
          (m.factorial : ℂ) /
            ((m'.factorial : ℂ) * ∏ j ∈ insert t S', ((I j).factorial : ℂ)) := by
        have hchooseC : (Nat.choose m m1 : ℂ) * (m1.factorial : ℂ) *
            ((I t).factorial : ℂ) = (m.factorial : ℂ) := by
          have hle : m1 ≤ m := by omega
          have hsub : m - m1 = I t := by omega
          rw [← hsub]
          exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hle)
        have hm'ne : (m'.factorial : ℂ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero m'
        have hPne : (∏ j ∈ S', ((Idel j).factorial : ℂ)) ≠ 0 := by
          apply Finset.prod_ne_zero_iff.mpr
          intro j _
          exact_mod_cast Nat.factorial_ne_zero (Idel j)
        have hnt : ((I t).factorial : ℂ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero (I t)
        rw [hprod_insert, ← hchooseC]
        field_simp [hm'ne, hPne, hnt]
      rw [hLHS, hsingle, hinner, hih, ← mul_assoc, hcoeff]

end HodgeAtoms

