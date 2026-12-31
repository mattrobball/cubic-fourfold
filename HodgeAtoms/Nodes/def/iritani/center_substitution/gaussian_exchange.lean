module

public import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
public import Mathlib.RingTheory.LaurentSeries

public section

open scoped Classical

namespace HodgeAtoms

/-- The inverse-parameter index of the source exponent attached to an input exponent. -/
private def gaussCenterIndex (D : CenterSubstitutionData.{0}) (k : ℤ)
    (x : D.ZG × (D.B →₀ ℕ)) : ℤ :=
  k - D.rd x.1 + x.2.sum (fun b n => (n : ℤ) * D.kOf b)

/-- The map sending an input exponent to the source exponent with that index. -/
private def gaussCenterPhi (D : CenterSubstitutionData.{0}) (k : ℤ)
    (x : D.ZG × (D.B →₀ ℕ)) : (D.ZG × ℤ) × (D.B →₀ ℕ) :=
  ((x.1, gaussCenterIndex D k x), x.2)

/-! ### Helper lemmas for the Gaussian exchange step

The set of input exponents that can reach a fixed power of the inverse parameter below a
given one is finite, and the coefficient of the summed substituted series at that power is the
image under the operator of the sum over those exponents. -/

/-- The sum of the orders of the letters of a nonzero kernel coefficient is bounded by the
bound of `(l, m)` plus the order of the center class. -/
private theorem CenterSubstitutionData.sum_kOf_le (D : CenterSubstitutionData.{0})
    {l : D.Lam} {m : D.BW →₀ ℕ}
    {dZ : D.ZG} (hdZc : dZ ∈ D.DZc) {e : D.B →₀ ℕ}
    (hkappa : D.kappa dZ e (l, m) ≠ 0) :
    e.sum (fun b n => (n : ℤ) * D.kOf b) ≤
      (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
        (l, m) : ℤ) + D.rd dZ := by
  obtain ⟨ls, hml, hcl, hsum, hpushEff⟩ := D.kappa_ne_zero_exists dZ e (l, m) hkappa
  let cs : List (D.Lam × (D.BW →₀ ℕ)) := ls.map Prod.snd
  have hsum_full : (D.push dZ, (0 : D.BW →₀ ℕ)) + cs.sum = (l, m) := by
    simpa [cs] using hsum
  have hcs_cone : ∀ y ∈ cs, y ∈ effMonomialCone D.Eff := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact (hcl z hz).1
  have hp0cone : (D.push dZ, (0 : D.BW →₀ ℕ)) ∈ effMonomialCone D.Eff :=
    mem_effMonomialCone.mpr hpushEff
  have hfull_cone : ∀ y ∈ (D.push dZ, (0 : D.BW →₀ ℕ)) :: cs,
      y ∈ effMonomialCone D.Eff := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hycs
    · exact hp0cone
    · exact hcs_cone y hycs
  have hsum_cons : ((D.push dZ, (0 : D.BW →₀ ℕ)) :: cs).sum = (l, m) := by
    simpa [List.sum_cons] using hsum_full
  have hbound_push :
      bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
          (D.push dZ, (0 : D.BW →₀ ℕ)) +
        bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
          cs.sum ≤
        bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
          (l, m) := by
    have h := bound_superadditive (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin hp0cone (sum_mem_effMonomialCone hcs_cone)
    rwa [hsum_full] at h
  have hbound_cs_sum :
      (cs.map fun c => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk
        D.hfincoord D.hpushFin c : ℤ)).sum ≤
        (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
          cs.sum : ℤ) := by
    have hle_nat := bound_list_le (a := D.a) (kOf := D.kOf) (rd := D.rd)
      (hrk := D.hrk) (hEffTop := D.hEffTop) (hk := D.hk)
      (hfincoord := D.hfincoord) (hfinpush := D.hpushFin) cs hcs_cone
    have hcast : (((cs.map fun c => bound (a := D.a) (kOf := D.kOf) (rd := D.rd)
          D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c).sum : ℕ) : ℤ) ≤
        (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
          cs.sum : ℤ) := by
      exact_mod_cast hle_nat
    rwa [← List.sum_map_cast_int cs (fun c => bound (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c)] at hcast
  have hk_le_bound_ls : ∀ y ∈ ls,
      D.kOf y.1 ≤ (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk
        D.hfincoord D.hpushFin y.2 : ℤ) := by
    intro y hy
    obtain ⟨hcone, d, hd, hab⟩ := hcl y hy
    have hb := kOf_le_bound (a := D.a) (kOf := D.kOf) (rd := D.rd)
      (hrk := D.hrk) (hEffTop := D.hEffTop) (hk := D.hk)
      (hfincoord := D.hfincoord) (hfinpush := D.hpushFin)
      (hcoordEff := D.hcoordEff) (hcoordInj := D.hcoordInj) (ha00 := D.ha00) hab
    rwa [hd] at hb
  have hle_sum : e.sum (fun b n => (n : ℤ) * D.kOf b) ≤
      (cs.map fun c => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk
        D.hfincoord D.hpushFin c : ℤ)).sum := by
    have h := sum_map_of_toMultiset_eq_int (ls.map Prod.fst) e D.kOf (by simpa using hml)
    have hle : (ls.map fun y => D.kOf y.1).sum ≤
        (ls.map fun y => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk
          D.hfincoord D.hpushFin y.2 : ℤ)).sum := by
      apply List.sum_le_sum
      intro y hy
      exact hk_le_bound_ls y hy
    have hcs_eq : (ls.map fun y => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd)
          D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin y.2 : ℤ)).sum =
        (cs.map fun c => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk
          D.hfincoord D.hpushFin c : ℤ)).sum := by
      dsimp only [cs]
      rw [List.map_map]
      rfl
    rw [List.map_map] at h
    rw [← h, ← hcs_eq]
    exact hle
  have hrd := neg_rd_le_bound_push (a := D.a) (kOf := D.kOf) (rd := D.rd)
    D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin D.hpushEff D.hpushInj hdZc
  have hbound_push' :
      (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
        (D.push dZ, (0 : D.BW →₀ ℕ)) : ℤ) +
      (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
        cs.sum : ℤ) ≤
      (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
        (l, m) : ℤ) := by
    exact_mod_cast hbound_push
  linarith

/-- The finitely many input exponents whose substituted coefficient below a fixed power is
nonzero: the kernel is nonzero and some power at most `k` is reached. -/
private theorem CenterSubstitutionData.inputs_le_finite {V : Type} [AddCommGroup V] [Module ℂ V]
    (D : CenterSubstitutionData.{0})
    (input : D.ZG → (D.B →₀ ℕ) → LaurentSeries V)
    (hinput : ∀ dZ ∉ D.DZc, ∀ e, input dZ e = 0)
    (horder : ∀ dZ ∈ D.DZc, ∃ c : ℤ, ∀ e k, (input dZ e).coeff k ≠ 0 →
      -k ≤ e.sum (fun b n => (n : ℤ) * D.kOf b) + c)
    (l : D.Lam) (m : D.BW →₀ ℕ) (k : ℤ) :
    {x : D.ZG × (D.B →₀ ℕ) | D.kappa x.1 x.2 (l, m) ≠ 0 ∧
      ∃ k' ≤ k, (input x.1 x.2).coeff k' ≠ 0}.Finite := by
  classical
  let Bm : ℕ := bound (a := D.a) (kOf := D.kOf) (rd := D.rd)
    D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (l, m)
  let P : Set (D.Lam × (D.BW →₀ ℕ)) :=
    {s | s ∈ effMonomialCone D.Eff ∧ ∃ s' ∈ effMonomialCone D.Eff, s + s' = (l, m)}
  have hP : P.Finite := effMonomialCone_pairwise_finite D.hrk D.hEffTop (l, m)
  let P0values : Finset D.Lam := hP.toFinset.image Prod.fst
  let DZFinset : Finset D.ZG :=
    P0values.biUnion fun l0 => (D.hpushFin l0).toFinset
  let Decomp : Finset (List (D.Lam × (D.BW →₀ ℕ))) :=
    decompositionLists D.hrk D.hEffTop (l, m)
  let chunkListFinset : Finset (List (D.Lam × (D.BW →₀ ℕ))) :=
    Decomp ∪ Decomp.image List.tail
  let chunkValueFinset : Finset (D.Lam × (D.BW →₀ ℕ)) :=
    chunkListFinset.biUnion fun cs => cs.toFinset
  let maxLen : ℕ := chunkListFinset.sup List.length
  set cOf : D.ZG → ℤ := fun dZ => if h : dZ ∈ D.DZc then Classical.choose (horder dZ h) else 0 with hcOf_def
  have hcOf : ∀ dZ (h : dZ ∈ D.DZc), ∀ e k', (input dZ e).coeff k' ≠ 0 →
      -k' ≤ e.sum (fun b n => (n : ℤ) * D.kOf b) + cOf dZ := by
    intro dZ h e k' hk'
    have hs := Classical.choose_spec (horder dZ h)
    simp only [hcOf_def, dif_pos h]
    exact hs e k' hk'
  let Llow : D.ZG → ℤ := fun dZ => -k - cOf dZ - (Bm : ℤ)
  let PairOf : D.ZG → Set (D.B × (D.Lam × (D.BW →₀ ℕ))) := fun dZ =>
    {x | x.2 ∈ (chunkValueFinset : Set (D.Lam × (D.BW →₀ ℕ))) ∧
      Llow dZ ≤ D.kOf x.1 ∧ D.kOf x.1 ≤ (Bm : ℤ) ∧
      ∃ d : D.DW, D.coord d = x.2.1 ∧ D.a x.1 d x.2.2 ≠ 0}
  have hPairFinite : ∀ dZ : D.ZG, (PairOf dZ).Finite := by
    intro dZ
    have hletters : ∀ c : D.Lam × (D.BW →₀ ℕ),
        {b : D.B | Llow dZ ≤ D.kOf b ∧ D.kOf b ≤ (Bm : ℤ) ∧
          ∃ d : D.DW, D.coord d = c.1 ∧ D.a b d c.2 ≠ 0}.Finite := by
      intro c
      let Fib : Finset D.DW := (D.hfincoord c.1).toFinset
      let Kfin : Finset ℤ := (Set.finite_Icc (Llow dZ) (Bm : ℤ)).toFinset
      let F : Finset D.B := Fib.biUnion fun d => Kfin.biUnion fun k'' =>
        (D.hkfin d c.2 k'').toFinset
      refine (F.finite_toSet).subset ?_
      rintro b ⟨hL, hU, d, hd, hab⟩
      refine Finset.mem_biUnion.mpr ⟨d, ?_, ?_⟩
      · exact (Set.Finite.mem_toFinset (D.hfincoord c.1)).mpr hd
      · refine Finset.mem_biUnion.mpr ⟨D.kOf b, ?_, ?_⟩
        · exact (Set.Finite.mem_toFinset (Set.finite_Icc (Llow dZ) (Bm : ℤ))).mpr ⟨hL, hU⟩
        · exact (Set.Finite.mem_toFinset (D.hkfin d c.2 (D.kOf b))).mpr ⟨rfl, hab⟩
    let PFinset : Finset (D.B × (D.Lam × (D.BW →₀ ℕ))) :=
      chunkValueFinset.biUnion fun c => (hletters c).toFinset.image fun b => (b, c)
    refine (PFinset.finite_toSet).subset ?_
    rintro ⟨b, c⟩ ⟨hc, hL, hU, hex⟩
    refine Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩
    exact Finset.mem_image.mpr ⟨b, (Set.Finite.mem_toFinset (hletters c)).mpr ⟨hL, hU, hex⟩, rfl⟩
  let CandOf : D.ZG → Set (D.B →₀ ℕ) := fun dZ =>
    (fun l' => Multiset.toFinsupp (l'.map Prod.fst : Multiset D.B)) ''
      {l' : List (D.B × (D.Lam × (D.BW →₀ ℕ))) |
        l'.length ≤ maxLen ∧ ∀ y ∈ l', y ∈ PairOf dZ}
  have hCandFinite : ∀ dZ : D.ZG, (CandOf dZ).Finite := by
    intro dZ
    have hlists : {l' : List (D.B × (D.Lam × (D.BW →₀ ℕ))) |
        l'.length ≤ maxLen ∧ ∀ y ∈ l', y ∈ PairOf dZ}.Finite :=
      finite_lists_bounded (PairOf dZ) (hPairFinite dZ) maxLen
    exact hlists.image _
  have hAllFinite :
      (⋃ dZ ∈ (DZFinset : Set D.ZG), Set.image (fun e => (dZ, e)) (CandOf dZ)).Finite :=
    DZFinset.finite_toSet.biUnion (fun dZ _ => (hCandFinite dZ).image _)
  refine Set.Finite.subset hAllFinite ?_
  rintro ⟨dZ, e⟩ ⟨hkappa, k', hk', hkcoeff⟩
  have hdZc : dZ ∈ D.DZc := by
    by_contra h
    rw [hinput dZ h e] at hkcoeff
    simp at hkcoeff
  obtain ⟨ls, hml, hcl, hsum, hpushEff⟩ := D.kappa_ne_zero_exists dZ e (l, m) hkappa
  let cs : List (D.Lam × (D.BW →₀ ℕ)) := ls.map Prod.snd
  have hsum_full : (D.push dZ, (0 : D.BW →₀ ℕ)) + cs.sum = (l, m) := by
    simpa [cs] using hsum
  have hcs_cone : ∀ y ∈ cs, y ∈ effMonomialCone D.Eff := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact (hcl z hz).1
  have hcs_nonzero : ∀ y ∈ cs, y ≠ 0 := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨hcone, d, hd, hab⟩ := hcl z hz
    intro hzero
    have hcoord0 : D.coord d = 0 := by rw [hd, hzero]; rfl
    have hd0 : d = 0 := D.hcoordInj d hcoord0
    have hm0 : z.2.2 = 0 := by rw [hzero]; rfl
    apply hab
    rw [hd0, hm0]
    exact D.ha00 z.1
  have hp0cone : (D.push dZ, (0 : D.BW →₀ ℕ)) ∈ effMonomialCone D.Eff :=
    mem_effMonomialCone.mpr hpushEff
  have hp0P : (D.push dZ, (0 : D.BW →₀ ℕ)) ∈ P := by
    refine ⟨hp0cone, cs.sum, sum_mem_effMonomialCone hcs_cone, hsum_full⟩
  have hdZmem : dZ ∈ DZFinset := by
    have hpushP0 : D.push dZ ∈ P0values := by
      apply Finset.mem_image.mpr
      exact ⟨(D.push dZ, (0 : D.BW →₀ ℕ)), (Set.Finite.mem_toFinset hP).mpr hp0P, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨D.push dZ, hpushP0, ?_⟩
    exact (Set.Finite.mem_toFinset (D.hpushFin (D.push dZ))).mpr ⟨hdZc, rfl⟩
  have hcs_mem_chunk : cs ∈ chunkListFinset := by
    by_cases hp0zero : (D.push dZ, (0 : D.BW →₀ ℕ)) = 0
    · change cs ∈ Decomp ∪ Finset.image List.tail Decomp
      rw [Finset.mem_union]
      left
      rw [mem_decompositionLists]
      refine ⟨fun y hy => ⟨hcs_cone y hy, hcs_nonzero y hy⟩, ?_⟩
      have hsum_cs : cs.sum = (l, m) := by
        have h' := hsum_full
        rw [hp0zero, zero_add] at h'
        exact h'
      exact hsum_cs
    · change cs ∈ Decomp ∪ Finset.image List.tail Decomp
      rw [Finset.mem_union]
      right
      refine Finset.mem_image.mpr ⟨(D.push dZ, (0 : D.BW →₀ ℕ)) :: cs, ?_, ?_⟩
      · rw [mem_decompositionLists]
        refine ⟨fun y hy => ?_, ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hycs
          · exact ⟨hp0cone, hp0zero⟩
          · exact ⟨hcs_cone y hycs, hcs_nonzero y hycs⟩
        · simpa [cs, List.sum_cons] using hsum_full
      · rfl
  have hlen_ls : ls.length ≤ maxLen := by
    have hlen_eq : ls.length = cs.length := by simp [cs]
    rw [hlen_eq]
    exact Finset.le_sup (f := List.length) hcs_mem_chunk
  have hfull_cone_bound : ∀ y ∈ (D.push dZ, (0 : D.BW →₀ ℕ)) :: cs,
      bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin y ≤
        bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
          (l, m) := by
    intro y hy
    have h := bound_le_of_mem (a := D.a) (kOf := D.kOf) (rd := D.rd)
      (hrk := D.hrk) (hEffTop := D.hEffTop) (hk := D.hk)
      (hfincoord := D.hfincoord) (hfinpush := D.hpushFin)
      (by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hycs
        · exact hp0cone
        · exact hcs_cone z hycs) hy
    have hsum_cons : ((D.push dZ, (0 : D.BW →₀ ℕ)) :: cs).sum = (l, m) := by
      simpa [List.sum_cons] using hsum_full
    rwa [hsum_cons] at h
  have hk_upper : ∀ x ∈ ls, D.kOf x.1 ≤ (Bm : ℤ) := by
    intro x hx
    obtain ⟨hcone, d, hd, hab⟩ := hcl x hx
    have hb := kOf_le_bound (a := D.a) (kOf := D.kOf) (rd := D.rd)
      (hrk := D.hrk) (hEffTop := D.hEffTop) (hk := D.hk)
      (hfincoord := D.hfincoord) (hfinpush := D.hpushFin)
      (hcoordEff := D.hcoordEff) (hcoordInj := D.hcoordInj) (ha00 := D.ha00) hab
    rw [hd] at hb
    have hmem : x.2 ∈ (D.push dZ, (0 : D.BW →₀ ℕ)) :: cs :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have hle := hfull_cone_bound x.2 hmem
    exact le_trans hb (by exact_mod_cast hle)
  have hk_le_bound_ls : ∀ y ∈ ls,
      D.kOf y.1 ≤ (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk
        D.hfincoord D.hpushFin y.2 : ℤ) := by
    intro y hy
    obtain ⟨hcone, d, hd, hab⟩ := hcl y hy
    have hb := kOf_le_bound (a := D.a) (kOf := D.kOf) (rd := D.rd)
      (hrk := D.hrk) (hEffTop := D.hEffTop) (hk := D.hk)
      (hfincoord := D.hfincoord) (hfinpush := D.hpushFin)
      (hcoordEff := D.hcoordEff) (hcoordInj := D.hcoordInj) (ha00 := D.ha00) hab
    rwa [hd] at hb
  have hbound_cs_sum :
      (cs.map fun c => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk
        D.hfincoord D.hpushFin c : ℤ)).sum ≤ (Bm : ℤ) := by
    have hsup := bound_superadditive (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin hp0cone (sum_mem_effMonomialCone hcs_cone)
    rw [hsum_full] at hsup
    have hbound_cs : bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk
        D.hfincoord D.hpushFin cs.sum ≤ Bm := by
      dsimp only [Bm]
      omega
    have hle_nat := bound_list_le (a := D.a) (kOf := D.kOf) (rd := D.rd)
      (hrk := D.hrk) (hEffTop := D.hEffTop) (hk := D.hk)
      (hfincoord := D.hfincoord) (hfinpush := D.hpushFin) cs hcs_cone
    have hle_nat' :
        (cs.map fun c => bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk
          D.hfincoord D.hpushFin c).sum ≤ Bm := le_trans hle_nat hbound_cs
    have hcast : (((cs.map fun c => bound (a := D.a) (kOf := D.kOf) (rd := D.rd)
          D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c).sum : ℕ) : ℤ) ≤ (Bm : ℤ) := by
      exact_mod_cast hle_nat'
    rwa [← List.sum_map_cast_int cs (fun c => bound (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c)] at hcast
  have hS_ls : e.sum (fun b n => (n : ℤ) * D.kOf b) =
      (ls.map fun y => D.kOf y.1).sum := by
    have h := sum_map_of_toMultiset_eq_int (ls.map Prod.fst) e D.kOf (by simpa using hml)
    rw [List.map_map] at h
    exact h.symm
  have hS_ge : -k - cOf dZ ≤ e.sum (fun b n => (n : ℤ) * D.kOf b) := by
    have hc := hcOf dZ hdZc e k' hkcoeff
    omega
  have hk_lower : ∀ x ∈ ls, Llow dZ ≤ D.kOf x.1 := by
    intro x hx
    have hg_nonneg : ∀ y ∈ ls, 0 ≤ (bound (a := D.a) (kOf := D.kOf) (rd := D.rd)
        D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin y.2 : ℤ) := fun y _ => Int.natCast_nonneg _
    have hle := List.sum_map_le_add_sum_map hk_le_bound_ls hg_nonneg hx
    have hbound_sum_ls : (ls.map fun y => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd)
        D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin y.2 : ℤ)).sum ≤ (Bm : ℤ) := by
      have hcs_eq : (cs.map fun c => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd)
            D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c : ℤ)).sum =
          (ls.map fun y => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd)
            D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin y.2 : ℤ)).sum := by
        dsimp only [cs]
        rw [List.map_map]
        rfl
      rwa [hcs_eq] at hbound_cs_sum
    have hlow_def : Llow dZ = -k - cOf dZ - (Bm : ℤ) := rfl
    rw [hlow_def]
    rw [hS_ls] at hS_ge
    linarith
  have hpairs_mem : ∀ x ∈ ls, x ∈ PairOf dZ := by
    intro x hx
    have hc_val : x.2 ∈ chunkValueFinset := by
      apply Finset.mem_biUnion.mpr
      refine ⟨cs, hcs_mem_chunk, ?_⟩
      simp only [List.mem_toFinset]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨hcone, d, hd, hab⟩ := hcl x hx
    exact ⟨by simpa using hc_val, hk_lower x hx, hk_upper x hx, d, hd, hab⟩
  have heq2 : Multiset.toFinsupp ((ls.map Prod.fst : List D.B) : Multiset D.B) = e :=
    ((Finsupp.toMultiset_eq_iff (f := e)
      (s := ((ls.map Prod.fst : List D.B) : Multiset D.B))).mp hml.symm).symm
  refine Set.mem_biUnion (Finset.mem_coe.mpr hdZmem) ⟨e, ⟨ls, ⟨hlen_ls, hpairs_mem⟩, heq2⟩, rfl⟩

/-- The coefficient at `k` of the image of the summed series under an operator that preserves
the order in the inverse parameter: it is the sum over the finitely many inputs reached by the
substitution kernel. -/
private theorem CenterSubstitutionData.sum_coeff_eq_sum_inputs {V : Type} [AddCommGroup V]
    [Module ℂ V]
    (D : CenterSubstitutionData.{0})
    (G : LaurentSeries V →ₗ[ℂ] LaurentSeries V)
    (hG : ∀ (f : LaurentSeries V) (n : ℤ), (∀ k < n, f.coeff k = 0) → ∀ k < n, (G f).coeff k = 0)
    (series : D.DW → (D.BW →₀ ℕ) → LaurentSeries V)
    (input : D.ZG → (D.B →₀ ℕ) → LaurentSeries V)
    (hinput : ∀ dZ ∉ D.DZc, ∀ e, input dZ e = 0)
    (hbridge : ∀ l ∈ D.Eff, ∀ m : D.BW →₀ ℕ, (∀ j, Odd (D.θW j) → m j ≤ 1) → ∀ k : ℤ,
      (Function.support fun x : D.ZG × (D.B →₀ ℕ) =>
        D.kappa x.1 x.2 (l, m) • (input x.1 x.2).coeff k).Finite ∧
      ∑ d ∈ (D.hfincoord l).toFinset, (series d m).coeff k =
        ∑ᶠ x : D.ZG × (D.B →₀ ℕ), D.kappa x.1 x.2 (l, m) • (input x.1 x.2).coeff k)
    (horder : ∀ dZ ∈ D.DZc, ∃ c : ℤ, ∀ e k, (input dZ e).coeff k ≠ 0 →
      -k ≤ e.sum (fun b n => (n : ℤ) * D.kOf b) + c)
    (l : D.Lam) (hl : l ∈ D.Eff) (m : D.BW →₀ ℕ)
    (hmgood : ∀ j, Odd (D.θW j) → m j ≤ 1) (k : ℤ) :
    (∑ d ∈ (D.hfincoord l).toFinset, (G (series d m)).coeff k) =
      ∑ x ∈ (D.inputs_le_finite input hinput horder l m k).toFinset,
        D.kappa x.1 x.2 (l, m) • (G (input x.1 x.2)).coeff k := by
  classical
  set S : LaurentSeries V := ∑ d ∈ (D.hfincoord l).toFinset, series d m with hS
  have hIfin : {x : D.ZG × (D.B →₀ ℕ) | D.kappa x.1 x.2 (l, m) ≠ 0 ∧
      ∃ k' ≤ k, (input x.1 x.2).coeff k' ≠ 0}.Finite :=
    D.inputs_le_finite input hinput horder l m k
  set I : Finset (D.ZG × (D.B →₀ ℕ)) := hIfin.toFinset with hI
  have hcoeff : ∀ k' ≤ k, S.coeff k' =
      ∑ x ∈ I, D.kappa x.1 x.2 (l, m) • (input x.1 x.2).coeff k' := by
    intro k' hk'
    rw [hS, HahnSeries.coeff_sum]
    have h := hbridge l hl m hmgood k'
    rw [h.2]
    refine finsum_eq_sum_of_support_subset _ ?_
    intro x hx
    rw [Function.mem_support] at hx
    have hkappa : D.kappa x.1 x.2 (l, m) ≠ 0 := by
      intro hzero
      exact hx (by rw [hzero, zero_smul])
    have hinc : (input x.1 x.2).coeff k' ≠ 0 := by
      intro hzero
      exact hx (by rw [hzero, smul_zero])
    exact (Set.Finite.mem_toFinset hIfin).mpr ⟨hkappa, k', hk', hinc⟩
  set T : LaurentSeries V := ∑ x ∈ I, D.kappa x.1 x.2 (l, m) • input x.1 x.2 with hT
  have hTcoeff : ∀ k', T.coeff k' =
      ∑ x ∈ I, D.kappa x.1 x.2 (l, m) • (input x.1 x.2).coeff k' := by
    intro k'
    rw [hT, HahnSeries.coeff_sum]
    exact Finset.sum_congr rfl fun x _ => HahnSeries.coeff_smul
  have hST : ∀ k' ≤ k, (S - T).coeff k' = 0 := by
    intro k' hk'
    rw [HahnSeries.coeff_sub, hcoeff k' hk', hTcoeff k', sub_self]
  have hGST := hG (S - T) (k + 1) (fun k' hk' => hST k' (by omega)) k (by omega)
  rw [map_sub, HahnSeries.coeff_sub] at hGST
  have hGS : (G S).coeff k = (G T).coeff k := sub_eq_zero.mp hGST
  have hGT : (G T).coeff k =
      ∑ x ∈ I, D.kappa x.1 x.2 (l, m) • (G (input x.1 x.2)).coeff k := by
    rw [hT, map_sum, HahnSeries.coeff_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_smul, HahnSeries.coeff_smul]
  have hLHS : ∑ d ∈ (D.hfincoord l).toFinset, (G (series d m)).coeff k = (G S).coeff k := by
    rw [hS, map_sum, HahnSeries.coeff_sum]
  rw [hLHS, hGS, hGT]

/-- Substituting the input series commutes with a linear operator that preserves the order in the
inverse parameter: each coefficient of the image of the substituted series is the finite sum given
by the substitution kernel. -/
theorem CenterSubstitutionData.sum_coeff_eq_sum_src (D : CenterSubstitutionData.{0})
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (G : LaurentSeries V →ₗ[ℂ] LaurentSeries V)
    (hG : ∀ (f : LaurentSeries V) (n : ℤ), (∀ k < n, f.coeff k = 0) → ∀ k < n, (G f).coeff k = 0)
    (series : D.DW → (D.BW →₀ ℕ) → LaurentSeries V)
    (input : D.ZG → (D.B →₀ ℕ) → LaurentSeries V)
    (hinput : ∀ dZ ∉ D.DZc, ∀ e, input dZ e = 0)
    (hbridge : ∀ l ∈ D.Eff, ∀ m : D.BW →₀ ℕ, (∀ j, Odd (D.θW j) → m j ≤ 1) → ∀ k : ℤ,
      (Function.support fun x : D.ZG × (D.B →₀ ℕ) =>
        D.kappa x.1 x.2 (l, m) • (input x.1 x.2).coeff k).Finite ∧
      ∑ d ∈ (D.hfincoord l).toFinset, (series d m).coeff k =
        ∑ᶠ x : D.ZG × (D.B →₀ ℕ), D.kappa x.1 x.2 (l, m) • (input x.1 x.2).coeff k)
    (hodd : ∀ dZ e, (∃ b, Odd (D.labelDegree b) ∧ 1 < e b) → input dZ e = 0)
    (horder : ∀ dZ ∈ D.DZc, ∃ c : ℤ, ∀ e k, (input dZ e).coeff k ≠ 0 →
      -k ≤ e.sum (fun b n => (n : ℤ) * D.kOf b) + c)
    (hlow : ∀ dZ ∈ D.DZc, ∀ e, ∀ k < D.rd dZ - e.sum (fun b n => (n : ℤ) * D.kOf b),
      (G (input dZ e)).coeff k = 0)
    (q : (D.Lam × ℤ) × (D.BW →₀ ℕ)) (hq : q ∈ D.targetTwist.K ∧ D.targetTwist.good q) :
    ∑ d ∈ (D.hfincoord q.1.1).toFinset, (G (series d q.2)).coeff q.1.2 =
      ∑ p ∈ D.substitutionKernel.src q, D.substitutionKernel.ker p q •
        (G (input p.1.1 p.2)).coeff q.1.2 := by
  classical
  obtain ⟨⟨l, k⟩, m⟩ := q
  show (∑ d ∈ (D.hfincoord l).toFinset, (G (series d m)).coeff k) =
    ∑ p ∈ D.substitutionKernel.src ((l, k), m), D.substitutionKernel.ker p ((l, k), m) •
      (G (input p.1.1 p.2)).coeff k
  rw [D.substitutionKernel_src]
  simp only [D.substitutionKernel_ker]
  have hqK : (((l, k), m) ∈ D.targetTwist.K) ∧ D.targetTwist.good ((l, k), m) := hq
  have hl_eff : l ∈ D.Eff ∧
      -((bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
        (l, m) : ℤ)) ≤ k :=
    (mem_targetCone (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
      (p := ((l, k), m))).mp ((D.targetTwist_mem ((l, k), m)).mp hqK.1)
  have hmgood : ∀ j, Odd (D.θW j) → m j ≤ 1 := (D.targetTwist_good ((l, k), m)).mp hqK.2
  rw [D.sum_coeff_eq_sum_inputs G hG series input hinput hbridge horder l hl_eff.1 m hmgood k]
  set I : Finset (D.ZG × (D.B →₀ ℕ)) :=
    (D.inputs_le_finite input hinput horder l m k).toFinset with hI
  have hphi : ∀ x, gaussCenterPhi D k x = ((x.1, gaussCenterIndex D k x), x.2) := fun _ => rfl
  have hgindex : ∀ x, gaussCenterIndex D k x =
      k - D.rd x.1 + x.2.sum (fun b n => (n : ℤ) * D.kOf b) := fun _ => rfl
  let Igood : Finset (D.ZG × (D.B →₀ ℕ)) := I.filter fun x =>
    x.1 ∈ D.DZc ∧ 0 ≤ gaussCenterIndex D k x ∧ ∀ b, Odd (D.labelDegree b) → x.2 b ≤ 1
  have hsplit : ∑ x ∈ I, D.kappa x.1 x.2 (l, m) • (G (input x.1 x.2)).coeff k =
      ∑ x ∈ Igood, D.kappa x.1 x.2 (l, m) • (G (input x.1 x.2)).coeff k := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro x hxI hxnot
    by_cases hdZc : x.1 ∈ D.DZc
    · by_cases hn : 0 ≤ gaussCenterIndex D k x
      · by_cases hg : ∀ b, Odd (D.labelDegree b) → x.2 b ≤ 1
        · exact absurd (Finset.mem_filter.mpr ⟨hxI, hdZc, hn, hg⟩) hxnot
        · push_neg at hg
          obtain ⟨b, hodd', hgt⟩ := hg
          rw [hodd x.1 x.2 ⟨b, hodd', hgt⟩, map_zero, HahnSeries.coeff_zero, smul_zero]
      · rw [hgindex x] at hn
        have hlowc := hlow x.1 hdZc x.2 k (by omega)
        rw [hlowc, smul_zero]
    · rw [hinput x.1 hdZc x.2, map_zero, HahnSeries.coeff_zero, smul_zero]
  have hker_phi : ∀ x, D.kernelCoeff (gaussCenterPhi D k x) ((l, k), m) = D.kappa x.1 x.2 (l, m) := by
    intro ⟨dZ, e⟩
    rw [hphi (dZ, e)]
    have hcond : ((l, k), m).1.2 = D.rd ((dZ, gaussCenterIndex D k (dZ, e)), e).1.1 +
        ((dZ, gaussCenterIndex D k (dZ, e)), e).1.2 -
          ((dZ, gaussCenterIndex D k (dZ, e)), e).2.sum (fun b n => (n : ℤ) * D.kOf b) := by
      rw [hgindex (dZ, e)]
      show k = D.rd dZ + (k - D.rd dZ +
        e.sum (fun b n => (n : ℤ) * D.kOf b)) - e.sum (fun b n => (n : ℤ) * D.kOf b)
      ring
    rw [D.kernelCoeff_of_cond hcond]
  have hφinj : Set.InjOn (gaussCenterPhi D k) ↑Igood := by
    intro x _ y _ hxy
    rcases x with ⟨a₁, c₁⟩
    rcases y with ⟨a₂, c₂⟩
    rw [hphi (a₁, c₁), hphi (a₂, c₂)] at hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨⟨ha, -⟩, hc⟩ := hxy
    exact Prod.ext ha hc
  have hsum_image : ∑ p ∈ Igood.image (gaussCenterPhi D k), D.kernelCoeff p ((l, k), m) •
      (G (input p.1.1 p.2)).coeff k =
      ∑ x ∈ Igood, D.kappa x.1 x.2 (l, m) • (G (input x.1 x.2)).coeff k := by
    rw [Finset.sum_image hφinj]
    exact Finset.sum_congr rfl fun x _ => by rw [hker_phi x, hphi x]
  have hIfin : {x : D.ZG × (D.B →₀ ℕ) | D.kappa x.1 x.2 (l, m) ≠ 0 ∧
      ∃ k' ≤ k, (input x.1 x.2).coeff k' ≠ 0}.Finite :=
    D.inputs_le_finite input hinput horder l m k
  have hxIκ : ∀ x ∈ I, D.kappa x.1 x.2 (l, m) ≠ 0 :=
    fun x hx => (Set.Finite.mem_toFinset hIfin).mp hx |>.1
  rw [hsplit, ← hsum_image]
  have hsub : Igood.image (gaussCenterPhi D k) ⊆ D.src ((l, k), m) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, hxI, rfl⟩
    rw [D.mem_src_iff hqK]
    obtain ⟨hxImem, hZc, hn, hg⟩ := Finset.mem_filter.mp hxI
    refine ⟨?_, ?_, ?_⟩
    · rw [D.sourceTwist_mem, mem_ndCone]
      exact ⟨hZc, hn⟩
    · rw [D.sourceTwist_good]
      exact hg
    · rw [hker_phi x]; exact hxIκ x hxImem
  refine Finset.sum_subset hsub ?_
  intro p hpsrc hpnotimg
  rcases p with ⟨⟨dZ, n⟩, e⟩
  by_cases hker : D.kernelCoeff ((dZ, n), e) ((l, k), m) = 0
  · rw [hker, zero_smul]
  · obtain ⟨hcond, hkappa⟩ := D.kernelCoeff_ne_zero_imp hker
    obtain ⟨hKmem, hgood, _hker₂⟩ := (D.mem_src_iff hqK).mp hpsrc
    rw [D.sourceTwist_mem, mem_ndCone] at hKmem
    obtain ⟨hZc, hn⟩ := hKmem
    rw [D.sourceTwist_good] at hgood
    by_cases hGc : (G (input dZ e)).coeff k = 0
    · rw [hGc, smul_zero]
    · have hex : ∃ k' ≤ k, (input dZ e).coeff k' ≠ 0 := by
        by_contra h
        push_neg at h
        exact hGc (hG (input dZ e) (k + 1) (fun k' hk' => h k' (by omega)) k (by omega))
      have hxI : (dZ, e) ∈ I :=
        (Set.Finite.mem_toFinset hIfin).mpr ⟨hkappa, hex⟩
      have hnOf : gaussCenterIndex D k (dZ, e) = n := by
        have hcond' : k = D.rd dZ + n -
            e.sum (fun b n => (n : ℤ) * D.kOf b) := hcond
        show k - D.rd dZ + e.sum (fun b n => (n : ℤ) * D.kOf b) = n
        omega
      have hn' : 0 ≤ gaussCenterIndex D k (dZ, e) := by rw [hnOf]; exact hn
      have hxgood : (dZ, e) ∈ Igood :=
        Finset.mem_filter.mpr ⟨hxI, hZc, hn', hgood⟩
      have hφeq : gaussCenterPhi D k (dZ, e) = ((dZ, n), e) := by
        rw [hphi (dZ, e), hnOf]
      exact absurd (Finset.mem_image.mpr ⟨(dZ, e), hxgood, hφeq⟩) hpnotimg

/-- Outside the target cone the substituted series has no coefficient after the operator. -/
theorem CenterSubstitutionData.sum_coeff_eq_zero_of_not_mem (D : CenterSubstitutionData.{0})
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (G : LaurentSeries V →ₗ[ℂ] LaurentSeries V)
    (hG : ∀ (f : LaurentSeries V) (n : ℤ), (∀ k < n, f.coeff k = 0) → ∀ k < n, (G f).coeff k = 0)
    (series : D.DW → (D.BW →₀ ℕ) → LaurentSeries V)
    (input : D.ZG → (D.B →₀ ℕ) → LaurentSeries V)
    (hinput : ∀ dZ ∉ D.DZc, ∀ e, input dZ e = 0)
    (hbridge : ∀ l ∈ D.Eff, ∀ m : D.BW →₀ ℕ, (∀ j, Odd (D.θW j) → m j ≤ 1) → ∀ k : ℤ,
      (Function.support fun x : D.ZG × (D.B →₀ ℕ) =>
        D.kappa x.1 x.2 (l, m) • (input x.1 x.2).coeff k).Finite ∧
      ∑ d ∈ (D.hfincoord l).toFinset, (series d m).coeff k =
        ∑ᶠ x : D.ZG × (D.B →₀ ℕ), D.kappa x.1 x.2 (l, m) • (input x.1 x.2).coeff k)
    (hseries : ∀ d m, (∃ j, Odd (D.θW j) ∧ 1 < m j) → series d m = 0)
    (horder : ∀ dZ ∈ D.DZc, ∃ c : ℤ, ∀ e k, (input dZ e).coeff k ≠ 0 →
      -k ≤ e.sum (fun b n => (n : ℤ) * D.kOf b) + c)
    (hlow : ∀ dZ ∈ D.DZc, ∀ e, ∀ k < D.rd dZ - e.sum (fun b n => (n : ℤ) * D.kOf b),
      (G (input dZ e)).coeff k = 0)
    (q : (D.Lam × ℤ) × (D.BW →₀ ℕ)) (hq : ¬ (q ∈ D.targetTwist.K ∧ D.targetTwist.good q)) :
    ∑ d ∈ (D.hfincoord q.1.1).toFinset, (G (series d q.2)).coeff q.1.2 = 0 := by
  classical
  obtain ⟨⟨l, k⟩, m⟩ := q
  show ∑ d ∈ (D.hfincoord l).toFinset, (G (series d m)).coeff k = 0
  by_cases hmgood : ∀ j, Odd (D.θW j) → m j ≤ 1
  swap
  · push_neg at hmgood
    obtain ⟨j, hjodd, hj1⟩ := hmgood
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [hseries d m ⟨j, hjodd, hj1⟩, map_zero, HahnSeries.coeff_zero]
  by_cases hl : l ∈ D.Eff
  · have hnotK : ¬ (((l, k), m) ∈ D.targetTwist.K) := by
      intro h
      exact hq ⟨h, (D.targetTwist_good ((l, k), m)).mpr hmgood⟩
    have hkneg : k < -((bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk
        D.hfincoord D.hpushFin (l, m) : ℤ)) := by
      have hnot := hnotK
      rw [D.targetTwist_mem,
        mem_targetCone (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk
          D.hfincoord D.hpushFin (p := ((l, k), m))] at hnot
      exact not_le.mp fun hle => hnot ⟨hl, hle⟩
    rw [D.sum_coeff_eq_sum_inputs G hG series input hinput hbridge horder l hl m hmgood k]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hIfin : {x : D.ZG × (D.B →₀ ℕ) | D.kappa x.1 x.2 (l, m) ≠ 0 ∧
        ∃ k' ≤ k, (input x.1 x.2).coeff k' ≠ 0}.Finite :=
      D.inputs_le_finite input hinput horder l m k
    have hkappa : D.kappa x.1 x.2 (l, m) ≠ 0 := (Set.Finite.mem_toFinset hIfin).mp hx |>.1
    obtain ⟨dZ, e⟩ := x
    by_cases hdZc : dZ ∈ D.DZc
    · by_cases hcase : k < D.rd dZ - e.sum (fun b n => (n : ℤ) * D.kOf b)
      · rw [hlow dZ hdZc e k hcase, smul_zero]
      · push_neg at hcase
        have hsumkof := D.sum_kOf_le hdZc hkappa
        have hBm : -((bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk
            D.hfincoord D.hpushFin (l, m) : ℤ)) ≤ k := by
          linarith
        omega
    · rw [hinput dZ hdZc e, map_zero, HahnSeries.coeff_zero, smul_zero]
  · have hempty : (D.hfincoord l).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro d hd
      have hc := D.hcoordEff d
      have hd' : D.coord d = l := (Set.Finite.mem_toFinset (D.hfincoord l)).mp hd
      rw [hd'] at hc
      exact hl hc
    rw [hempty]
    simp

end HodgeAtoms
