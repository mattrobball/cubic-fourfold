module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.explicit.pole_submonoid

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The admissible convolution systems over a pole cone are finite. Special to this comparison:
the three exponents have a bounded Laurent variable, the admissible points and values are supported
over the cone with poles bounded below, and the value vanishes at the trivial monomial at loop
order zero. The list of curve classes is sorted into a finite pole cone, where it has finitely many
decompositions; the zero entries of the translate are dropped. -/
theorem finite_admissible_of_pole_cone
    (Y : SmoothProjectiveComplexVariety)
    {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (cone : AddSubmonoid Λ)
    (ρ : Λ × (J →₀ ℕ) →+ ℝ)
    (hρpos : ∀ l m, l ∈ cone → (l ≠ 0 ∨ m ≠ 0) → 0 < ρ (l, m))
    (hρfin : ∀ B : ℝ, {p : Λ × (J →₀ ℕ) | p.1 ∈ cone ∧ ρ p ≤ B}.Finite)
    (bound : Λ → (J →₀ ℕ) → ℕ) (hbound0 : bound 0 0 = 0)
    (hexpFib : ∀ x : Λ × ℤ, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d).1 ∈ cone)
    (hexpLow : ∀ d, -(bound (exponent d).1 0 : ℤ) ≤ (exponent d).2)
    (τ : Λ × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτsupp : ∀ l m, l.1 ∉ cone → τ l m = 0)
    (hτlow : ∀ l m k, k < -(bound l m : ℤ) → τ (l, k) m = 0)
    (hτ0 : τ (0, 0) 0 = 0)
    (v : Λ × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv : ∀ l m, l.1 ∉ cone → v l m = 0)
    (hvlow : ∀ l m, ∃ low : ℤ, ∀ k < low, v (l, k) m = 0)
    (l : Λ × ℤ) (m : J →₀ ℕ) :
    {s : effectiveNumericalCurveClasses Y.structureMap ×
        ((Λ × ℤ) × (J →₀ ℕ)) × List ((Λ × ℤ) × (J →₀ ℕ)) |
      v s.2.1.1 s.2.1.2 ≠ 0 ∧ (∀ y ∈ s.2.2, τ y.1 y.2 ≠ 0) ∧
      (exponent s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite := by
  classical
  choose low hlow using hvlow
  obtain ⟨A, c₀, hAfin, hAcone, hAlow, hAbound, hAv⟩ :=
    exists_poleConeSubmonoid cone ρ hρpos hρfin bound hbound0 low
  let σ : (Λ × ℤ) × (J →₀ ℕ) := ((0, (c₀ : ℤ)), 0)
  let x : (Λ × ℤ) × (J →₀ ℕ) := (l, m)
  let Sset : Set (effectiveNumericalCurveClasses Y.structureMap ×
      ((Λ × ℤ) × (J →₀ ℕ)) × List ((Λ × ℤ) × (J →₀ ℕ))) :=
    {s | v s.2.1.1 s.2.1.2 ≠ 0 ∧ (∀ y ∈ s.2.2, τ y.1 y.2 ≠ 0) ∧
      (exponent s.1, 0) + s.2.1 + s.2.2.sum = x}
  let Φ : effectiveNumericalCurveClasses Y.structureMap ×
      ((Λ × ℤ) × (J →₀ ℕ)) × List ((Λ × ℤ) × (J →₀ ℕ)) →
      List ((Λ × ℤ) × (J →₀ ℕ)) :=
    fun s =>
      (if he : (exponent s.1, (0 : J →₀ ℕ)) = 0 then [] else [(exponent s.1, 0)]) ++
        ((if hw : s.2.1 + σ = 0 then [] else [s.2.1 + σ]) ++ s.2.2)
  have hτA : ∀ y : (Λ × ℤ) × (J →₀ ℕ), τ y.1 y.2 ≠ 0 → y ∈ A := by
    rintro ⟨⟨l₀, k⟩, m'⟩ hτ
    have hl₀ : l₀ ∈ cone := by
      by_contra h
      exact hτ (hτsupp _ _ h)
    have hk : -(bound l₀ m' : ℤ) ≤ k := by
      by_contra h
      rw [not_le] at h
      exact hτ (hτlow _ _ _ h)
    exact hAbound l₀ hl₀ k m' hk
  have hexpA : ∀ d, (exponent d, (0 : J →₀ ℕ)) ∈ A := fun d =>
    hAbound _ (hexpMem d) _ _ (hexpLow d)
  have hwA : ∀ w : (Λ × ℤ) × (J →₀ ℕ), w.1.1 ∈ cone → low w.1.1 w.2 ≤ w.1.2 →
      w + σ ∈ A := by
    rintro ⟨⟨l₀, k⟩, m'⟩ hl₀ hk
    change low l₀ m' ≤ k at hk
    have hσ : (⟨l₀, k⟩, m') + σ = ((l₀, k + (c₀ : ℤ)), m') :=
      Prod.ext (Prod.ext (add_zero l₀) rfl) (add_zero m')
    rw [hσ]
    exact hAv l₀ hl₀ (k + (c₀ : ℤ)) m' (by omega)
  have hΦ : ∀ s ∈ Sset, Φ s ∈ {fs : List ((Λ × ℤ) × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x + σ} := by
    intro s hs
    obtain ⟨hv0, hτ', hsum⟩ := hs
    have heA : (exponent s.1, (0 : J →₀ ℕ)) ∈ A := hexpA _
    have hlv : s.2.1.1.1 ∈ cone := by
      by_contra h
      exact hv0 (hv _ _ h)
    have hkv : low s.2.1.1.1 s.2.1.2 ≤ s.2.1.1.2 := by
      by_contra h
      rw [not_le] at h
      exact hv0 (hlow _ _ _ h)
    have hw : s.2.1 + σ ∈ A := hwA _ hlv hkv
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases List.mem_append.mp hy with hy₁ | hy₁
      · by_cases he : (exponent s.1, (0 : J →₀ ℕ)) = 0
        · rw [dif_pos he] at hy₁; cases hy₁
        · rw [dif_neg he] at hy₁
          rw [List.mem_singleton] at hy₁
          subst hy₁
          exact ⟨heA, he⟩
      · rcases List.mem_append.mp hy₁ with hy₁ | hy₁
        · by_cases hw0 : s.2.1 + σ = 0
          · rw [dif_pos hw0] at hy₁; cases hy₁
          · rw [dif_neg hw0] at hy₁
            rw [List.mem_singleton] at hy₁
            subst hy₁
            exact ⟨hw, hw0⟩
        · refine ⟨hτA y (hτ' y hy₁), ?_⟩
          intro h0
          rw [h0] at hy₁
          exact hτ' 0 hy₁ hτ0
    · have hsum' : (exponent s.1, (0 : J →₀ ℕ)) + s.2.1 + s.2.2.sum = x := hsum
      have h1 : (if he : (exponent s.1, (0 : J →₀ ℕ)) = 0 then ([] : List ((Λ × ℤ) × (J →₀ ℕ)))
          else [(exponent s.1, 0)]).sum =
          if (exponent s.1, (0 : J →₀ ℕ)) = 0 then 0 else (exponent s.1, 0) := by
        by_cases he : (exponent s.1, (0 : J →₀ ℕ)) = 0
        · rw [dif_pos he, if_pos he]
          simp
        · rw [dif_neg he, if_neg he]
          simp
      have h2 : ((if hw : s.2.1 + σ = 0 then ([] : List ((Λ × ℤ) × (J →₀ ℕ)))
          else [s.2.1 + σ]) ++ s.2.2).sum =
          (if s.2.1 + σ = 0 then 0 else s.2.1 + σ) + s.2.2.sum := by
        rw [List.sum_append]
        congr 1
        by_cases hw : s.2.1 + σ = 0
        · rw [dif_pos hw, if_pos hw]
          simp
        · rw [dif_neg hw, if_neg hw]
          simp
      have hif1 : (if (exponent s.1, (0 : J →₀ ℕ)) = 0 then (0 : (Λ × ℤ) × (J →₀ ℕ))
          else (exponent s.1, 0)) = (exponent s.1, 0) := by
        by_cases he : (exponent s.1, (0 : J →₀ ℕ)) = 0
        · rw [if_pos he]; exact he.symm
        · rw [if_neg he]
      have hif2 : (if s.2.1 + σ = 0 then (0 : (Λ × ℤ) × (J →₀ ℕ)) else s.2.1 + σ) =
          s.2.1 + σ := by
        by_cases hw : s.2.1 + σ = 0
        · rw [if_pos hw]; exact hw.symm
        · rw [if_neg hw]
      show ((if he : (exponent s.1, (0 : J →₀ ℕ)) = 0 then ([] : List ((Λ × ℤ) × (J →₀ ℕ)))
          else [(exponent s.1, 0)]) ++
        ((if hw : s.2.1 + σ = 0 then ([] : List ((Λ × ℤ) × (J →₀ ℕ))) else [s.2.1 + σ]) ++
          s.2.2)).sum = x + σ
      rw [List.sum_append, h1, h2, hif1, hif2]
      have h4 : ((exponent s.1, (0 : J →₀ ℕ)) : (Λ × ℤ) × (J →₀ ℕ)) + (s.2.1 + σ + s.2.2.sum)
          = ((exponent s.1, (0 : J →₀ ℕ)) + s.2.1 + s.2.2.sum) + σ := by abel
      rw [h4]
      rw [hsum']
  let Tset : Set (List ((Λ × ℤ) × (J →₀ ℕ))) :=
    {fs | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x + σ}
  have hTfin0 : ¬ x + σ ∈ A → Sset.Finite := by
    intro hx
    have hsub : Sset ⊆ ∅ := by
      intro s hs
      exact (by
        have hmem := AddSubmonoid.list_sum_mem A (fun y hy => ((hΦ s hs).1 y hy).1)
        rw [(hΦ s hs).2] at hmem
        exact hx hmem : False).elim
    exact Set.finite_empty.subset hsub
  by_cases hx : x + σ ∈ A
  · have hTfin : Tset.Finite := hAfin (x + σ) hx
    have hf : ∀ fs ∈ Tset, {s ∈ Sset | Φ s = fs}.Finite := by
      intro fs hfs
      classical
      let wsub : (Λ × ℤ) × (J →₀ ℕ) → (Λ × ℤ) × (J →₀ ℕ) :=
        fun y => ((y.1.1, y.1.2 - (c₀ : ℤ)), y.2)
      have hwsub : ∀ (w y : (Λ × ℤ) × (J →₀ ℕ)), w + σ = y → w = wsub y := by
        intro w y h
        have h1 : w.1.1 + (0 : Λ) = y.1.1 := congrArg (fun p => p.1.1) h
        have h2 : w.1.2 + (c₀ : ℤ) = y.1.2 := congrArg (fun p => p.1.2) h
        have h3 : w.2 + (0 : J →₀ ℕ) = y.2 := congrArg (fun p => p.2) h
        rw [add_zero] at h1 h3
        apply Prod.ext
        · apply Prod.ext
          · exact h1
          · exact eq_sub_of_add_eq h2
        · exact h3
      have hwzero : ∀ w : (Λ × ℤ) × (J →₀ ℕ), w + σ = 0 →
          w = (((0, -(c₀ : ℤ)) : Λ × ℤ), (0 : J →₀ ℕ)) := by
        intro w h
        have h1 : w.1.1 + (0 : Λ) = 0 := congrArg (fun p => p.1.1) h
        have h2 : w.1.2 + (c₀ : ℤ) = 0 := congrArg (fun p => p.1.2) h
        have h3 : w.2 + (0 : J →₀ ℕ) = 0 := congrArg (fun p => p.2) h
        rw [add_zero] at h1 h3
        apply Prod.ext
        · apply Prod.ext
          · exact h1
          · exact eq_neg_of_add_eq_zero_left h2
        · exact h3
      let dflt : (Λ × ℤ) × (J →₀ ℕ) := 0
      let fibre : Set (effectiveNumericalCurveClasses Y.structureMap) :=
        {d | exponent d = (fs[0]?.getD dflt).1} ∪ {d | exponent d = 0}
      let wSet : Set ((Λ × ℤ) × (J →₀ ℕ)) :=
        {(((0, -(c₀ : ℤ)) : Λ × ℤ), (0 : J →₀ ℕ)),
          wsub (fs[0]?.getD dflt), wsub (fs[1]?.getD dflt)}
      let lSet : Set (List ((Λ × ℤ) × (J →₀ ℕ))) := {fs, fs.drop 1, fs.drop 2}
      have hfibfin : fibre.Finite := (hexpFib _).union (hexpFib _)
      have hwfin : wSet.Finite :=
        Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
      have hlfin : lSet.Finite :=
        Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
      let supset := fibre ×ˢ (wSet ×ˢ lSet)
      have hsupfin : supset.Finite := hfibfin.prod (hwfin.prod hlfin)
      refine Set.Finite.subset hsupfin ?_
      rintro ⟨d, w, list⟩ ⟨hsS, hΦeq⟩
      by_cases he : (exponent d, (0 : J →₀ ℕ)) = 0 <;>
        by_cases hw : w + σ = 0
      · -- exponent d = 0 and w + σ = 0 : Φ s = list = fs
        have hlist : list = fs := by
          have h := hΦeq
          simp only [Φ, dif_pos he, dif_pos hw, List.nil_append, List.append_nil] at h
          exact h
        have hw' := hwzero w hw
        refine Set.mem_prod.mpr ⟨(Set.mem_union _ _ _).mpr
          (Or.inr (by simpa using congrArg Prod.fst he)), Set.mem_prod.mpr
          ⟨?_, ?_⟩⟩
        · rw [hw']
          exact Set.mem_insert _ _
        · rw [hlist]
          exact Set.mem_insert _ _
      · -- exponent d = 0 and w + σ ≠ 0 : Φ s = (w + σ) :: list = fs
        have hfs : (w + σ) :: list = fs := by
          have h := hΦeq
          simp only [Φ, dif_pos he, dif_neg hw, List.nil_append, List.append_nil,
            List.cons_append] at h
          exact h
        have h0 : fs[0]?.getD dflt = w + σ := by
          rw [← hfs]; simp [dflt, List.getElem?_cons_zero]
        refine Set.mem_prod.mpr ⟨(Set.mem_union _ _ _).mpr
          (Or.inr (by simpa using congrArg Prod.fst he)), Set.mem_prod.mpr
          ⟨?_, ?_⟩⟩
        · have hwmem : w ∈ wSet := by
            have h2 : wsub (fs[0]?.getD dflt) ∈ wSet :=
              Set.mem_insert_of_mem _ (Set.mem_insert _ _)
            rw [h0] at h2
            have h3 : w = wsub (w + σ) := hwsub _ _ rfl
            rw [h3]
            exact h2
          exact hwmem
        · have hlmem : fs.drop 1 ∈ lSet := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
          have hdrop : list = fs.drop 1 := by
            rw [← hfs]; simp
          rwa [hdrop]
      · -- exponent d ≠ 0 and w + σ = 0 : Φ s = (exponent d, 0) :: list = fs
        have hfs : (exponent d, (0 : J →₀ ℕ)) :: list = fs := by
          have h := hΦeq
          simp only [Φ, dif_neg he, dif_pos hw, List.nil_append, List.append_nil,
            List.cons_append] at h
          exact h
        have h0 : fs[0]?.getD dflt = (exponent d, (0 : J →₀ ℕ)) := by
          rw [← hfs]; simp [dflt, List.getElem?_cons_zero]
        have hw' := hwzero w hw
        refine Set.mem_prod.mpr ⟨(Set.mem_union _ _ _).mpr (Or.inl ?_), Set.mem_prod.mpr
          ⟨?_, ?_⟩⟩
        · show exponent d = (fs[0]?.getD dflt).1
          rw [h0]
        · rw [hw']
          exact Set.mem_insert _ _
        · have hlmem : fs.drop 1 ∈ lSet := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
          have hdrop : list = fs.drop 1 := by
            rw [← hfs]; simp
          rwa [hdrop]
      · -- exponent d ≠ 0 and w + σ ≠ 0 : Φ s = (exponent d, 0) :: (w + σ) :: list = fs
        have hfs : (exponent d, (0 : J →₀ ℕ)) :: (w + σ) :: list = fs := by
          have h := hΦeq
          simp only [Φ, dif_neg he, dif_neg hw, List.nil_append, List.append_nil,
            List.cons_append] at h
          exact h
        have h0 : fs[0]?.getD dflt = (exponent d, (0 : J →₀ ℕ)) := by
          rw [← hfs]; simp [dflt, List.getElem?_cons_zero]
        have h1 : fs[1]?.getD dflt = w + σ := by
          rw [← hfs]; simp [dflt, List.getElem?_cons_succ, List.getElem?_cons_zero]
        refine Set.mem_prod.mpr ⟨(Set.mem_union _ _ _).mpr (Or.inl ?_), Set.mem_prod.mpr
          ⟨?_, ?_⟩⟩
        · show exponent d = (fs[0]?.getD dflt).1
          rw [h0]
        · have hwmem : w ∈ wSet := by
            have h2 : wsub (fs[1]?.getD dflt) ∈ wSet :=
              Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
            rw [h1] at h2
            have h3 : w = wsub (w + σ) := hwsub _ _ rfl
            rw [h3]
            exact h2
          exact hwmem
        · have hlmem : fs.drop 2 ∈ lSet :=
            Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          have hdrop : list = fs.drop 2 := by
            rw [← hfs]; simp
          rwa [hdrop]
    have hSfin : Sset.Finite := by
      have hsub : Sset ⊆ ⋃ fs ∈ Tset, {s | s ∈ Sset ∧ Φ s = fs} := by
        intro s hs
        exact Set.mem_iUnion₂.mpr ⟨Φ s, hΦ s hs, hs, rfl⟩
      exact (hTfin.biUnion hf).subset hsub
    exact hSfin
  · exact hTfin0 hx

end HodgeAtoms
