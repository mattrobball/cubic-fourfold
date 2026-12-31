module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import Mathlib.Data.Finsupp.Multiset

public section

namespace HodgeAtoms

/-- The chamber scalar action is compatible with injective changes of exponents that are
compatible with addition. -/
@[blueprint "fourier_chamber_scalar_action_reindex"]
theorem fourierChamberScalarAction_reindex {L L' J H : Type} [AddCommMonoid L] [AddCommMonoid L']
    [LinearOrder J] [Ring H] [Algebra ℂ H] (bulk : J → ℤ) (hc hv ho : L → L')
    (hcinj : Function.Injective hc) (hvinj : Function.Injective hv) (hoinj : Function.Injective ho)
    (hadd : ∀ a b, hc a + hv b = ho (a + b))
    (c : L → (J →₀ ℕ) → Polynomial ℂ) (c' : L' → (J →₀ ℕ) → Polynomial ℂ)
    (v out : L → (J →₀ ℕ) → Polynomial H) (v' out' : L' → (J →₀ ℕ) → Polynomial H)
    (h : FourierChamberScalarAction bulk c v out)
    (hcc : FourierCoefficientReindex hc c c') (hvv : FourierCoefficientReindex hv v v')
    (hoo : FourierCoefficientReindex ho out out') :
    FourierChamberScalarAction bulk c' v' out' := by
  classical
  refine (fourierChamberScalarAction_iff bulk c' v' out').mpr ?_
  intro l' m
  have hcval : ∀ a mm, c' (hc a) mm = c a mm := fun a mm =>
    fourierCoefficientReindex_apply_of_injective hcc hcinj a mm
  have hvval : ∀ b mm, v' (hv b) mm = v b mm := fun b mm =>
    fourierCoefficientReindex_apply_of_injective hvv hvinj b mm
  have hoval : ∀ a mm, out' (ho a) mm = out a mm := fun a mm =>
    fourierCoefficientReindex_apply_of_injective hoo hoinj a mm
  have hcrange : ∀ x' mm, c' x' mm ≠ 0 → ∃ a, hc a = x' := by
    intro x' mm hne
    by_contra hcon
    push_neg at hcon
    exact hne (fourierCoefficientReindex_eq_zero hcc x' mm fun a ha => absurd ha (hcon a))
  have hvrange : ∀ x' mm, v' x' mm ≠ 0 → ∃ b, hv b = x' := by
    intro x' mm hne
    by_contra hcon
    push_neg at hcon
    exact hne (fourierCoefficientReindex_eq_zero hvv x' mm fun b hb => absurd hb (hcon b))
  set TGT : ((L' × (J →₀ ℕ)) × (L' × (J →₀ ℕ))) → Polynomial H := fun t =>
    if t.1.1 + t.2.1 = l' ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
      let word := t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort
      bulkKoszulSign bulk word.get •
        ((c' t.1.1 t.1.2).map (algebraMap ℂ H) * v' t.2.1 t.2.2)
    else 0 with hTGTdef
  have hTGTapply0 : ∀ t' : (L' × (J →₀ ℕ)) × (L' × (J →₀ ℕ)),
      TGT t' = if t'.1.1 + t'.2.1 = l' ∧ t'.1.2 + t'.2.2 = m ∧
          (∀ j, Odd (bulk j) → m j ≤ 1) then
        let word := t'.1.2.toMultiset.sort ++ t'.2.2.toMultiset.sort
        bulkKoszulSign bulk word.get •
          ((c' t'.1.1 t'.1.2).map (algebraMap ℂ H) * v' t'.2.1 t'.2.2)
        else 0 := fun _ => rfl
  set Φ : ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) → ((L' × (J →₀ ℕ)) × (L' × (J →₀ ℕ))) :=
    fun t => ((hc t.1.1, t.1.2), (hv t.2.1, t.2.2)) with hΦdef
  have hinjΦ : Function.Injective Φ := by
    rintro ⟨⟨a, m1⟩, ⟨b, m2⟩⟩ ⟨⟨a', m1'⟩, ⟨b', m2'⟩⟩ h
    have e1 : hc a = hc a' := congrArg (fun t => t.1.1) h
    have e2 : m1 = m1' := congrArg (fun t => t.1.2) h
    have e3 : hv b = hv b' := congrArg (fun t => t.2.1) h
    have e4 : m2 = m2' := congrArg (fun t => t.2.2) h
    rw [hcinj e1, hvinj e3, e2, e4]
  by_cases hl' : ∃ l, ho l = l'
  · obtain ⟨l, rfl⟩ := hl'
    set SRC : ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) → Polynomial H := fun t =>
      if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
        let word := t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort
        bulkKoszulSign bulk word.get •
          ((c t.1.1 t.1.2).map (algebraMap ℂ H) * v t.2.1 t.2.2)
      else 0 with hSRCdef
    have hfin : (Function.support SRC).Finite :=
      ((fourierChamberScalarAction_iff bulk c v out).mp h l m).1
    have hout : out l m = ∑ᶠ t, SRC t :=
      ((fourierChamberScalarAction_iff bulk c v out).mp h l m).2
    have hSRCapply : ∀ (a : L) (m1 : J →₀ ℕ) (b : L) (m2 : J →₀ ℕ),
        SRC ((a, m1), (b, m2)) = if a + b = l ∧ m1 + m2 = m ∧
            (∀ j, Odd (bulk j) → m j ≤ 1) then
          let word := m1.toMultiset.sort ++ m2.toMultiset.sort
          bulkKoszulSign bulk word.get •
            ((c a m1).map (algebraMap ℂ H) * v b m2)
          else 0 := fun _ _ _ _ => rfl
    have hTGTapply : ∀ (x1 : L') (m1 : J →₀ ℕ) (x2 : L') (m2 : J →₀ ℕ),
        TGT ((x1, m1), (x2, m2)) = if x1 + x2 = ho l ∧ m1 + m2 = m ∧
            (∀ j, Odd (bulk j) → m j ≤ 1) then
          let word := m1.toMultiset.sort ++ m2.toMultiset.sort
          bulkKoszulSign bulk word.get •
            ((c' x1 m1).map (algebraMap ℂ H) * v' x2 m2)
          else 0 := fun _ _ _ _ => rfl
    have hΦ : ∀ t, TGT (Φ t) = SRC t := by
      rintro ⟨⟨a, m1⟩, ⟨b, m2⟩⟩
      have hΦt : Φ ((a, m1), (b, m2)) = ((hc a, m1), (hv b, m2)) := rfl
      rw [hΦt, hTGTapply, hSRCapply]
      by_cases hcond : a + b = l ∧ m1 + m2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1)
      · have hcond' : hc a + hv b = ho l ∧ m1 + m2 = m ∧
            (∀ j, Odd (bulk j) → m j ≤ 1) :=
          ⟨by rw [hadd a b, hcond.1], hcond.2.1, hcond.2.2⟩
        rw [if_pos hcond', if_pos hcond, hcval a m1, hvval b m2]
      · have hcond' : ¬ (hc a + hv b = ho l ∧ m1 + m2 = m ∧
            (∀ j, Odd (bulk j) → m j ≤ 1)) := by
          intro hc'
          apply hcond
          refine ⟨hoinj ?_, hc'.2.1, hc'.2.2⟩
          rw [← hadd a b, hc'.1]
        rw [if_neg hcond', if_neg hcond]
    have hTGTc0 : ∀ (x1 : L') (m1 : J →₀ ℕ) (x2 : L') (m2 : J →₀ ℕ),
        c' x1 m1 = 0 → TGT ((x1, m1), (x2, m2)) = 0 := by
      intro x1 m1 x2 m2 hc0
      rw [hTGTapply]
      split_ifs with _
      · simp [hc0]
      · rfl
    have hTGTv0 : ∀ (x1 : L') (m1 : J →₀ ℕ) (x2 : L') (m2 : J →₀ ℕ),
        v' x2 m2 = 0 → TGT ((x1, m1), (x2, m2)) = 0 := by
      intro x1 m1 x2 m2 hv0
      rw [hTGTapply]
      split_ifs with _
      · simp [hv0]
      · rfl
    have hTGTne : ∀ t', TGT t' ≠ 0 → ∃ t, Φ t = t' ∧ SRC t ≠ 0 := by
      rintro ⟨⟨x1, m1⟩, ⟨x2, m2⟩⟩ hne
      have hcne : c' x1 m1 ≠ 0 := by
        by_contra hc0
        exact hne (hTGTc0 x1 m1 x2 m2 hc0)
      have hvne : v' x2 m2 ≠ 0 := by
        by_contra hv0
        exact hne (hTGTv0 x1 m1 x2 m2 hv0)
      obtain ⟨a, ha⟩ := hcrange x1 m1 hcne
      obtain ⟨b, hb⟩ := hvrange x2 m2 hvne
      refine ⟨((a, m1), (b, m2)), ?_, ?_⟩
      · show ((hc a, m1), (hv b, m2)) = ((x1, m1), (x2, m2))
        rw [ha, hb]
      · have hΦt : Φ ((a, m1), (b, m2)) = ((x1, m1), (x2, m2)) := by
          show ((hc a, m1), (hv b, m2)) = ((x1, m1), (x2, m2))
          rw [ha, hb]
        rw [← hΦ ((a, m1), (b, m2)), hΦt]
        exact hne
    have hsuppT : Function.support TGT ⊆ ↑(hfin.toFinset.image Φ) := by
      intro t' ht'
      obtain ⟨t, htΦ, htSRC⟩ := hTGTne t' (Function.mem_support.mp ht')
      rw [← htΦ]
      simp only [Finset.coe_image, Set.mem_image]
      exact ⟨t, (Set.Finite.mem_toFinset hfin).mpr (Function.mem_support.mpr htSRC), rfl⟩
    refine ⟨hfin.image Φ |>.subset ?_, ?_⟩
    · intro t' ht'
      obtain ⟨t, htΦ, htSRC⟩ := hTGTne t' (Function.mem_support.mp ht')
      exact ⟨t, Function.mem_support.mpr htSRC, htΦ⟩
    · calc out' (ho l) m = out l m := hoval l m
        _ = ∑ᶠ t, SRC t := hout
        _ = ∑ t ∈ hfin.toFinset, SRC t :=
            finsum_eq_sum_of_support_subset SRC (by
              intro t ht'
              simpa using (Set.Finite.mem_toFinset hfin).mpr
                (Function.mem_support.mp ht'))
        _ = ∑ t ∈ hfin.toFinset, TGT (Φ t) :=
            Finset.sum_congr rfl fun t _ => (hΦ t).symm
        _ = ∑ t' ∈ hfin.toFinset.image Φ, TGT t' :=
            (Finset.sum_image fun x _ y _ hxy => hinjΦ hxy).symm
        _ = ∑ᶠ t', TGT t' := (finsum_eq_sum_of_support_subset TGT hsuppT).symm
  · have hout0 : out' l' m = 0 :=
      fourierCoefficientReindex_eq_zero hoo l' m fun d hd => absurd ⟨d, hd⟩ hl'
    have hT0 : ∀ t' : (L' × (J →₀ ℕ)) × (L' × (J →₀ ℕ)), TGT t' = 0 := by
      rintro ⟨⟨x1, m1⟩, ⟨x2, m2⟩⟩
      rw [hTGTapply0]
      by_cases hcond : x1 + x2 = l' ∧ m1 + m2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1)
      · rw [if_pos hcond]
        by_cases hc0 : c' x1 m1 = 0
        · simp [hc0]
        · by_cases hv0 : v' x2 m2 = 0
          · simp [hv0]
          · exfalso
            obtain ⟨a, ha⟩ := hcrange x1 m1 hc0
            obtain ⟨b, hb⟩ := hvrange x2 m2 hv0
            apply hl'
            refine ⟨a + b, ?_⟩
            rw [← hadd a b, ha, hb, hcond.1]
      · rw [if_neg hcond]
    have hsub : Function.support TGT ⊆ ↑(∅ : Finset ((L' × (J →₀ ℕ)) × (L' × (J →₀ ℕ)))) := by
      intro t' ht'
      exact absurd (hT0 t') (Function.mem_support.mp ht')
    refine ⟨Set.finite_empty.subset (by simpa using hsub), ?_⟩
    rw [hout0, finsum_eq_sum_of_support_subset TGT hsub, Finset.sum_empty]

end HodgeAtoms
