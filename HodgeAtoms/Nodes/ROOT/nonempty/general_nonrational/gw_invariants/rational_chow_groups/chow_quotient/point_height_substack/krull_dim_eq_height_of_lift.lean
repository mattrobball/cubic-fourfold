module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension

@[expose] public section

open Order TopologicalSpace

namespace HodgeAtoms.Stack

/-- Let `q : U → Y` be a continuous map from a sober space whose image is the closure of a point
`ξ`. If generizations in that closure lift along `q`, and a specialization in `U` whose image is
reversible is trivial, then the Krull dimension of `U` is the height of `ξ` in the specialization
order of `Y`. -/
@[blueprint "krull_dim_eq_height_of_generization_lift"]
theorem topologicalKrullDim_eq_height_of_generization_lift {U Y : Type*} [TopologicalSpace U]
    [TopologicalSpace Y] [QuasiSober U] [T0Space U] (q : U → Y) (hq : Continuous q) (ξ : Y)
    (hrange : Set.range q = closure {ξ})
    (hlift : ∀ (u : U) (y : Y), y ∈ closure {ξ} → y ⤳ q u → ∃ u' : U, u' ⤳ u ∧ q u' = y)
    (hfibre : ∀ u' u : U, u' ⤳ u → q u ⤳ q u' → u' = u) :
    topologicalKrullDim U = (@height _ (specializationPreorder Y) ξ : WithBot ℕ∞) := by
  let pU : Preorder U := specializationPreorder U
  let pY : Preorder Y := specializationPreorder Y
  have hdim : topologicalKrullDim U = krullDim U := by
    change krullDim (IrreducibleCloseds U) = krullDim U
    exact krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := U))
  rw [hdim]
  have hmem : ∀ y : Y, y ≤ ξ → y ∈ closure {ξ} := fun y hy =>
    specializes_iff_mem_closure.mp hy
  have hstrict : StrictMono q := by
    intro a b hab
    change b ⤳ a ∧ ¬a ⤳ b at hab
    refine ⟨hab.1.map hq, fun hback => hab.2 ?_⟩
    rw [hfibre b a hab.1 hback]
  have hlast : ∀ u : U, q u ≤ ξ := by
    intro u
    have : q u ∈ closure {ξ} := hrange ▸ Set.mem_range_self u
    exact specializes_iff_mem_closure.mpr this
  have hchain : ∀ (n : ℕ) (p : LTSeries Y), p.length = n → p.last ≤ ξ →
      ∃ s : LTSeries U, s.length = n ∧ q s.last = p.last := by
    intro n
    induction n with
    | zero =>
      intro p _ hp
      obtain ⟨u, hu⟩ : p.last ∈ Set.range q := hrange ▸ hmem _ hp
      exact ⟨RelSeries.singleton _ u, rfl, hu⟩
    | succ n ih =>
      intro p hn hp
      have hne : p.length ≠ 0 := by omega
      have hrel : p.eraseLast.last < p.last := p.eraseLast_last_rel_last hne
      obtain ⟨s, hs, hsq⟩ := ih p.eraseLast (by simp [hn]) (hrel.le.trans hp)
      have hsp : p.last ⤳ q s.last := by
        rw [hsq]
        exact hrel.le
      obtain ⟨u', hu', hqu'⟩ := hlift s.last p.last (hmem _ hp) hsp
      have hlt : s.last < u' := by
        refine ⟨hu', fun hback => ?_⟩
        have hrev : q s.last ⤳ q u' := Specializes.map hback hq
        rw [hsq, hqu'] at hrev
        exact hrel.2 hrev
      exact ⟨s.snoc u' hlt, by simp [hs], by simpa using hqu'⟩
  refine le_antisymm ?_ ?_
  · refine iSup_le fun s => ?_
    have hs : (s.map q hstrict).last ≤ ξ := by
      simpa using hlast s.last
    exact WithBot.coe_le_coe.mpr (by
      simpa using length_le_height hs)
  · obtain ⟨u⟩ : Nonempty U := by
      obtain ⟨u, -⟩ : ξ ∈ Set.range q := hrange ▸ subset_closure rfl
      exact ⟨u⟩
    have : Nonempty U := ⟨u⟩
    have hne : krullDim U ≠ ⊥ := by
      intro h
      have h0 := krullDim_nonneg (α := U)
      rw [h] at h0
      simp at h0
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hne
    rw [← hd, WithBot.coe_le_coe]
    refine height_le fun p hp => ?_
    obtain ⟨s, hs, -⟩ := hchain p.length p rfl (hp.le)
    have : (s.length : WithBot ℕ∞) ≤ krullDim U := LTSeries.length_le_krullDim s
    rw [← hd, hs] at this
    exact_mod_cast this

end HodgeAtoms.Stack
