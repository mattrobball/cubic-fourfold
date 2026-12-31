module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension

/-! On a quasi-compact scheme every cycle is a finite sum of multiples of single points. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped Classical

universe u

namespace HodgeAtoms.Chow

/-- On a compact scheme, every `n`-cycle is a finite `ℤ`-linear combination of single-point cycles. -/
@[blueprint "chow.cycle_eq_sum_single"]
lemma cyclesOfDimension_eq_sum_single {X : Scheme.{u}} [CompactSpace X] {n : ℤ}
    (γ : cyclesOfDimension X n) :
    ∃ (s : Finset X) (hs : ∀ x ∈ s, x ∈ pointsOfDimension X n),
      γ = ∑ x ∈ s.attach,
        γ.val x.1 • ⟨Function.locallyFinsuppWithin.single x.1 (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension (hs x.1 x.2)⟩ := by
  have hfin : γ.val.support.Finite := by
    have hcov : ∀ z : X, ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ (O ∩ γ.val.support).Finite := by
      intro z
      obtain ⟨t, ht, hft⟩ := γ.val.supportLocallyFiniteWithinDomain z (Set.mem_univ z)
      obtain ⟨O, hOt, hO, hzO⟩ := mem_nhds_iff.mp ht
      exact ⟨O, hO, hzO, hft.subset (Set.inter_subset_inter_left _ hOt)⟩
    choose O hO hzO hfinO using hcov
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover O hO (fun z _ => Set.mem_iUnion.mpr ⟨z, hzO z⟩)
    refine (F.finite_toSet.biUnion fun z _ => hfinO z).subset ?_
    intro x hx
    obtain ⟨z, hzF, hxO⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    exact Set.mem_biUnion hzF ⟨hxO, hx⟩
  let s := hfin.toFinset
  refine ⟨s, fun x hx => mem_cyclesOfDimension_iff.mp γ.2 (hfin.mem_toFinset.mp hx), ?_⟩
  apply Subtype.ext; ext y
  let evalY : cyclesOfDimension X n →+ ℤ :=
    { toFun := fun c => (c : AlgebraicCycle X ℤ) y
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change evalY γ = evalY _
  rw [map_sum]
  by_cases hy : y ∈ s
  · rw [Finset.sum_eq_single ⟨y, hy⟩]
    · change γ.val y = γ.val y * Function.locallyFinsuppWithin.single y (1 : ℤ) y
      simp
    · intro x _ hne
      have hne' : x.1 ≠ y := fun h => hne (Subtype.ext h)
      change γ.val x.1 * Function.locallyFinsuppWithin.single x.1 (1 : ℤ) y = 0
      simp [Function.locallyFinsuppWithin.single_apply, Ne.symm hne']
    · intro h; exact absurd (Finset.mem_attach s ⟨y, hy⟩) h
  · have hy0 : γ.val y = 0 := by
      by_contra hne
      exact hy (hfin.mem_toFinset.mpr hne)
    rw [show evalY γ = γ.val y from rfl, hy0]
    symm
    apply Finset.sum_eq_zero
    intro x _
    have hne' : x.1 ≠ y := fun h => hy (h ▸ x.2)
    change γ.val x.1 * Function.locallyFinsuppWithin.single x.1 (1 : ℤ) y = 0
    simp [Function.locallyFinsuppWithin.single_apply, Ne.symm hne']

end HodgeAtoms.Chow
