module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Product

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry

/-- Membership in the support of the sum of the markings detects a collision. -/
theorem mem_markingIdeal_support_iff {S : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n) {δ : S ⟶ P.total}
    (hδ : δ ≫ P.toBase = 𝟙 S) (s : S) :
    δ s ∈ (∏ i, (P.marking i).ker).support ↔ ∃ i, δ s = P.marking i s := by
  change δ s ∈ ((∏ i, (P.marking i).ker).support : Set P.total) ↔ _
  rw [Scheme.IdealSheafData.coe_support_prod, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    change δ s ∈ ((P.marking i).ker.support : Set P.total) at hi
    rw [(P.marking i).support_ker,
      (IsClosedImmersion.isClosedEmbedding (P.marking i)).isClosed_range.closure_eq] at hi
    obtain ⟨t, ht⟩ := hi
    have he : t = s := by
      have h := congrArg (⇑P.toBase) ht
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, P.marking_comp_toBase, hδ] at h
      exact h
    subst t
    exact ⟨i, ht.symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (P.marking i).range_subset_ker_support ⟨s, hi.symm⟩⟩

end HodgeAtoms.Stack
