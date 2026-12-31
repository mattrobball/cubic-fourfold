module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fibre_pushforward_public.finite_pairs

@[expose] public section

open Finset TauCeti

namespace HodgeAtoms.SourceMapInjective


variable {H G K : Type*} [AddCommMonoid H] [AddCommMonoid G] [CommRing K]


variable {eH : H →+ ℝ} {eG : G →+ ℝ}


/-- The Novikov series with finitely many nonzero coefficients in every fibre of `p`. -/
def fibreFiniteSubring (p : H →+ G) (hanti : ∀ α : G, {q : G × G | q.1 + q.2 = α}.Finite) :
    Subring (NovikovSeries K H eH) where
  carrier := {f | ∀ α, {β | p β = α ∧ f.coeff β ≠ 0}.Finite}
  zero_mem' α := Set.finite_empty.subset fun _ hβ => hβ.2 rfl
  one_mem' α := by
    classical
    refine (Set.finite_singleton (0 : H)).subset fun β hβ => ?_
    by_contra h
    exact hβ.2 (by rw [NovikovSeries.coeff_one, ite_eq_right (show ¬β = 0 from h)])
  add_mem' {f g} hf hg α := ((hf α).union (hg α)).subset fun β hβ => by
    by_cases h : f.coeff β = 0
    · refine Or.inr ⟨hβ.1, fun h' => hβ.2 ?_⟩
      rw [NovikovSeries.coeff_add, h, h', add_zero]
    · exact Or.inl ⟨hβ.1, h⟩
  neg_mem' {f} hf α := (hf α).subset fun β hβ =>
    ⟨hβ.1, fun h => hβ.2 (by change -(f.coeff β) = 0; simp [h])⟩
  mul_mem' {f g} hf hg α :=
    ((finite_pairs p hanti hf hg α).image fun q => q.1 + q.2).subset fun β hβ => by
      obtain ⟨u, v, huv, hu, hv⟩ := NovikovSeries.exists_add_eq_of_coeff_mul_ne_zero hβ.2
      exact ⟨(u, v), ⟨by rw [← map_add]; change p (u + v) = α; rw [huv]; exact hβ.1, hu, hv⟩, huv⟩




end HodgeAtoms.SourceMapInjective
