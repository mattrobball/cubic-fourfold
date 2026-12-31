module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Restrict

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- Two morphisms to `Y'` are equal if they agree after a morphism `r : Y' ⟶ Y` which is an
isomorphism over an open set containing their common image in `Y`. -/
theorem eq_of_comp_eq_of_isIso_restrict {Z Y Y' : Scheme.{u}} (r : Y' ⟶ Y) (W : Y.Opens)
    [IsIso (r ∣_ W)] (f g : Z ⟶ Y') (h : f ≫ r = g ≫ r) (hW : ∀ z, (f ≫ r) z ∈ W) : f = g := by
  have hf : Set.range f ⊆ Set.range (r ⁻¹ᵁ W).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hW z
  have hg : Set.range g ⊆ Set.range (r ⁻¹ᵁ W).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    have h1 := hW z
    rw [h] at h1
    exact h1
  rw [← IsOpenImmersion.lift_fac (r ⁻¹ᵁ W).ι f hf, ← IsOpenImmersion.lift_fac (r ⁻¹ᵁ W).ι g hg]
  congr 1
  rw [← cancel_mono (r ∣_ W), ← cancel_mono W.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
    IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac_assoc, h]

/-- Let `r : Y' ⟶ Y` be a separated morphism that is an isomorphism over the open set `W`. A closed
immersion into `Y` with image in `W` lifts to a closed immersion into `Y'`, whose image is the
preimage of the given one. -/
theorem exists_closedImmersion_lift {X Y Y' : Scheme.{u}} (r : Y' ⟶ Y) [IsSeparated r]
    (W : Y.Opens) [IsIso (r ∣_ W)] (s : X ⟶ Y) [IsClosedImmersion s] (hs : ∀ x, s x ∈ W) :
    ∃ s' : X ⟶ Y', s' ≫ r = s ∧ IsClosedImmersion s' ∧ Set.range s' = r ⁻¹' Set.range s := by
  have hrange : Set.range s ⊆ Set.range W.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hs x
  let s' : X ⟶ Y' := IsOpenImmersion.lift W.ι s hrange ≫ inv (r ∣_ W) ≫ (r ⁻¹ᵁ W).ι
  have h : s' ≫ r = s := by
    simp only [s', Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
      IsOpenImmersion.lift_fac]
  have hc : IsClosedImmersion (s' ≫ r) := by rwa [h]
  refine ⟨s', h, IsClosedImmersion.of_comp s' r, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, congrArg (fun k : X ⟶ Y => k x) h.symm⟩
  · rintro y ⟨x, hx⟩
    have hx' : r (s' x) = s x := congrArg (fun k : X ⟶ Y => k x) h
    have hy : y ∈ r ⁻¹ᵁ W := by
      change r y ∈ W
      rw [← hx]
      exact hs x
    have hy' : s' x ∈ r ⁻¹ᵁ W := by
      change r (s' x) ∈ W
      rw [hx']
      exact hs x
    have h1 : (r ∣_ W) ⟨s' x, hy'⟩ = (r ∣_ W) ⟨y, hy⟩ := by
      apply Subtype.ext
      refine (morphismRestrict_base_coe r W _).trans
        (Eq.trans ?_ (morphismRestrict_base_coe r W _).symm)
      exact hx'.trans hx
    exact ⟨x, congrArg Subtype.val ((r ∣_ W).isOpenEmbedding.injective h1)⟩

end HodgeAtoms
