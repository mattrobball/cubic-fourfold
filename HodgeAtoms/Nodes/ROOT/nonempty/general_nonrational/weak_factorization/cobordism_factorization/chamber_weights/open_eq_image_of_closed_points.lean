module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Topology.JacobsonSpace

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Let `j : X ⟶ Y` be an open immersion of schemes whose underlying spaces are Jacobson, `S` an
open of `Y` containing no closed point outside the range of `j`, `U` an open of `X`, and `Q` a
predicate on closed points of `X` such that a closed point `x` has `j x ∈ S` exactly when `x ∈ U`
and `Q x`. Then the preimage of `S` is an open inside `U`, its closed points are those of `U`
satisfying `Q`, and `S` is its image under `j`. -/
@[blueprint "open_eq_image_of_closed_points"]
theorem open_eq_image_of_closedPoints {X Y : Scheme} (j : X ⟶ Y) [IsOpenImmersion j]
    [JacobsonSpace X] [JacobsonSpace Y] (S : Y.Opens) (U : X.Opens) (Q : closedPoints X → Prop)
    (hkey : ∀ x : closedPoints X, j x.val ∈ S ↔ x.val ∈ U ∧ Q x)
    (hbd : ∀ ζ : closedPoints Y, ζ.val ∉ Set.range j → ζ.val ∉ S) :
    ∃ W : X.Opens, W ≤ U ∧ (∀ x : closedPoints X, x.val ∈ W ↔ x.val ∈ U ∧ Q x) ∧
      S = j.opensFunctor.obj W := by
  let Wo : X.Opens := j ⁻¹ᵁ S
  have hWU : Wo ≤ U := by
    intro p hp
    by_contra hpU
    obtain ⟨q, ⟨hqW, hqU⟩, hqc⟩ := nonempty_inter_closedPoints
      (Z := (Wo : Set X) ∩ (U : Set X)ᶜ) ⟨p, hp, hpU⟩
      (Wo.isOpen.isLocallyClosed.inter U.isOpen.isClosed_compl.isLocallyClosed)
    exact hqU ((hkey ⟨q, hqc⟩).1 hqW).1
  refine ⟨Wo, hWU, fun x => hkey x, ?_⟩
  apply le_antisymm
  · intro ξ hξ
    by_cases hξr : ξ ∈ Set.range j
    · obtain ⟨x, rfl⟩ := hξr
      exact ⟨x, hξ, rfl⟩
    · exfalso
      obtain ⟨ζ, ⟨hζS, hζr⟩, hζc⟩ := nonempty_inter_closedPoints
        (Z := (S : Set Y) ∩ (Set.range j)ᶜ) ⟨ξ, hξ, hξr⟩
        (S.isOpen.isLocallyClosed.inter
          j.isOpenEmbedding.isOpen_range.isClosed_compl.isLocallyClosed)
      exact hbd ⟨ζ, hζc⟩ hζr hζS
  · rintro _ ⟨x, hx, rfl⟩
    exact hx

end HodgeAtoms
