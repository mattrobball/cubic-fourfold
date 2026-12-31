module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.AffineScheme

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Over an affine open `V` of the base, the part of an affine-line chart is an affine open:
it is the image under the open immersion `j` of the preimage of `V` under the affine projection
`A¹_Y ⟶ Y`. -/
theorem isAffineOpen_opensRange_inf_preimage {P Y : Scheme.{u}} (r : P ⟶ Y)
    (j : AffineSpace PUnit Y ⟶ P) [IsOpenImmersion j]
    (hj : j ≫ r = AffineSpace PUnit Y ↘ Y) (V : Y.Opens) (hV : IsAffineOpen V) :
    IsAffineOpen (j.opensRange ⊓ r ⁻¹ᵁ V) := by
  rw [← Scheme.Hom.image_preimage_eq_opensRange_inf]
  have h : j ⁻¹ᵁ r ⁻¹ᵁ V = (AffineSpace PUnit Y ↘ Y) ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, hj]
  have h' : IsAffineOpen (j ⁻¹ᵁ r ⁻¹ᵁ V) := by
    rw [h]
    exact hV.preimage (AffineSpace PUnit Y ↘ Y)
  exact h'.image_of_isOpenImmersion j

/-- The two affine-line charts of a two-chart model cover the total space. -/
theorem opensRange_sup_opensRange_eq_top {P Y : Scheme.{u}}
    (j0 j1 : AffineSpace PUnit Y ⟶ P) [IsOpenImmersion j0] [IsOpenImmersion j1]
    (s0 s1 : Y ⟶ P)
    (_hs0 : s0 = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j0)
    (hs1 : s1 = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j1)
    (hr0 : Set.range j0 = (Set.range s1)ᶜ) (_hr1 : Set.range j1 = (Set.range s0)ᶜ) :
    j0.opensRange ⊔ j1.opensRange = ⊤ := by
  apply TopologicalSpace.Opens.ext
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x ∈ Set.range j0
  · exact Set.mem_union_left _ hx
  · refine Set.mem_union_right _ ?_
    have hx' : x ∈ Set.range s1 := by
      have h := hx
      rw [hr0] at h
      simpa using h
    rw [hs1] at hx'
    exact Set.range_comp_subset_range _ _ hx'

end HodgeAtoms

end
