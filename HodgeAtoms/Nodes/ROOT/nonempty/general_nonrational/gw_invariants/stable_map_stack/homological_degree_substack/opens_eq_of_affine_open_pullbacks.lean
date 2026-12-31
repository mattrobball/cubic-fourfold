module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

/-- Open subsets of a scheme are detected on affine open subschemes. -/
@[blueprint "opens_eq_of_affine_open_pullbacks"]
theorem opens_eq_of_affine_open_pullbacks
    (S : Scheme) (A B : S.Opens)
    (h : ∀ (U : Scheme) (i : U ⟶ S) [IsAffine U] [IsOpenImmersion i],
      i ⁻¹' (A : Set S) = i ⁻¹' (B : Set S)) :
    A = B := by
  apply SetLike.ext
  intro x
  change x ∈ (A : Set S) ↔ x ∈ (B : Set S)
  constructor
  · intro hxA
    obtain ⟨W, hWaff, hxW, hWA⟩ :=
      AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxA
    let U : Scheme := W
    let i : U ⟶ S := W.ι
    letI : IsAffine U := hWaff
    letI : IsOpenImmersion i := by infer_instance
    let y : U := ⟨x, hxW⟩
    have hy : y ∈ i ⁻¹' (B : Set S) := by
      rw [← h U i]
      change i y ∈ (A : Set S)
      change x ∈ (A : Set S)
      exact hWA hxW
    change x ∈ (B : Set S) at hy
    exact hy
  · intro hxB
    obtain ⟨W, hWaff, hxW, hWB⟩ :=
      AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxB
    let U : Scheme := W
    let i : U ⟶ S := W.ι
    letI : IsAffine U := hWaff
    letI : IsOpenImmersion i := by infer_instance
    let y : U := ⟨x, hxW⟩
    have hy : y ∈ i ⁻¹' (A : Set S) := by
      rw [h U i]
      change i y ∈ (B : Set S)
      change x ∈ (B : Set S)
      exact hWB hxW
    change x ∈ (A : Set S) at hy
    exact hy

end HodgeAtoms
