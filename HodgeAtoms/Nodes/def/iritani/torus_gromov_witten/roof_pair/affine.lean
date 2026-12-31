module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.piece_descriptions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- A proposed map on complex points into an open of affine space lifts to a
scheme map if its coordinates are the values of global regular functions. -/
theorem exists_map_of_affine_coordinates {ι : Type} {U V : Over S}
    [LocallyOfFiniteType U.hom]
    (ε : V ⟶ Over.mk (AffineSpace ι S ↘ S)) [IsOpenImmersion ε.left]
    (f : ComplexPoint U → ComplexPoint V) (v : ι → Γ(U.left, ⊤))
    (hv : ∀ (u : ComplexPoint U) (j : ι),
      ((f u) ≫ ε).left.appTop (AffineSpace.coord S j) = u.left.appTop (v j)) :
    ∃ F : U ⟶ V, ∀ u : ComplexPoint U, u ≫ F = f u := by
  let g := AffineSpace.homOfVector U.hom v
  have hg : g ≫ (AffineSpace ι S ↘ S) = U.hom := AffineSpace.homOfVector_over _ _
  have h (u : ComplexPoint U) : u.left ≫ g = (f u ≫ ε).left := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, hg]
      exact u.w.trans (f u ≫ ε).w.symm
    · intro j
      rw [hv, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      exact congrArg u.left.appTop (AffineSpace.homOfVector_appTop_coord U.hom v j)
  have ho : g ⁻¹ᵁ ε.left.opensRange = ⊤ := by
    apply opens_eq_of_closedPoints U.hom
    intro x
    obtain ⟨u, rfl⟩ := (ClosedPointAction.closedPointEquiv U.hom).surjective x
    refine iff_of_true ?_ trivial
    rw [ClosedPointAction.closedPointEquiv_val]
    change g (u.left (IsLocalRing.closedPoint ℂ)) ∈ Set.range ε.left
    refine ⟨(f u).left (IsLocalRing.closedPoint ℂ), ?_⟩
    exact congrArg (fun k => (k : S ⟶ AffineSpace ι S) (IsLocalRing.closedPoint ℂ)) (h u).symm
  have hr : Set.range g ⊆ Set.range ε.left := by
    rintro _ ⟨x, rfl⟩
    change x ∈ g ⁻¹ᵁ ε.left.opensRange
    rw [ho]
    trivial
  let l := IsOpenImmersion.lift ε.left g hr
  have hl : l ≫ ε.left = g := IsOpenImmersion.lift_fac _ _ _
  let F : U ⟶ V := Over.homMk l (by
    rw [← ε.w, ← Category.assoc, hl]
    exact hg)
  refine ⟨F, fun u => ?_⟩
  apply Over.OverMorphism.ext
  apply (cancel_mono ε.left).mp
  change (u.left ≫ l) ≫ ε.left = (f u ≫ ε).left
  rw [Category.assoc, hl]
  exact h u

end HodgeAtoms
