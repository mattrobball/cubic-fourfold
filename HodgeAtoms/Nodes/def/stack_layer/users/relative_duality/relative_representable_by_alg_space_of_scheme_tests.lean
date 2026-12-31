module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.relative_algebraic_space

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Relative representability by algebraic spaces can be checked after pulling back to schemes
when the target is already an algebraic space. -/
@[blueprint "relative_representable_by_alg_space_of_scheme_tests"]
theorem relativelyRepresentableByAlgSpace_of_schemeTests
    {F : SchemePresheaf.{u}} {Y : AlgSpace.{u}} (f : F ⟶ Y.obj)
    (h : ∀ (T : Scheme.{u}) (g : yoneda.obj T ⟶ Y.obj),
      ∃ (Z : AlgSpace.{u})
        (k : AlgSpace.toPresheaf.obj Z ⟶ F)
        (q : AlgSpace.toPresheaf.obj Z ⟶ yoneda.obj T),
        IsPullback k q f g) :
    AlgSpace.toPresheaf.relativelyRepresentable f := by
  intro A g
  let P : SchemePresheaf.{u} := pullback f g
  have hP : IsAlgebraicSpace P := by
    apply isAlgebraicSpace_of_relative (pullback.snd f g) A.property
    intro T z
    obtain ⟨Z, k, q, hz⟩ := h T (z ≫ g)
    let r : AlgSpace.toPresheaf.obj Z ⟶ P :=
      pullback.lift k (q ≫ z) (by simpa [Category.assoc] using hz.w)
    have hr : IsPullback r q (pullback.snd f g) z := by
      apply (IsPullback.paste_horiz_iff (IsPullback.of_hasPullback f g) (by simp [r])).1
      simpa [r] using hz
    exact ⟨AlgSpace.toPresheaf.obj Z, r, q, hr, Z.property⟩
  let PSpace : AlgSpace.{u} := ⟨P, hP⟩
  let s : PSpace ⟶ A := AlgSpace.toPresheaf.preimage (pullback.snd f g)
  refine ⟨PSpace, s, pullback.fst f g, ?_⟩
  have hs : s.hom = pullback.snd f g := by
    change AlgSpace.toPresheaf.map s = pullback.snd f g
    exact AlgSpace.toPresheaf.map_preimage _
  change IsPullback (pullback.fst f g) s.hom f g
  rw [hs]
  exact IsPullback.of_hasPullback f g

end HodgeAtoms.Stack
