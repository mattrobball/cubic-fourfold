module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms

universe u

/-- Pullbacks of a nilpotent closed immersion of algebraic spaces to schemes are nilpotent
closed immersions of schemes: the pullback of a representable morphism along a map from a
scheme is representable, and the two pullback squares of the same cospan are identified by
uniqueness of pullbacks in the category of algebraic spaces. -/
@[blueprint "nilpotent_closed_immersion_of_cartesian"]
theorem nilpotent_closed_immersion_of_cartesian {X₀ X : AlgSpace.{u}} (j : X₀ ⟶ X)
    (hj : MorphismProperty.presheaf
      (fun _ _ k => IsClosedImmersion k ∧ IsNilpotent (Scheme.Hom.ker k)) j.hom)
    {V V' : Scheme.{u}} (v : AlgSpace.ofScheme.obj V ⟶ X₀) (v' : AlgSpace.ofScheme.obj V' ⟶ X)
    (i : V ⟶ V') (hsq : IsPullback (AlgSpace.ofScheme.map i) v v' j) :
    IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i) := by
  obtain ⟨W, k, z, shouldBePullback⟩ := hj.1 v'.hom
  let z' : AlgSpace.ofScheme.obj W ⟶ X₀ := ⟨z⟩
  have hp' : IsPullback (AlgSpace.toPresheaf.map z')
      (AlgSpace.toPresheaf.map (AlgSpace.ofScheme.map k))
      (AlgSpace.toPresheaf.map j) (AlgSpace.toPresheaf.map v') := by
    with_unfolding_all exact shouldBePullback
  have hp : IsPullback z' (AlgSpace.ofScheme.map k) j v' :=
    hp'.of_map_of_faithful AlgSpace.toPresheaf
  let e : V ≅ W := AlgSpace.ofScheme.preimageIso (hsq.flip.isoIsPullback _ _ hp)
  have he : e.hom ≫ k = i := by
    apply AlgSpace.ofScheme.map_injective
    rw [Functor.map_comp]
    change AlgSpace.ofScheme.map (AlgSpace.ofScheme.preimage
      (hsq.flip.isoIsPullback _ _ hp).hom) ≫ AlgSpace.ofScheme.map k = AlgSpace.ofScheme.map i
    rw [Functor.map_preimage]
    exact hsq.flip.isoIsPullback_hom_snd _ _ hp
  obtain ⟨hci, hnil⟩ := hj.2 v'.hom z k shouldBePullback
  rw [← he]
  letI : IsClosedImmersion k := hci
  exact ⟨inferInstance, by rw [Scheme.Hom.ker_comp_of_isIso]; exact hnil⟩

end HodgeAtoms
