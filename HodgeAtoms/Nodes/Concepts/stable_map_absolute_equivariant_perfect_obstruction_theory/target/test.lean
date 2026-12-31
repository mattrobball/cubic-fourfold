module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.over_tensor_is_pullback
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

public section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
namespace HodgeAtoms
universe u

/-- On a test carrying a lift to the principal bundle the associated target
is isomorphic to the original target over the test. Keep both coordinates
of the lift so that the resulting map can be compared on overlaps. -/
theorem associatedBundleTestIso {S : Scheme.{u}} {G U X B : Over S}
    {actU : G ⊗ U ⟶ U} {actX : G ⊗ X ⟶ X} {π : U ⟶ B} {Y : Over B.left}
    {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (ha : IsAlgebraicAssociatedBundle actU actX π Y cover)
    {V : Scheme.{u}} (v : V ⟶ S) (u : V ⟶ U.left) (hu : u ≫ U.hom = v) :
    ∃ (e : pullback X.hom v ≅ pullback Y.hom (u ≫ π.left))
      (j : pullback X.hom v ⟶ (U ⊗ X).left),
      e.hom ≫ pullback.snd _ _ = pullback.snd X.hom v ∧
      e.hom ≫ pullback.fst _ _ = j ≫ cover.left ∧
      j ≫ (fst U X).left = pullback.snd X.hom v ≫ u ∧
      j ≫ (snd U X).left = pullback.fst X.hom v := by
  have hc : IsPullback cover.left (fst U X).left Y.hom π.left :=
    ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp ha).1.map (Over.forget S)
  have ht := (isPullback_overTensor U X).flip
  have w : pullback.fst X.hom v ≫ X.hom = (pullback.snd X.hom v ≫ u) ≫ U.hom := by
    rw [Category.assoc, hu, pullback.condition]
  let j := ht.lift _ _ w
  have hf : j ≫ (fst U X).left = pullback.snd X.hom v ≫ u := ht.lift_snd _ _ w
  have hs : j ≫ (snd U X).left = pullback.fst X.hom v := ht.lift_fst _ _ w
  have hp : IsPullback j (pullback.snd X.hom v) (fst U X).left u := by
    refine IsPullback.of_right ?_ hf ht
    rw [hs, hu]
    exact IsPullback.of_hasPullback _ _
  have h := hp.paste_horiz hc
  exact ⟨h.isoPullback, j, h.isoPullback_hom_snd, h.isoPullback_hom_fst, hf, hs⟩

end HodgeAtoms
