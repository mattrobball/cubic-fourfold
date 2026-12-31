module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

public section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

/-- A lift of a family to the torsor trivializes its relative target.
The formula on arbitrary source schemes identifies the mixed map on curves. -/
theorem verticalAssociatedTrivialization {S : Scheme} {G U X B V : Over S}
    {actU : G ⊗ U ⟶ U} {actX : G ⊗ X ⟶ X} {π : U ⟶ B} {Y : Over B.left}
    {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (h : IsAlgebraicAssociatedBundle actU actX π Y cover) (u : V ⟶ U) :
    ∃ e : pullback X.hom V.hom ≅ pullback Y.hom (u ≫ π).left,
      e.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      ∀ {C : Scheme} (g : C ⟶ pullback X.hom V.hom) (j : C ⟶ (U ⊗ X).left),
        j ≫ (fst U X).left = g ≫ pullback.snd _ _ ≫ u.left →
        j ≫ (snd U X).left = g ≫ pullback.fst _ _ →
        g ≫ e.hom ≫ pullback.fst _ _ = j ≫ cover.left := by
  have hpb : IsPullback cover.left (fst U X).left Y.hom π.left :=
    ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp h).1.map (Over.forget S)
  have hr : IsPullback (snd U X).left (fst U X).left X.hom U.hom :=
    (IsPullback.of_hasPullback U.hom X.hom).flip
  let k := hr.lift (pullback.fst X.hom V.hom) (pullback.snd X.hom V.hom ≫ u.left)
    (by rw [Category.assoc, Over.w, pullback.condition])
  have hf : k ≫ (fst U X).left = pullback.snd _ _ ≫ u.left := hr.lift_snd _ _ _
  have hs : k ≫ (snd U X).left = pullback.fst _ _ := hr.lift_fst _ _ _
  have hl : IsPullback k (pullback.snd X.hom V.hom) (fst U X).left u.left := by
    refine IsPullback.of_right ?_ hf hr
    rw [hs, Over.w]
    exact IsPullback.of_hasPullback _ _
  have ht : IsPullback (k ≫ cover.left) (pullback.snd X.hom V.hom) Y.hom (u ≫ π).left :=
    hl.paste_horiz hpb
  refine ⟨ht.isoPullback, ht.isoPullback_hom_snd, ?_⟩
  intro C g j hj₁ hj₂
  have he : g ≫ k = j := hr.hom_ext (by rw [Category.assoc, hs, hj₂])
    (by rw [Category.assoc, hf, hj₁])
  rw [ht.isoPullback_hom_fst, ← Category.assoc, he]

end HodgeAtoms
