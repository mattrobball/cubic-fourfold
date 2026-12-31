module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.Groupoids.InvariantSubscheme.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.ConstructingInvariantOpens
import StacksFrontier.AlgebraicGeometry.Morphisms.RingMapProperty.LocallyOfType
import StacksFrontier.AlgebraicGeometry.Descent.FppfLocalOnBase.Entries

public section

open CategoryTheory Limits AlgebraicGeometry Stacks.Groupoids

universe u

namespace HodgeAtoms.Stack

/-- Finiteness and surjectivity extend to the saturation of an open when the two
pullbacks along the groupoid are isomorphic over its arrow scheme. -/
theorem exists_invariant_open_finite_surjective {S : Scheme.{u}} (G : GroupoidScheme S)
    [Smooth G.target.left] {Y : Scheme.{u}} (f : Y ⟶ G.objects.left)
    (e : Over.mk (pullback.snd f G.source.left) ≅ Over.mk (pullback.snd f G.target.left))
    (W : G.objects.left.Opens) (hne : (W : Set G.objects.left).Nonempty)
    [IsFinite (f ∣_ W)] [Surjective (f ∣_ W)] :
    ∃ V : G.objects.left.Opens, W ≤ V ∧ IsInvariantOpen G V ∧ IsFinite (f ∣_ V) ∧
      Surjective (f ∣_ V) := by
  obtain ⟨V, hV, hWV, hinv⟩ :=
    Stacks.AlgebraicGeometry.GroupoidScheme.exists_isInvariantOpen_eq_target_image_source_preimage
      G G.target.left.isOpenMap W
  refine ⟨V, hWV, hinv, ?_⟩
  let O := G.source.left ⁻¹ᵁ W
  have hO : O ≤ G.target.left ⁻¹ᵁ V := by
    intro x hx
    show G.target.left x ∈ (V : Set G.objects.left)
    rw [hV]
    exact ⟨x, hx, rfl⟩
  let t := G.target.left.resLE V O hO
  have ht : t ≫ V.ι = O.ι ≫ G.target.left := G.target.left.resLE_comp_ι hO
  have : Smooth t := Stacks.AlgebraicGeometry.smooth_resLE (f := G.target.left)
    inferInstance V O hO
  have : Surjective t := by
    refine ⟨fun y => ?_⟩
    have hy : V.ι y ∈ (V : Set G.objects.left) := y.property
    rw [hV] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    let z : O.toScheme := ⟨x, hx⟩
    refine ⟨z, V.ι.injective ?_⟩
    calc
      V.ι (t z) = (t ≫ V.ι) z := (Scheme.Hom.comp_apply t V.ι z).symm
      _ = (O.ι ≫ G.target.left) z := congrArg (fun k : O.toScheme ⟶ G.objects.left => k z) ht
      _ = V.ι y := (Scheme.Hom.comp_apply O.ι G.target.left z).trans hxy
  -- Use the target pullback itself as a model for the source pullback.
  let a := e.inv.left ≫ pullback.fst f G.source.left
  have he : e.inv.left ≫ pullback.snd f G.source.left = pullback.snd f G.target.left :=
    Over.w e.inv
  have hs : IsPullback a (pullback.snd f G.target.left) f G.source.left := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ ((Over.forget _).mapIso e.symm) rfl he
    dsimp only [a]
    rw [Category.assoc, pullback.condition, ← Category.assoc, he]
  have descend (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
      [P.IsLocalAtTarget Scheme.fppfPrecoverage] (hW : P (f ∣_ W)) : P (f ∣_ V) := by
    apply (MorphismProperty.IsLocalAtTarget.iff_of_forall_pullbackSnd
      (P := P) t.singleton_mem_fppfPrecoverage).mpr
    intro U g _ hg
    cases hg
    -- Paste with the restriction square, then split off the target pullback.
    have outer := (IsPullback.of_hasPullback (f ∣_ V) t).paste_horiz
      (isPullback_morphismRestrict f V).flip
    rw [ht] at outer
    have mid := outer.of_right' (IsPullback.of_hasPullback f G.target.left)
    have src := mid.paste_horiz hs
    rw [← (isPullback_morphismRestrict G.source.left W).w] at src
    exact MorphismProperty.of_isPullback (src.of_right'
      (isPullback_morphismRestrict f W).flip) hW
  have := Stacks.Descent.isFinite_isStableUnderBaseChange_and_isLocalAtTarget_fpqc_fppf.{u}.2.2
  have := Stacks.Descent.surjective_isStableUnderBaseChange_and_isLocalAtTarget_fpqc_fppf.{u}.2.2
  exact ⟨descend @IsFinite inferInstance, descend @Surjective inferInstance⟩

end HodgeAtoms.Stack
