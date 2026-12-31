module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
import StacksFrontier.AlgebraicGeometry.Groupoids.FieldExtensionEvaluation
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

public section

open CategoryTheory Limits AlgebraicGeometry Stacks.Groupoids

universe u

namespace HodgeAtoms.Stack

/-- The source of the target slice has isomorphic base changes along source and target
over the arrow scheme. -/
theorem sliceSource_pullback_iso {S : Scheme.{u}} (G : GroupoidScheme S) {Z : Scheme.{u}}
    (g : Z ⟶ G.objects.left) :
    let f := pullback.snd g G.target.left ≫ G.source.left
    Nonempty (Over.mk (pullback.snd f G.source.left) ≅ Over.mk (pullback.snd f G.target.left)) := by
  let P := (pullback G.source G.target).left
  let a : P ⟶ G.arrows.left := (pullback.fst G.source G.target).left
  let b : P ⟶ G.arrows.left := (pullback.snd G.source G.target).left
  let t := G.target.left
  let s := G.source.left
  have hcomp : IsPullback G.comp.left b s s :=
    G.comp_source_isPullback.map (Over.forget S)
  have hfst : IsPullback a b s t :=
    G.fst_snd_isPullback.map (Over.forget S)
  have ht : G.comp.left ≫ t = a ≫ t :=
    congrArg (fun k : (pullback G.source G.target) ⟶ G.objects => k.left) G.target_comp
  -- Both squares have the same base change along g when projected via the target.
  let d := a ≫ t
  let q := pullback.snd g d
  have compare (c : P ⟶ G.arrows.left) (u : G.arrows.left ⟶ G.objects.left)
      (h : IsPullback c b s u) (e : c ≫ t = d) :
      Over.mk (q ≫ b) ≅ Over.mk (pullback.snd (pullback.snd g t ≫ s) u) := by
    have outer : IsPullback (pullback.fst g d) q g (c ≫ t) := by
      rw [e]
      exact IsPullback.of_hasPullback g d
    have left := outer.of_right' (IsPullback.of_hasPullback g t)
    have whole := left.paste_vert h
    exact Over.isoMk whole.isoPullback whole.isoPullback_hom_snd
  exact ⟨(compare G.comp.left s hcomp ht).symm ≪≫ compare a t hfst rfl⟩

end HodgeAtoms.Stack
