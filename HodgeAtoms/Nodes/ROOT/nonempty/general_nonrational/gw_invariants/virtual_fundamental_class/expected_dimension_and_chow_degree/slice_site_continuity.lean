module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Comma.Over.Basic

public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Sites.Over

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Slice equivalences lift compatible families and covering sieves. -/
theorem continuous_cocontinuous_of_slice_equivalences
    {C D : Type*} [Category* C] [Category* D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (R : C ⥤ D)
    (he : ∀ X, (Over.post (X := X) R).IsEquivalence)
    (hcov : ∀ X (T : Sieve X), T ∈ J X ↔ T.functorPushforward R ∈ K (R.obj X)) :
    (∀ X, (Over.post (X := X) R).IsDenseSubsite (J.over X) (K.over (R.obj X))) ∧
      R.IsContinuous J K ∧ R.IsCocontinuous J K := by
  refine ⟨?_, ?_, ?_⟩
  · intro X
    have := he X
    refine { functorPushforward_mem_iff := fun {Y S} => ?_ }
    rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_functorPushforward_post]
    exact (hcov _ _).symm
  · refine Functor.isContinuous_of_coverPreserving ?_ ⟨fun {_ T} h => (hcov _ T).mp h⟩
    constructor
    intro P Z T x hx Y₁ Y₂ X f₁ f₂ g₁ g₂ hg₁ hg₂ h
    let L := Over.post (X := Z) R
    have : L.IsEquivalence := he Z
    let W := Over.mk (f₁ ≫ R.map g₁)
    let U := L.objPreimage W
    let e : L.obj U ≅ W := L.objObjPreimageIso W
    let a : W ⟶ L.obj (Over.mk g₁) := Over.homMk f₁ rfl
    let b : W ⟶ L.obj (Over.mk g₂) := Over.homMk f₂ h.symm
    let s : U ⟶ Over.mk g₁ := L.preimage (e.hom ≫ a)
    let t : U ⟶ Over.mk g₂ := L.preimage (e.hom ≫ b)
    have hs : R.map s.left = e.hom.left ≫ f₁ :=
      congrArg (fun k => k.left) (L.map_preimage (e.hom ≫ a))
    have ht : R.map t.left = e.hom.left ≫ f₂ :=
      congrArg (fun k => k.left) (L.map_preimage (e.hom ≫ b))
    have eq := hx s.left t.left hg₁ hg₂ ((Over.w s).trans (Over.w t).symm)
    change P.obj.map (R.map s.left).op (x g₁ hg₁) =
      P.obj.map (R.map t.left).op (x g₂ hg₂) at eq
    rw [hs, ht] at eq
    let i := (Over.forget (R.obj Z)).mapIso e
    apply (P.obj.mapIso i.op).toEquiv.injective
    simp only [Iso.toEquiv_fun, Functor.mapIso_hom, Iso.op_hom, ← Functor.map_comp_apply]
    exact eq
  · constructor
    intro Z T hT
    apply (hcov Z _).mpr
    refine K.superset_covering ?_ hT
    intro X f hf
    let L := Over.post (X := Z) R
    have : L.IsEquivalence := he Z
    let U := L.objPreimage (Over.mk f)
    let e : L.obj U ≅ Over.mk f := L.objObjPreimageIso _
    refine ⟨U.left, U.hom, e.inv.left, ?_, (Over.w e.inv).symm⟩
    change T (R.map U.hom)
    have hw : e.hom.left ≫ f = R.map U.hom := Over.w e.hom
    rw [← hw]
    exact T.downward_closed hf _

end HodgeAtoms.Stack
