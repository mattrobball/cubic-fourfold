module

public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.two_term_quasi_iso_slice_fp
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.two_term_slice_exact_helper
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# The slice-site steps of the fiber product construction

The three slice-site properties of the fiber product of an object of `[B'/A'](U)` along a chain
map inducing isomorphisms on kernels and cokernels: local nonemptiness, simple transitivity of the
action, and the isomorphism of its pushforward with the given object. They are stated with the
fiber product presheaf of `two_term_quasi_iso_slice_fp.lean` and proved from the local exactness
lemmas of `two_term_slice_exact_helper.lean` (which itself imports the fiber product file, so the
statements live here rather than beside the construction).
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

section Slice

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {d : A ⟶ B} {d' : A' ⟶ B'}
  [HasKernel d] [HasKernel d'] [HasCokernel d] [HasCokernel d']

/-- On the slice site, the fiber product of an object of `[B'/A'](U)` along a quasi-isomorphism
`(φ₀, φ₁)` is locally nonempty. -/
theorem twoTermEssSurjFpSheaf_coversTop_slice
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hker : IsIso (Limits.kernel.map d d' φ₀ φ₁ comm))
    (hcoker : IsIso (Limits.cokernel.map d d' φ₀ φ₁ comm.symm))
    (U : C) (y : QuotientObject (J.over U) (A'.over U) (B'.over U)
      ((J.overPullback AddCommGrpCat U).map d')) :
    (J.over U).CoversTop
      fun W : {W : Over U // Nonempty
        ((twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁) y).obj.obj (op W))} ↦
        W.val := by
  exact TwoTermSliceExact.twoTermEssSurjFpSheaf_coversTop_slice_aux
    J φ₀ φ₁ comm hker hcoker U y (twoTermEssSurjFpPresheaf_isSheaf _ _ y)

/-- On the slice site, the action on the fiber product along a quasi-isomorphism `(φ₀, φ₁)`
is simply transitive on sections over each object `W` of the slice. -/
theorem twoTermEssSurjFpSheaf_bijective_slice
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hker : IsIso (Limits.kernel.map d d' φ₀ φ₁ comm))
    (hcoker : IsIso (Limits.cokernel.map d d' φ₀ φ₁ comm.symm))
    (U : C) (y : QuotientObject (J.over U) (A'.over U) (B'.over U)
      ((J.overPullback AddCommGrpCat U).map d')) :
    ∀ (W : (Over U)ᵒᵖ), Function.Bijective fun x :
      ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj W ×
        (twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁) y).obj.obj W ↦
        (twoTermEssSurjFpSmulAdd ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁)
          ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk comm)).w y
          ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm x.1).toAdd x.2, x.2) := by
  exact TwoTermSliceExact.twoTermEssSurjFpSheaf_bijective_slice_aux
    J φ₀ φ₁ comm hker hcoker U y (twoTermEssSurjFpPresheaf_isSheaf _ _ y)

/-- On the slice site, suppose `x` has the fiber product torsor of `y` along a quasi-isomorphism
and its map to `B` is the second projection. Then its pushforward is isomorphic to `y` by the
map sending the class of `((p', b), ν)` to `ν • p'`. -/
theorem twoTermEssSurjFpIso_slice
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hker : IsIso (Limits.kernel.map d d' φ₀ φ₁ comm))
    (hcoker : IsIso (Limits.cokernel.map d d' φ₀ φ₁ comm.symm))
    (U : C) (y : QuotientObject (J.over U) (A'.over U) (B'.over U)
      ((J.overPullback AddCommGrpCat U).map d'))
    (x : QuotientObject (J.over U) (A.over U) (B.over U)
      ((J.overPullback AddCommGrpCat U).map d))
    (hx : x.torsor = twoTermEssSurjFpTorsor ((J.overPullback AddCommGrpCat U).map φ₀)
        ((J.overPullback AddCommGrpCat U).map φ₁)
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk comm)).w y
        (twoTermEssSurjFpSheaf_coversTop_slice φ₀ φ₁ comm hker hcoker U y)
        (twoTermEssSurjFpSheaf_bijective_slice φ₀ φ₁ comm hker hcoker U y)
        (twoTermEssSurjFpTorsor_map_smul_slice φ₀ φ₁ comm U y))
    (htoB : ∀ (W : (Over U)ᵒᵖ)
        (q : (twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁) y).obj.obj W),
      x.toB W.unop (cast (congrArg
        (fun T : Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)) =>
          T.sheaf.obj.obj W) hx.symm) q) = q.1.2) :
    let restrict := J.overPullback AddCommGrpCat U
    let φG := (abelianSheafToGrpSheaf (J.over U)).map (restrict.map φ₀)
    ∃ e : QuotientObject.pushforwardObj (restrict.map φ₀) (restrict.map φ₁)
        (restrict.map_commSq (CommSq.mk comm)).w x ≅ y,
      ∀ (W : (Over U)ᵒᵖ) (p : x.torsor.sheaf.obj.obj W)
        (ν : ((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj W),
        e.hom.toIso.hom.hom.hom.app W (ν • (x.torsor.toMap φG).hom.app W p) =
          ν • (cast (congrArg (fun T : Sheaf.Torsor _ => T.sheaf.obj.obj W) hx) p).1.1 := by
  revert hx htoB
  obtain ⟨T, toB, htoB_natural, hequivariant⟩ := x
  intro hx
  cases hx
  intro htoB
  exact TwoTermSliceExact.twoTermEssSurjFpIso_slice_aux
    J φ₀ φ₁ comm hker hcoker U y (twoTermEssSurjFpPresheaf_isSheaf _ _ y)
    (twoTermEssSurjFpSheaf_coversTop_slice φ₀ φ₁ comm hker hcoker U y)
    (twoTermEssSurjFpSheaf_bijective_slice φ₀ φ₁ comm hker hcoker U y)
    (twoTermEssSurjFpTorsor_map_smul_slice φ₀ φ₁ comm U y)
    ⟨_, toB, htoB_natural, hequivariant⟩ rfl
    (fun W q => htoB (op W) q)

end Slice

end HodgeAtoms.Stack
