module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lam
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

set_option backward.isDefEq.respectTransparency false

open CartesianMonoidalCategory MonoidalCategory

set_option backward.isDefEq.respectTransparency.types false

/-- Evaluate the representing isomorphism in a fixed fibre, retaining both
the action and the comparison with evaluations at arbitrary presentations. -/
theorem exists_torsor_chart_evaluation {S U : Scheme.{u}}
    (H : Over S) [GrpObj H] (r : U ⟶ S)
    (a : QuotientStackObj H (Over.mk (𝟙 S)) (Over.mk (𝟙 S)))
    (b : QuotientStackObj H (Over.mk (𝟙 S)) (Over.mk r))
    (W₀ : Over S) (π₀ : W₀ ⟶ Over.mk r) [act : ModObj H W₀]
    [hT : IsFppfGTorsor (G := H) π₀] :
    let F := quotientSlice H (Over.mk (𝟙 S))
    let B := Over.mk r
    let R : B ⟶ Over.mk (𝟙 S) := Over.homMk r (Category.comp_id r)
    let q₁ := QuotientStack.pullbackObj R a
    let q₂ := b
    ∀ (E : yoneda.obj (Over.mk π₀.left : Over U) ≅
        (Over.iteratedSliceBackward B).op ⋙ F.presheafHom q₁ q₂),
    (∀ (V : Over B.left) (g : (Over.mk (V.hom ≫ B.hom) : Over S) ⟶ H)
          (φ : V ⟶ Over.mk π₀.left),
          letI := act
          let x : Over.mk (V.hom ≫ B.hom) ⟶ W₀ :=
            Over.homMk φ.left (by
              rw [← Over.w π₀, ← Category.assoc]
              exact congrArg (· ≫ r) (Over.w φ))
          let gx : V ⟶ Over.mk π₀.left :=
            Over.homMk (CartesianMonoidalCategory.lift g x ≫ γ[H, W₀]).left (by
              change ((CartesianMonoidalCategory.lift g x ≫ γ[H, W₀]).left) ≫
                π₀.left = V.hom
              have h1 : CartesianMonoidalCategory.lift g x ≫ γ[H, W₀] ≫ π₀ = x ≫ π₀ := by
                rw [hT.actOver, ← Category.assoc, CartesianMonoidalCategory.lift_snd]
              rw [← Over.comp_left]
              change (CartesianMonoidalCategory.lift g x ≫ γ[H, W₀] ≫ π₀).left = V.hom
              rw [h1, Over.comp_left]
              exact Over.w φ)
          let q₁V : QuotientStackObj H (Over.mk (𝟙 S))
              (Over.mk (V.hom ≫ B.hom) : Over S) :=
            QuotientStack.pullbackObj (Over.homMk V.hom rfl) q₁
          let q₂V : QuotientStackObj H (Over.mk (𝟙 S))
              (Over.mk (V.hom ≫ B.hom) : Over S) :=
            QuotientStack.pullbackObj (Over.homMk V.hom rfl) q₂
          ((E.hom.app (op V) gx).u : _) =
            CartesianMonoidalCategory.lift (q₁V.π ≫ g) (E.hom.app (op V) φ).u ≫
              q₂V.act.smul) →
    ∀ (T : Over S) (t : T ⟶ Over.mk r),
      let p : T ⟶ Over.mk (𝟙 S) := Over.homMk T.hom (Category.comp_id _)
      let C : QuotientStackObj H (Over.mk (𝟙 S)) T := (F.map t.op.toLoc).toFunctor.obj b
      ∃ (A : QuotientStackObj H (Over.mk (𝟙 S)) T)
        (c : (F.map p.op.toLoc).toFunctor.obj a ≅ A)
        (i : {x : T ⟶ W₀ // x ≫ π₀ = t} → QuotientStackHom A C),
        letI := C.act
        Function.Injective i ∧
        (∀ (x : {x : T ⟶ W₀ // x ≫ π₀ = t}) (g : T ⟶ H), (i ⟨g • x.val, by
          rw [Hom.smul_def, Category.assoc, hT.actOver, lift_snd_assoc, x.property]⟩).u =
            (A.π ≫ g) • (i x).u) ∧
        ∀ (x : {x : T ⟶ W₀ // x ≫ π₀ = t}) (w : T.left ⟶ U) (s : T.left ⟶ S)
          (hw : x.val.left ≫ π₀.left = w) (hs : w ≫ r = s),
          let Q : Over.mk (w ≫ r) ⟶ Over.mk r := Over.homMk w rfl
          let P : Over.mk (w ≫ r) ⟶ Over.mk (𝟙 S) :=
            Over.homMk s ((Category.comp_id s).trans hs.symm)
          HEq (lam (F := F) (x₁ := a) (x₂ := b) p t (c.hom ≫ i x))
            (lam (F := F) (x₁ := a) (x₂ := b) P Q
              ((F.mapComp' R.op.toLoc Q.op.toLoc P.op.toLoc
                (congrArg (fun g => Quiver.Hom.toLoc (Quiver.Hom.op g))
                  (show Q ≫ R = P from Over.OverMorphism.ext hs))).hom.toNatTrans.app a ≫
                E.hom.app (op (Over.mk w)) (Over.homMk x.val.left hw))) := by
  intro F B R q₁ q₂ E he T t
  obtain ⟨X, s, rfl⟩ : ∃ X : Scheme.{u}, ∃ s : X ⟶ S, T = Over.mk s :=
    ⟨T.left, T.hom, rfl⟩
  obtain ⟨w, hw, rfl⟩ : ∃ w : X ⟶ U, ∃ hw : w ≫ r = s, t = Over.homMk w hw :=
    ⟨t.left, Over.w t, Over.OverMorphism.ext rfl⟩
  subst s
  let T : Over S := Over.mk (w ≫ r)
  let t : T ⟶ Over.mk r := Over.homMk w rfl
  let p : T ⟶ Over.mk (𝟙 S) := Over.homMk (w ≫ r) (Category.comp_id _)
  let c := (Cat.Hom.toNatIso (F.mapComp' R.op.toLoc t.op.toLoc p.op.toLoc
    (congrArg (fun g => Quiver.Hom.toLoc (Quiver.Hom.op g))
      (show t ≫ R = p from Over.OverMorphism.ext rfl)))).app a
  let φ (x : {x : T ⟶ W₀ // x ≫ π₀ = t}) : Over.mk w ⟶ Over.mk π₀.left :=
    Over.homMk x.val.left (congrArg CommaMorphism.left x.property)
  refine ⟨(F.map t.op.toLoc).toFunctor.obj q₁, c,
    fun x => E.hom.app (op (Over.mk w)) (φ x), ?_, ?_, ?_⟩
  · intro x y hxy
    have hinj := ((isIso_iff_bijective (E.hom.app (op (Over.mk w)))).1 inferInstance).1
    have hleft : (φ x).left = (φ y).left := congrArg CommaMorphism.left (hinj hxy)
    exact Subtype.ext (Over.OverMorphism.ext hleft)
  · intro x g
    exact he (Over.mk w) g (φ x)
  · intro x w' s' hw' hs'
    have hw₀ : w' = w := hw'.symm.trans (Over.w (φ x))
    revert hw' hs'
    rw [hw₀]
    intro hx hs
    subst s'
    rfl

end HodgeAtoms.Stack
