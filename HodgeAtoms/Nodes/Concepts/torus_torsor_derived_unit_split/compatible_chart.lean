module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lam
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.test_scheme_torsor
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.compatible_slice_chart
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open TauCeti.AlgebraicGeometry.Spaces CartesianMonoidalCategory MonoidalCategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Choose an affine torsor, a representing isomorphism compatible with
translation, and a Cartesian section pair with a common point formula. -/
theorem exists_compatible_torsor_chart_pair {S U : Scheme.{u}}
    (H : Over S) [GrpObj H] [IsCommMonObj H] [IsAffineHom H.hom]
    [Flat H.hom] [LocallyOfFinitePresentation H.hom]
    (r : U ⟶ S) (a : QuotientStackObj H (Over.mk (𝟙 S)) (Over.mk (𝟙 S)))
    (b : QuotientStackObj H (Over.mk (𝟙 S)) (Over.mk r))
    {P Z : StackInGroupoids.{u}} (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (q : P.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (v : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v) (D : SpaceRep q v) :
    let F := quotientSlice H (Over.mk (𝟙 S))
    let B := Over.mk r
    let R : B ⟶ Over.mk (𝟙 S) := Over.homMk r (Category.comp_id r)
    let q₁ := QuotientStack.pullbackObj R a
    let q₂ := b
    ∀ (z : Z.toSchPseudofunctor ⟶ sliceExtension F)
      (e : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (_ : SliceExtension.mk (F := F) (𝟙 S) a = (e.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)
      (_ : SliceExtension.mk (F := F) r b = ((v ≫ z).app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩)
      (L : P.toSchPseudofunctor ⟶ twoFiberProduct.{u+1,u} z e)
      (θ : q ≅ L ≫ twoFiberProduct.fst.{u+1,u} z e)
      (_ : ∀ A : Scheme.{u}ᵒᵖ, (L.app ⟨A⟩).toFunctor.IsEquivalence),
    ∃ (W₀ : Over S) (π₀ : W₀ ⟶ B) (act : ModObj (M := H) W₀)
      (hT : @IsFppfGTorsor S H B W₀ _ act π₀)
      (E : yoneda.obj (Over.mk π₀.left : Over U) ≅
        (Over.iteratedSliceBackward B).op ⋙ F.presheafHom q₁ q₂),
      IsAffineHom π₀.left ∧
        (∀ (V : Over B.left) (g : (Over.mk (V.hom ≫ B.hom) : Over S) ⟶ H)
          (φ : V ⟶ Over.mk π₀.left),
          letI := act
          let x : Over.mk (V.hom ≫ B.hom) ⟶ W₀ :=
            Over.homMk φ.left (by
              rw [← Over.w π₀, ← Category.assoc]
              simpa using congrArg (· ≫ B.hom) (Over.w φ))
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
              q₂V.act.smul) ∧
      (let W := W₀.left
       let π := π₀.left
       let G := sliceExtension F
       ∃ (j : yoneda.obj W ≅ D.space)
         (l : ∀ {T : Scheme.{u}} (p : T ⟶ S),
           (G.map p.op.toLoc).toFunctor.obj (SliceExtension.mk (𝟙 S) a) ≅
             (e.app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩)
         (k : ∀ {T : Scheme.{u}} (t : T ⟶ U),
           (G.map t.op.toLoc).toFunctor.obj (SliceExtension.mk r b) ≅
             ((v ≫ z).app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩),
         j.hom ≫ D.toBase = yoneda.map π ∧
         ∀ (T : Scheme.{u}) (x : T ⟶ W),
           let A := op T
           let y := (D.equiv A).obj (show ULift.{u+1} (Discrete (D.space.obj A)) from
             ⟨⟨j.hom.app A x⟩⟩)
           let u₀ := (L.app ⟨A⟩).toFunctor.obj y.fst
           let t := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨A⟩)
           let p := x ≫ (π ≫ r)
           let w := x ≫ π
           let Q : Over.mk (w ≫ r) ⟶ Over.mk r := Over.homMk w rfl
           let H : Over.mk (w ≫ r) ⟶ Over.mk (𝟙 S) :=
             Over.homMk p ((Category.comp_id p).trans (Category.assoc x π r).symm)
           let c := (F.mapComp' R.op.toLoc Q.op.toLoc H.op.toLoc
             (congrArg (fun g => Quiver.Hom.toLoc (Quiver.Hom.op g))
               (show Q ≫ R = H from Over.OverMorphism.ext (Category.assoc x π r)))).hom.toNatTrans.app a
           let m := lam (F := F) (x₁ := a) (x₂ := b) H Q
             (c ≫ E.hom.app (op (Over.mk w)) (Over.homMk x rfl))
           ∃ i : (G.map p.op.toLoc).toFunctor.obj (SliceExtension.mk (𝟙 S) a) ≅
               (G.map w.op.toLoc).toFunctor.obj (SliceExtension.mk r b),
             i.hom = m ∧
             (⟨u₀.snd, y.snd, ((z.app ⟨A⟩).toFunctor.mapIso
               (y.iso.symm ≪≫ t.app y.fst) ≪≫ u₀.iso).symm⟩ :
               twoFiberProduct.Fiber.{u+1,u} e (v ≫ z) A) =
                 ⟨⟨⟨p⟩⟩, ⟨⟨w⟩⟩, (l p).symm ≪≫ i ≪≫ k w⟩) ∧
      ∃ (w : (ofAlgSpace ⟨D.space, D.isAlgebraicSpace⟩).toSchPseudofunctor.StrongTrans
          P.toSchPseudofunctor)
        (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
        (c : @Iso ((ofAlgSpace ⟨D.space, D.isAlgebraicSpace⟩).toSchPseudofunctor ⟶
              Z.toSchPseudofunctor)
            (Pseudofunctor.StrongTrans.homCategory
              (F := (ofAlgSpace ⟨D.space, D.isAlgebraicSpace⟩).toSchPseudofunctor)
              (G := Z.toSchPseudofunctor))
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom D.toBase) v)
            (Pseudofunctor.StrongTrans.vcomp w q)),
        (∀ (B : Scheme.{u}ᵒᵖ) (y : D.space.obj B),
          ∃ (e₁ : (D.objOf y).snd =
                ((HodgeAtoms.Stack.ofPresheafHom D.toBase).app ⟨B⟩).toFunctor.obj
                  (ULift.up (Discrete.mk y)))
            (e₂ : (D.objOf y).fst = (w.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk y))),
            (c.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk y)) =
              (v.app ⟨B⟩).toFunctor.map (eqToHom e₁.symm) ≫ (D.objOf y).iso.inv ≫
                (q.app ⟨B⟩).toFunctor.map (eqToHom e₂)) ∧
        ∀ W : AlgebraicSpaceEtaleObject P.toSchPseudofunctor,
          Function.Bijective
            (fun a : W ⟶ ⟨⟨D.space, D.isAlgebraicSpace⟩, w, hw⟩ =>
              (sectionPairPresheaf q ⟨AlgSpace.ofScheme.obj U, v, hv⟩ hZ hP).map a.op
                ⟨ObjectProperty.homMk D.toBase, c⟩) := by
  intro F B R q₁ q₂ z e ha hb L θ hL
  obtain ⟨W, π, act, hT, hAff, E, hc⟩ :=
    HodgeAtoms.quotientSlice_isom_exists_fppfTorsor H B q₁ q₂
  have hF (Y : LocallyDiscrete (Over S)ᵒᵖ) {x y : F.obj Y} (m : x ⟶ y) : IsIso m := by
    have hg : IsGroupoid (F.obj Y) := by
      change IsGroupoid (QuotientStackObj H (Over.mk (𝟙 S)) Y.as.unop)
      infer_instance
    infer_instance
  refine ⟨W, π, act, hT, E, hAff, hc, ?_, ?_⟩
  · exact exists_compatible_slice_chart F r π.left a b hF z e q v ha hb L θ hL D E
  · exact stackProperDirectImageSpaceRepChartPair_explicit hP hZ q v hv D

end HodgeAtoms.Stack
