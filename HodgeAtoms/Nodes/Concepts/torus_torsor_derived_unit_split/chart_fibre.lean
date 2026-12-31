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
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.compatible_chart
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.chart_evaluation
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.point_at_base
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


set_option backward.isDefEq.respectTransparency.types false

/-- Choose a Cartesian torsor chart whose points can be evaluated on
every fixed fibre with the same endpoint identifications. -/
theorem exists_torsor_chart_fibre {S U : Scheme.{u}}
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
    ∀ (z : Z.toSchPseudofunctor ⟶ sliceExtension F)
      (e : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (_ : SliceExtension.mk (F := F) (𝟙 S) a = (e.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)
      (_ : SliceExtension.mk (F := F) r b = ((v ≫ z).app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩)
      (L : P.toSchPseudofunctor ⟶ twoFiberProduct.{u+1,u} z e)
      (θ : q ≅ L ≫ twoFiberProduct.fst.{u+1,u} z e)
      (_ : ∀ A : Scheme.{u}ᵒᵖ, (L.app ⟨A⟩).toFunctor.IsEquivalence),
    ∃ (W₀ : Over S) (π₀ : W₀ ⟶ B) (act : ModObj (M := H) W₀)
      (hT : @IsFppfGTorsor S H B W₀ _ act π₀),
      IsAffineHom π₀.left ∧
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
         let _ := act
         let _ := hT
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
             ∀ x : {x : T ⟶ W₀ // x ≫ π₀ = t},
               let X := op T.left
               let y := D.objOf (j.hom.app X x.val.left)
               let u₀ := (L.app ⟨X⟩).toFunctor.obj y.fst
               let θ₀ := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨X⟩)
               ∃ m : (G.map T.hom.op.toLoc).toFunctor.obj (SliceExtension.mk (𝟙 S) a) ≅
                   (G.map t.left.op.toLoc).toFunctor.obj (SliceExtension.mk r b),
                 m.hom = lam (F := F) (x₁ := a) (x₂ := b) p t (c.hom ≫ i x) ∧
                 (⟨u₀.snd, y.snd, ((z.app ⟨X⟩).toFunctor.mapIso
                   (y.iso.symm ≪≫ θ₀.app y.fst) ≪≫ u₀.iso).symm⟩ :
                   twoFiberProduct.Fiber.{u+1,u} e (v ≫ z) X) =
                     ⟨⟨⟨T.hom⟩⟩, ⟨⟨t.left⟩⟩, (l T.hom).symm ≪≫ m ≪≫ k t.left⟩) ∧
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
  intro F B z e ha hb L θ hL
  obtain ⟨W, π, act, hT, E, hAff, he, ⟨j, l, k, hj, hpt⟩, hpair⟩ :=
    exists_compatible_torsor_chart_pair H r a b hP hZ q v hv D z e ha hb L θ hL
  refine ⟨W, π, act, hT, hAff, ⟨j, l, k, hj, ?_⟩, hpair⟩
  let _ := act
  let _ := hT
  refine fun T t => ?_
  obtain ⟨A, c, i, hinj, hact, hi⟩ :=
    exists_torsor_chart_evaluation H r a b W π E he T t
  refine ⟨A, c, i, hinj, hact, ?_⟩
  intro x
  obtain ⟨m, hm, hpoint⟩ := hpt T.left x.val.left
  have hw : x.val.left ≫ π.left = t.left := congrArg CommaMorphism.left x.property
  have hp : x.val.left ≫ (π.left ≫ r) = T.hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) hw).trans (Over.w t))
  have h := hi x _ _ rfl (Category.assoc x.val.left π.left r)
  exact torsor_chart_point_at_base
    (e := (e.app ⟨op T.left⟩).toFunctor) (v := ((v ≫ z).app ⟨op T.left⟩).toFunctor)
    (fun p : T.left ⟶ S => ⟨⟨p⟩⟩) (fun w : T.left ⟶ U => ⟨⟨w⟩⟩)
    (A := fun p => ((sliceExtension F).map p.op.toLoc).toFunctor.obj
      (SliceExtension.mk (𝟙 S) a))
    (C := fun w => ((sliceExtension F).map w.op.toLoc).toFunctor.obj
      (SliceExtension.mk r b))
    l k _ hp hw m _ (h.trans hm.symm.heq) hpoint

end HodgeAtoms.Stack
