module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.exists_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isPicardQuotientSliceComparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.slice_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.slice_comparison_class

/-!
# Classes along a roof of quotient stacks

A map of quotient stacks given by a roof of maps of presentations, the first of which is an
equivalence, acts on classes through the cokernel of the presentation at the top of the roof.
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w

/-- Let `F` be a map between the quotient stacks of `a` and `b` which completes the maps induced by
`l : r ⟶ a` and `m : r ⟶ b` to a triangle, where the map induced by `l` is an equivalence on
fibres. For every object `y` there is a section of the cokernel of `r` over the same object which
goes to the class of `y` under `l` and to the class of `F y` under `m`. -/
theorem exists_class_of_roof {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{w}]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {r a b : Arrow (Sheaf J AddCommGrpCat.{w})} (l : r ⟶ a) (m : r ⟶ b)
    {left : abelianQuotientStack J r.left r.right r.hom ⟶
      abelianQuotientStack J a.left a.right a.hom}
    {right : abelianQuotientStack J r.left r.right r.hom ⟶
      abelianQuotientStack J b.left b.right b.hom}
    {F : abelianQuotientStack J a.left a.right a.hom ⟶
      abelianQuotientStack J b.left b.right b.hom}
    (hF : Nonempty (left ≫ F ≅ right)) (U : C)
    (hl : (left.app ⟨op U⟩).toFunctor =
      QuotientObject.slicePushforward l.left l.right l.w.symm U)
    (hm : (right.app ⟨op U⟩).toFunctor =
      QuotientObject.slicePushforward m.left m.right m.w.symm U)
    (he : (QuotientObject.slicePushforward l.left l.right l.w.symm U).IsEquivalence)
    (y : sliceQuotientObjects J a.left a.right a.hom U) :
    ∃ c : (cokernel r.hom).obj.obj (op U),
      (cokernel.map r.hom a.hom l.left l.right l.w.symm.symm).hom.app (op U) c =
        quotientObjectClass U y ∧
      (cokernel.map r.hom b.hom m.left m.right m.w.symm.symm).hom.app (op U) c =
        quotientObjectClass U (show sliceQuotientObjects J b.left b.right b.hom U from
          (F.app ⟨op U⟩).toFunctor.obj y) := by
  obtain ⟨i⟩ := hF
  let z := (QuotientObject.slicePushforward l.left l.right l.w.symm U).objPreimage y
  have j := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp i ⟨op U⟩)).app z
  have hz := (QuotientObject.slicePushforward l.left l.right l.w.symm U).objObjPreimageIso y
  have hl' := congrArg (fun G : _ ⥤ _ => (F.app ⟨op U⟩).toFunctor.obj (G.obj z)) hl
  have hm' := congrArg (fun G : _ ⥤ _ => G.obj z) hm
  obtain ⟨h₁, h₂⟩ := quotientObjectClass_of_roof l m U (F.app ⟨op U⟩).toFunctor z
    ⟨eqToIso hl'.symm ≪≫ j ≪≫ eqToIso hm'⟩ y ⟨hz⟩
  exact ⟨quotientObjectClass U z, h₁.symm, h₂.symm⟩

/-- On a slice site let a map from the quotient stack of `a` to the restriction of the quotient
stack of `d` be the composite of a map `F` completing a roof `l`, `m` as above with the comparison
of the quotient stack of `b` with the restriction of that of `d`. For every object `y` there is a
section of the cokernel of the top of the roof which goes to the class of `y` under `l`, and under
`m` and the identification of cokernels to the class of the image of `y`. -/
theorem exists_class_of_restricted_roof {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {V : C} [HasSheafify J AddCommGrpCat.{w}]
    [HasSheafify (J.over V) AddCommGrpCat.{w}]
    [∀ W : Over V, HasWeakSheafify ((J.over V).over W) (Type w)]
    [∀ W : Over V, ((J.over V).over W).WEqualsLocallyBijective (Type w)]
    {d : Arrow (Sheaf J AddCommGrpCat.{w})}
    {r a b : Arrow (Sheaf (J.over V) AddCommGrpCat.{w})} (l : r ⟶ a) (m : r ⟶ b)
    {e : b ≅ (J.overPullback AddCommGrpCat.{w} V).mapArrow.obj d}
    {left : abelianQuotientStack (J.over V) r.left r.right r.hom ⟶
      abelianQuotientStack (J.over V) a.left a.right a.hom}
    {right : abelianQuotientStack (J.over V) r.left r.right r.hom ⟶
      abelianQuotientStack (J.over V) b.left b.right b.hom}
    {F : abelianQuotientStack (J.over V) a.left a.right a.hom ⟶
      abelianQuotientStack (J.over V) b.left b.right b.hom}
    {G : abelianQuotientStack (J.over V) b.left b.right b.hom ⟶
      (Over.forget V).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)}
    (hF : Nonempty (left ≫ F ≅ right)) (hG : isPicardQuotientSliceComparison J V d b e G)
    (W : Over V)
    (hl : (left.app ⟨op W⟩).toFunctor =
      QuotientObject.slicePushforward l.left l.right l.w.symm W)
    (hm : (right.app ⟨op W⟩).toFunctor =
      QuotientObject.slicePushforward m.left m.right m.w.symm W)
    (he : (QuotientObject.slicePushforward l.left l.right l.w.symm W).IsEquivalence)
    (y : sliceQuotientObjects (J.over V) a.left a.right a.hom W)
    (κ : cokernel ((J.overPullback AddCommGrpCat.{w} V).map d.hom) ⟶
      (J.overPullback AddCommGrpCat.{w} V).obj (cokernel d.hom))
    (hκ : cokernel.π ((J.overPullback AddCommGrpCat.{w} V).map d.hom) ≫ κ =
      (J.overPullback AddCommGrpCat.{w} V).map (cokernel.π d.hom)) :
    ∃ c : (cokernel r.hom).obj.obj (op W),
      (cokernel.map r.hom a.hom l.left l.right l.w.symm.symm).hom.app (op W) c =
        quotientObjectClass W y ∧
      κ.hom.app (op W) ((cokernel.map b.hom ((J.overPullback AddCommGrpCat.{w} V).map d.hom)
        e.hom.left e.hom.right e.hom.w.symm.symm).hom.app (op W)
          ((cokernel.map r.hom b.hom m.left m.right m.w.symm.symm).hom.app (op W) c)) =
        quotientObjectClass W.left (show sliceQuotientObjects J d.left d.right d.hom W.left from
          ((F ≫ G).app ⟨op W⟩).toFunctor.obj y) := by
  obtain ⟨c, h₁, h₂⟩ := exists_class_of_roof l m hF W hl hm he y
  refine ⟨c, h₁, ?_⟩
  rw [h₂]
  exact (isPicardQuotientSliceComparison_class hG W _ κ hκ).symm

end HodgeAtoms.Stack
