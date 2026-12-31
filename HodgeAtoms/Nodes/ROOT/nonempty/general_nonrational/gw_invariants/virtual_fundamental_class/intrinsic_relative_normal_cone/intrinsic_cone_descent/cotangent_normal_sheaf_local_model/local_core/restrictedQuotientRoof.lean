module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientOverMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.sliceRestrictionPaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.changeReindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientRoofPrecomp
public noncomputable section
open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [SmallCategory C] (J : GrothendieckTopology C)
    {U V : C} (j : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type 1)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type 1)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type 1)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type 1)]

set_option quotPrecheck false in
local notation "pull" => J.overMapPullback AddCommGrpCat.{1} j
local notation "res(" a ")" => abelianQuotientStackOverMapRestriction J j (Arrow.left a) (Arrow.right a) (Arrow.hom a)
local notation "sl(" a "," q ")" => abelianQuotientStackSliceRestriction J (Arrow.left a) (Arrow.right a) (Arrow.hom a) q

set_option quotPrecheck false in
local notation "P(" d ")" => abelianQuotientStack J (Arrow.left d) (Arrow.right d) (Arrow.hom d)
set_option quotPrecheck false in
local notation "Q(" a ")" => abelianQuotientStack (J.over U) (Arrow.left a) (Arrow.right a) (Arrow.hom a)
set_option quotPrecheck false in
local notation "push(" q "," f ")" => (additiveQuotientPushforward (J.over q) f).toStrongTrans

/-- Restrict the comparison of an additive roof to a smaller slice.
Its legs are obtained by pulling the given squares back and transporting the target. -/
theorem restrictedQuotientRoof (d : Arrow (Sheaf J AddCommGrpCat.{1}))
    {x a : Arrow (Sheaf (J.over U) AddCommGrpCat.{1})} (l : x ⟶ a)
    (r : x ⟶ (J.overPullback AddCommGrpCat.{1} U).mapArrow.obj d)
    (f : Q(a) ⟶ (Over.forget U).op.toPseudofunctor.comp P(d))
    (hf : Nonempty (push(U,l) ≫ f ≫ sl(d,U) ≅ push(U,r)))
    (change : (Over.map j).op.toPseudofunctor.comp ((Over.forget U).op.toPseudofunctor.comp P(d)) ⟶
      (Over.forget V).op.toPseudofunctor.comp P(d))
    (hc : ∀ Z : Over V, (change.app ⟨op Z⟩).toFunctor = 𝟭 _)
    (hn : ∀ {Z W : Over V} (h : Z ⟶ W) (z : (P(d)).obj ⟨op W.left⟩),
      HEq ((change.naturality h.op.toLoc).hom.toNatTrans.app z)
        (𝟙 (((P(d)).map h.left.op.toLoc).toFunctor.obj z))) :
    let b := (J.overPullback AddCommGrpCat.{1} V).mapArrow.obj d
    let a' := (pull).mapArrow.obj a
    let k := eqToIso (congrArg Functor.mapArrow
      (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{1} j).symm)
    ∃ c : abelianQuotientStack (J.over V) a'.left a'.right a'.hom ⟶
        abelianQuotientStack (J.over V) b.left b.right b.hom,
      Nonempty (res(a) ≫ c ≅ (Over.map j).op.toPseudofunctor.whiskerLeft f ≫ change ≫ sl(d,V)) ∧
      Nonempty (push(V,(pull).mapArrow.map l) ≫ c ≅ push(V,(pull).mapArrow.map r ≫ k.hom.app d)) := by
  intro b a' k
  let i := (PicardStackDiagram.reindexCompComparison (Over.forget U).op (Over.map j).op
      (P := PicardStackDiagram.ofArrow J d) (hP := quotientPicardRestriction J d)).toStrongTrans
  let y := (J.overPullback AddCommGrpCat.{1} U).mapArrow.obj d
  obtain ⟨c, e, ⟨g⟩⟩ := sliceRestrictionPaste (Over.map j).op.toPseudofunctor
    push(U,l) push(U,r) f sl(d,U) res(x) res(a) res(y)
    push(V,(pull).mapArrow.map l) push(V,(pull).mapArrow.map r) push(V,k.hom.app d)
    i change sl(d,V)
    (fun X => abelianQuotientStackOverMapRestriction_app_isEquivalence J j _ _ _ X.as.unop)
    (fun X => abelianQuotientStackOverMapRestriction_app_isEquivalence J j _ _ _ X.as.unop)
    hf (quotientOverMapNatural J j l) (quotientOverMapNatural J j r)
    (reindexCompComparison_change j (PicardStackDiagram.ofArrow J d) (quotientPicardRestriction J d)
      change hc hn) (quotientOverMapComposite J j d)
  exact ⟨c, e, ⟨g ≪≫ (quotientPushCompIso (J.over V) ((pull).mapArrow.map r) (k.hom.app d)).some.symm⟩⟩

end HodgeAtoms.Stack.CotangentLocal
