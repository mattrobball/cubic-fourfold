module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.restrictedQuotientRoof
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence.api
public noncomputable section
open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
set_option backward.isDefEq.respectTransparency false


/-- Paste the two comparison squares and cancel the final slice equivalence. -/
theorem cancelRestrictedRoof {B : Type*} [Bicategory B] {A M N P R S : B}
    {τ : A ⟶ M} {res : M ⟶ N} {t : A ⟶ N} {c : N ⟶ S}
    {u : M ⟶ P} {change : P ⟶ R} {z : R ⟶ S} {v : A ⟶ R} {w : S ⟶ R}
    (ht : Nonempty (τ ≫ res ≅ t)) (hc : Nonempty (res ≫ c ≅ u ≫ change ≫ z))
    (hv : Nonempty (t ≫ c ≅ v ≫ z)) (hz : z ≫ w ≅ 𝟙 R) :
    Nonempty (τ ≫ (u ≫ change) ≅ v) :=
  iso_of_comp_iso_of_isIso_comp
    ((α_ τ (u ≫ change) z) ≪≫ whiskerLeftIso τ ((α_ u change z) ≪≫ hc.some.symm) ≪≫
      (α_ τ res c).symm ≪≫ whiskerRightIso ht.some c ≪≫ hv.some) hz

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


set_option quotPrecheck false in
local notation "D" => (cochainDoubleFunctor (Sheaf (J.over V) AddCommGrpCat.{1}) 0 ⋙ DerivedCategory.Q)
set_option quotPrecheck false in
local notation "Y(" a ")" => abelianQuotientStack (J.over V) (Arrow.left a) (Arrow.right a) (Arrow.hom a)

/-- Equality of derived fractions after restriction and a square of arrows
implies the comparison of the original quotient stack maps. -/
theorem abelianRoofChange
    [HasWeakSheafify (J.over V) AddCommGrpCat.{1}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasDerivedCategory.{2} (Sheaf (J.over V) AddCommGrpCat.{1})]
    (d : Arrow (Sheaf J AddCommGrpCat.{1}))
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

    let k := eqToIso (congrArg Functor.mapArrow
      (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{1} j).symm)
    ∀ {y z : Arrow (Sheaf (J.over V) AddCommGrpCat.{1})}
      (l' : z ⟶ y) (r' : z ⟶ (J.overPullback AddCommGrpCat.{1} V).mapArrow.obj d)
      (f' : Y(y) ⟶ (Over.forget V).op.toPseudofunctor.comp P(d)),
    Nonempty (push(V,l') ≫ f' ≫ sl(d,V) ≅ push(V,r')) →
    ∀ (τ : Y(y) ⟶ (Over.map j).op.toPseudofunctor.comp Q(a))
      (s : y ⟶ (pull).mapArrow.obj a),
    Nonempty (τ ≫ res(a) ≅ selectedPushforwardStackCoherence J V y.hom
      ((pull).map a.hom) s.left s.right s.w.symm) →
    ∀ (_ : IsIso ((D).map ((pull).mapArrow.map l))) (_ : IsIso ((D).map l')),
    (D).map s ≫ inv ((D).map ((pull).mapArrow.map l)) ≫
        (D).map ((pull).mapArrow.map r ≫ k.hom.app d) = inv ((D).map l') ≫ (D).map r' →
    Nonempty (τ ≫ ((Over.map j).op.toPseudofunctor.whiskerLeft f ≫ change) ≅ f') := by
  intro k y z l' r' f' hf' τ s hτ hl hl' he
  obtain ⟨c, hres, hleg⟩ := restrictedQuotientRoof J j d l r f hf change hc hn
  have h := quotientRoofAfterPush J V ((pull).mapArrow.map l)
    ((pull).mapArrow.map r ≫ k.hom.app d) s l' r' hl hl' c (f' ≫ sl(d,V)) hleg hf' he
  have : ∀ X, ((sl(d,V)).app X).toFunctor.IsEquivalence :=
    fun X => abelianQuotientStackSliceRestriction_app_isEquivalence J _ _ _ V X.as.unop
  obtain ⟨w, -, ⟨hw⟩⟩ := exists_strongTrans_comp_iso_id_of_app_isEquivalence sl(d,V)
  exact cancelRestrictedRoof hτ hres h hw

end HodgeAtoms.Stack.CotangentLocal
