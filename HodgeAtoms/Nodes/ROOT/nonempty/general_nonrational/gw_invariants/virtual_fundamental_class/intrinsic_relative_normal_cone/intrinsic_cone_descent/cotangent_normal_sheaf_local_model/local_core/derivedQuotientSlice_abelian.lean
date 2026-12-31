module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.canonicalRoof
open CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
public noncomputable section
open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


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


variable (O : Sheaf J CommRingCat.{1})
    [J.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [(J.over V).HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify (J.over U) AddCommGrpCat.{1}]
    [HasSheafify (J.over V) AddCommGrpCat.{1}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (O.over U)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (O.over V)))]
    [HasDerivedCategory.{2} (Sheaf (J.over V) AddCommGrpCat.{1})]

set_option quotPrecheck false in
local notation "ModAt(" q ")" => SheafOfModules.{1} (ringCatSheaf (O.over q))
set_option quotPrecheck false in
local notation "W(" q ")" => SheafOfModules.toSheaf.{1} (ringCatSheaf (O.over q))
set_option quotPrecheck false in
local notation "G(" q ")" => (cochainDoubleFunctor ModAt(q) 0 ⋙ DerivedCategory.Q)
set_option quotPrecheck false in
local notation "B(" q "," d ")" => (SheafOfModules.overFunctor.{1} (ringCatSheaf O) q).mapArrow.obj d

omit [∀ X : C, HasWeakSheafify (J.over X) (Type 1)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type 1)] in
/-- Forget the module structure of a slice roof and compute its fraction
after any further exact functor on abelian sheaves. -/
theorem derivedQuotientSlice_abelian {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{2} E] (T : Sheaf (J.over U) AddCommGrpCat.{1} ⥤ E)
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (d : Arrow (SheafOfModules.{1} (ringCatSheaf O))) (a : Arrow ModAt(U))
    (φ : G(U).obj a ⟶ G(U).obj B(U,d)) :
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
    let u := W(U).mapArrow.obj a
    let b := W(U).mapArrow.obj B(U,d)
    ∀ (f : Q(u) ⟶ (Over.forget U).op.toPseudofunctor.comp P(t)),
    IsDerivedQuotientSlice O U d a φ f →
    let _ : PreservesFiniteColimits W(U) := TauCeti.SheafOfModules.preservesFiniteColimits_toSheaf
    let L := W(U) ⋙ T
    let F := cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q
    let I : L.mapArrow ⋙ F ≅ G(U) ⋙ L.mapDerivedCategory :=
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (HodgeAtoms.cochainDoubleFunctorMapComplexIso L 0) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (cochainDoubleFunctor ModAt(U) 0)
        L.mapDerivedCategoryFactors.symm ≪≫ (Functor.associator _ _ _).symm
    ∃ (x : Arrow (Sheaf (J.over U) AddCommGrpCat.{1})) (l : x ⟶ u) (r : x ⟶ b)
      (_ : IsIso (F.map (T.mapArrow.map l))),
      inv (F.map (T.mapArrow.map l)) ≫ F.map (T.mapArrow.map r) =
        I.hom.app a ≫ L.mapDerivedCategory.map φ ≫ I.inv.app B(U,d) ∧
      Nonempty (push(U,l) ≫ f ≫ sl(t,U) ≅ (show Q(x) ⟶ Q(b) from push(U,r))) := by
  intro t u b f hf cu L F I
  obtain ⟨x, l, r, hl, hr, h⟩ := exists_canonical_quotient_roof J O d a φ f hf
  obtain ⟨il, el⟩ := transportedDoubleRoof L 0 l r φ hl hr
  exact ⟨W(U).mapArrow.obj x, W(U).mapArrow.map l, W(U).mapArrow.map r, il, el, h⟩

end HodgeAtoms.Stack.CotangentLocal
