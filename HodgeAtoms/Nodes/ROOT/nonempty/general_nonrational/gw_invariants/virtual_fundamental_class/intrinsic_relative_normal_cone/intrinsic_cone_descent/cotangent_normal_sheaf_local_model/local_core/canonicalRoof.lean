module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.abelianRoofChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.transportedDoubleRoof
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.CohomologyOfALocalizedSite
open CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
public noncomputable section
open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
set_option backward.isDefEq.respectTransparency false

/-- Replacing both horizontal arrows of a commutative square by fractions,
one may absorb the right vertical arrow into the numerator. -/
theorem fraction_square_of_comp {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    {X Y U V W Z : A} (l : X ⟶ U) (r : X ⟶ V) (p : Y ⟶ W) (q : Y ⟶ Z)
    (s : W ⟶ U) (k : V ⟶ Z)
    {a : F.obj U ⟶ F.obj V} {b : F.obj W ⟶ F.obj Z}
    (hl : ∃ _ : IsIso (F.map l), inv (F.map l) ≫ F.map r = a)
    (hp : ∃ _ : IsIso (F.map p), inv (F.map p) ≫ F.map q = b)
    (he : F.map s ≫ a ≫ F.map k = b) :
    ∃ (_ : IsIso (F.map l)) (_ : IsIso (F.map p)),
      F.map s ≫ inv (F.map l) ≫ F.map (r ≫ k) = inv (F.map p) ≫ F.map q := by
  obtain ⟨il, el⟩ := hl
  obtain ⟨ip, ep⟩ := hp
  refine ⟨il, ip, ?_⟩
  rw [F.map_comp, ← Category.assoc (inv _) _ _, el, ep, he]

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
/-- Choose the representing roof with the canonical additive pushforwards. -/
theorem exists_canonical_quotient_roof
    (d : Arrow (SheafOfModules.{1} (ringCatSheaf O))) (a : Arrow ModAt(U))
    (φ : G(U).obj a ⟶ G(U).obj B(U,d)) :
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
    let u := W(U).mapArrow.obj a
    ∀ (f : Q(u) ⟶ (Over.forget U).op.toPseudofunctor.comp P(t)),
    IsDerivedQuotientSlice O U d a φ f →
    ∃ (x : Arrow ModAt(U)) (l : x ⟶ a) (r : x ⟶ B(U,d)),
      IsIso (G(U).map l) ∧ G(U).map l ≫ φ = G(U).map r ∧
      Nonempty ((show Q(W(U).mapArrow.obj x) ⟶ Q(W(U).mapArrow.obj a) from
        push(U,W(U).mapArrow.map l)) ≫ f ≫ sl(t,U) ≅
        (show Q(W(U).mapArrow.obj x) ⟶ Q(W(U).mapArrow.obj B(U,d)) from
          push(U,W(U).mapArrow.map r))) := by
  intro t u f hf
  obtain ⟨x, l, r, gl, gr, hl, hr, hgl, hgr, h⟩ := hf.exists_roof
  obtain rfl := additiveQuotientPushforward_unique (J.over U) hgl (additiveQuotientPushforward_spec _ _)
  obtain rfl := additiveQuotientPushforward_unique (J.over U) hgr (additiveQuotientPushforward_spec _ _)
  exact ⟨x, l, r, hl, hr, h⟩

end HodgeAtoms.Stack.CotangentLocal
