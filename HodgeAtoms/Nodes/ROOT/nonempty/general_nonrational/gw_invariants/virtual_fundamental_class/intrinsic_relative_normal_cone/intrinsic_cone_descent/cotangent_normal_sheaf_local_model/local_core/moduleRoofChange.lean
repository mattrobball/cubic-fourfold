module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.derivedQuotientSlice_abelian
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


omit [∀ X : C, HasWeakSheafify (J.over X) (Type 1)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type 1)] in
/-- Transport the target of a quotient roof without changing its derived fraction. -/
theorem quotientRoof_transport_target {E : Type*} [Category* E]
    (F : Arrow (Sheaf (J.over U) AddCommGrpCat.{1}) ⥤ E)
    {a b b' x : Arrow (Sheaf (J.over U) AddCommGrpCat.{1})}
    (l : x ⟶ a) (r : x ⟶ b) (z : Q(a) ⟶ Q(b)) (z' : Q(a) ⟶ Q(b'))
    (e : b = b') (hz : HEq z z') (hl : IsIso (F.map l)) {φ : F.obj a ⟶ F.obj b}
    (he : inv (F.map l) ≫ F.map r = φ)
    (h : Nonempty (push(U,l) ≫ z ≅ push(U,r))) :
    ∃ r' : x ⟶ b', HEq (inv (F.map l) ≫ F.map r') φ ∧
      Nonempty (push(U,l) ≫ z' ≅ push(U,r')) := by
  subst b'
  obtain rfl := eq_of_heq hz
  exact ⟨r, heq_of_eq he, h⟩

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
theorem derivedQuotientSlice_fraction {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{2} E] (T : Sheaf (J.over U) AddCommGrpCat.{1} ⥤ E)
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (d : Arrow (SheafOfModules.{1} (ringCatSheaf O))) (a : Arrow ModAt(U))
    (φ : G(U).obj a ⟶ G(U).obj B(U,d)) :
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
    let u := W(U).mapArrow.obj a
    let b := (J.overPullback AddCommGrpCat.{1} U).mapArrow.obj t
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
      HEq (inv (F.map (T.mapArrow.map l)) ≫ F.map (T.mapArrow.map r))
        (I.hom.app a ≫ L.mapDerivedCategory.map φ ≫ I.inv.app B(U,d)) ∧
      Nonempty (push(U,l) ≫ f ≫ sl(t,U) ≅ (show Q(x) ⟶ Q(b) from push(U,r))) := by
  intro t u b f hf cu L F I
  obtain ⟨x, l, r, il, el, h⟩ := derivedQuotientSlice_abelian J O T d a φ f hf
  let b₀ := W(U).mapArrow.obj B(U,d)
  let z : Q(u) ⟶ Q(b₀) := f ≫ sl(t,U)
  obtain ⟨r', hr', h'⟩ := quotientRoof_transport_target J (T.mapArrow ⋙ F)
    l r z (f ≫ sl(t,U)) (show b₀ = b from rfl) HEq.rfl il el h
  exact ⟨x, l, r', il, hr', h'⟩

/-- Module roofs on nested slices give compatible quotient maps if their
derived classes agree after forgetting and restricting to the smaller slice. -/
theorem isDerivedQuotientSlice_change
    (d : Arrow (SheafOfModules.{1} (ringCatSheaf O))) (a : Arrow ModAt(U)) (b : Arrow ModAt(V))
    (φ : G(U).obj a ⟶ G(U).obj B(U,d)) (ψ : G(V).obj b ⟶ G(V).obj B(V,d)) :
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
    let u := W(U).mapArrow.obj a
    let v := W(V).mapArrow.obj b
    ∀ (f : Q(u) ⟶ (Over.forget U).op.toPseudofunctor.comp P(t))
      (g : Y(v) ⟶ (Over.forget V).op.toPseudofunctor.comp P(t)),
    IsDerivedQuotientSlice O U d a φ f → IsDerivedQuotientSlice O V d b ψ g →
    ∀ (change : (Over.map j).op.toPseudofunctor.comp ((Over.forget U).op.toPseudofunctor.comp P(t)) ⟶
      (Over.forget V).op.toPseudofunctor.comp P(t)),
    (∀ Z : Over V, (change.app ⟨op Z⟩).toFunctor = 𝟭 _) →
    (∀ {Z W : Over V} (h : Z ⟶ W) (z : (P(t)).obj ⟨op W.left⟩),
      HEq ((change.naturality h.op.toLoc).hom.toNatTrans.app z)
        (𝟙 (((P(t)).map h.left.op.toLoc).toFunctor.obj z))) →
    ∀ (τ : Y(v) ⟶ (Over.map j).op.toPseudofunctor.comp Q(u))
      (s : v ⟶ (pull).mapArrow.obj u),
    Nonempty (τ ≫ res(u) ≅ selectedPushforwardStackCoherence J V v.hom
      ((pull).map u.hom) s.left s.right s.w.symm) →
    let _ : PreservesFiniteColimits W(U) := TauCeti.SheafOfModules.preservesFiniteColimits_toSheaf
    let _ : PreservesFiniteColimits W(V) := TauCeti.SheafOfModules.preservesFiniteColimits_toSheaf
    let _ : PreservesFiniteColimits (pull) :=
      Stacks.Cohomology.LocalizedSite.preservesFiniteColimits_overMapPullback J j
    let L := W(U) ⋙ (pull)
    let R := W(V) ⋙ 𝟭 (Sheaf (J.over V) AddCommGrpCat.{1})
    let k := eqToIso (congrArg Functor.mapArrow
      (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{1} j).symm)
    let I : L.mapArrow ⋙ D ≅ G(U) ⋙ L.mapDerivedCategory :=
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (HodgeAtoms.cochainDoubleFunctorMapComplexIso L 0) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (cochainDoubleFunctor ModAt(U) 0)
        L.mapDerivedCategoryFactors.symm ≪≫ (Functor.associator _ _ _).symm
    let I' : R.mapArrow ⋙ D ≅ G(V) ⋙ R.mapDerivedCategory :=
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (HodgeAtoms.cochainDoubleFunctorMapComplexIso R 0) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (cochainDoubleFunctor ModAt(V) 0)
        R.mapDerivedCategoryFactors.symm ≪≫ (Functor.associator _ _ _).symm
    (∀ (α : (D).obj ((pull).mapArrow.obj u) ⟶
          (D).obj ((pull).mapArrow.obj ((J.overPullback AddCommGrpCat.{1} U).mapArrow.obj t)))
        (β : (D).obj v ⟶ (D).obj ((J.overPullback AddCommGrpCat.{1} V).mapArrow.obj t)),
      HEq α (I.hom.app a ≫ L.mapDerivedCategory.map φ ≫ I.inv.app B(U,d)) →
      HEq β (I'.hom.app b ≫ R.mapDerivedCategory.map ψ ≫ I'.inv.app B(V,d)) →
      (D).map s ≫ α ≫ (D).map (k.hom.app t) = β) →
    Nonempty (τ ≫ ((Over.map j).op.toPseudofunctor.whiskerLeft f ≫ change) ≅ g) := by
  intro t u v f g hf hg change hc hn τ s hτ cu cv cp L R k I I' he
  obtain ⟨x, l, r, il, el, h⟩ := derivedQuotientSlice_fraction J O (pull) d a φ f hf
  obtain ⟨y, p, q, ip, ep, h'⟩ := derivedQuotientSlice_fraction J O
    (𝟭 (Sheaf (J.over V) AddCommGrpCat.{1})) d b ψ g hg
  have ip' : IsIso ((D).map p) := ip
  refine abelianRoofChange J j t l r f h change hc hn p q g h' τ s hτ il ip' ?_
  rw [Functor.map_comp, ← Category.assoc (inv _) _ _]
  exact he _ _ el ep

end HodgeAtoms.Stack.CotangentLocal
