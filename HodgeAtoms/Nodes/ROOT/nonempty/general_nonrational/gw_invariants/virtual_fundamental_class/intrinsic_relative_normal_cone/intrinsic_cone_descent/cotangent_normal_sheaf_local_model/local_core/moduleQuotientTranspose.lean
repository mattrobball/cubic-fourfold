module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.moduleQuotientChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.overMapDualArrow
open CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
public noncomputable section
open CategoryTheory Bicategory Opposite MonoidalCategory MonoidalClosed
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
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A map of abelian quotient stacks transposing both pairings agrees with
the two roofs if the corresponding module transpose respects their classes. -/
theorem moduleQuotient_transpose
    (d : Arrow (SheafOfModules.{1} (ringCatSheaf O))) (i : Arrow ModAt(U)) (k : Arrow ModAt(V)) :
    let a := Arrow.mk ((pre i.hom).app (𝟙_ _))
    let b := Arrow.mk ((pre k.hom).app (𝟙_ _))
    ∀ (φ : G(U).obj a ⟶ G(U).obj B(U,d)) (ψ : G(V).obj b ⟶ G(V).obj B(V,d)),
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
    let F : ModAt(U) ⥤ ModAt(V) := SheafOfModules.overMap.{1} (ringCatSheaf O) j
    let _ : F.Additive := { map_add := by intros; rfl }
    let _ := (sliceModuleRestriction_exact (ringCatSheaf O) U).2 j |>.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf O) U).2 j |>.2
    let ϕ := sliceMapRingedMorphism O j
    let Φ := sliceMapRingedMorphism_modulePullbackIso O j
    let L := Sheaf.modulePullback (O.over U) (O.over V) ϕ
    let _ : L.Monoidal := Sheaf.modulePullbackMonoidal _ _ ϕ
    ∀ (m : F.mapArrow.obj i ⟶ k),
      (∀ (Z : Over V) (x : (SheafOfModules.dual k.right).val.obj (op Z))
        (z : i.right.val.obj (op ((Over.map j).obj Z))),
        evaluateSheafDualSection (O.over U) i.right ((Over.map j).obj Z) z (s.left.hom.app (op Z) x) =
          evaluateSheafDualSection (O.over V) k.right Z (m.right.val.app (op Z) z) x) →
      (∀ (Z : Over V) (x : (SheafOfModules.dual k.left).val.obj (op Z))
        (z : i.left.val.obj (op ((Over.map j).obj Z))),
        evaluateSheafDualSection (O.over U) i.left ((Over.map j).obj Z) z (s.right.hom.app (op Z) x) =
          evaluateSheafDualSection (O.over V) k.left Z (m.left.val.app (op Z) z) x) →
    let hd := (moduleRoof_target J j O d).1
    (∀ (z : b ⟶ F.mapArrow.obj a),
      (z.left ≫ Φ.inv.app a.left) ≫ monoidalInternalDualComparison L i.right =
        (pre (Φ.hom.app i.right ≫ m.right)).app (𝟙_ _) →
      (z.right ≫ Φ.inv.app a.right) ≫ monoidalInternalDualComparison L i.left =
        (pre (Φ.hom.app i.left ≫ m.left)).app (𝟙_ _) →
    let e := eqToIso hd
    G(V).map z ≫ (derivedTwoTermRestrictionIso F 0 (a := a) (Iso.refl _)).hom ≫
      F.mapDerivedCategory.map φ ≫ (derivedTwoTermRestrictionIso F 0 (a := B(U,d)) e).inv = ψ) →
    Nonempty (τ ≫ ((Over.map j).op.toPseudofunctor.whiskerLeft f ≫ change) ≅ g) := by
  intro a b φ ψ t u v f g hf hg change hc hn τ s hτ F hf' fl fc ϕ Φ L ml m hl hr hd he
  obtain ⟨z, zl, zr, z₁, z₂⟩ := overMapDualArrow j O i k m s.left s.right s.w.symm hl hr
  exact moduleQuotient_change J j O d a b φ ψ f g hf hg change hc hn τ s hτ z zl zr hd (he z z₁ z₂)

end HodgeAtoms.Stack.CotangentLocal
