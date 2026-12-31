module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.roofSquareHEq
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.doubleRoof_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.moduleRoofTarget
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.moduleRoofChange
open CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
public noncomputable section
open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

universe t t'

/-- Apply the two-step roof calculation to the specified underlying functors
and transport both horizontal maps to their prescribed targets. -/
theorem doubleRoof_underlying
    {X Z : Type*} [Category* X] [Category* Z] {A B E : Type*} [Category* A] [Category* B] [Category* E]
    [Abelian A] [Abelian B] [Abelian E]
    [HasDerivedCategory.{t} A] [HasDerivedCategory.{t} B] [HasDerivedCategory.{t'} E]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (W : A ⥤ Z) (S : B ⥤ E) (N : Z ⥤ E)
    (R : B ⥤ E) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (L : A ⥤ E) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (h : L = F ⋙ R) (hlw : L = W ⋙ N) (hrs : R = S ⋙ 𝟭 E) {a d x : Arrow A} {b c : Arrow B}
    (l : x ⟶ a) (r : x ⟶ d) (s : b ⟶ F.mapArrow.obj a) (e : c = F.mapArrow.obj d)
    (P : X ⥤ Z) (T : X ⥤ E) (p : P ⋙ N = T) (u : Arrow X)
    (ha : N.mapArrow.obj (P.mapArrow.obj u) = L.mapArrow.obj d)
    (hc : T.mapArrow.obj u = R.mapArrow.obj c)
    (z : S.mapArrow.obj b ⟶ N.mapArrow.obj (W.mapArrow.obj a))
    (hl : HEq (R.map s.left) z.left) (hr : HEq (R.map s.right) z.right) :
    let Y := cochainDoubleFunctor A 0 ⋙ DerivedCategory.Q
    let G := cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q
    let D := cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q
    ∀ (φ : Y.obj a ⟶ Y.obj d) (ψ : G.obj b ⟶ G.obj c),
    IsIso (Y.map l) → Y.map l ≫ φ = Y.map r →
    G.map s ≫ (derivedTwoTermRestrictionIso F 0 (a := a) (Iso.refl _)).hom ≫
      F.mapDerivedCategory.map φ ≫ (derivedTwoTermRestrictionIso F 0 (a := d) (eqToIso e)).inv = ψ →
    let I : L.mapArrow ⋙ D ≅ Y ⋙ L.mapDerivedCategory :=
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (cochainDoubleFunctorMapComplexIso L 0) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (cochainDoubleFunctor A 0)
        L.mapDerivedCategoryFactors.symm ≪≫ (Functor.associator _ _ _).symm
    let I' : R.mapArrow ⋙ D ≅ G ⋙ R.mapDerivedCategory :=
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (cochainDoubleFunctorMapComplexIso R 0) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (cochainDoubleFunctor B 0)
        R.mapDerivedCategoryFactors.symm ≪≫ (Functor.associator _ _ _).symm
    ∀ (α : D.obj (N.mapArrow.obj (W.mapArrow.obj a)) ⟶ D.obj (N.mapArrow.obj (P.mapArrow.obj u)))
      (β : D.obj (S.mapArrow.obj b) ⟶ D.obj (T.mapArrow.obj u)),
    HEq α (I.hom.app a ≫ L.mapDerivedCategory.map φ ≫ I.inv.app d) →
    HEq β (I'.hom.app b ≫ R.mapDerivedCategory.map ψ ≫ I'.inv.app c) →
    D.map z ≫ α ≫ D.map ((eqToIso (congrArg Functor.mapArrow p)).hom.app u) = β := by
  subst hlw hrs
  intro Y G D φ ψ il el he I I' α β hα hβ
  exact roofSquareHEq F (S ⋙ 𝟭 E) (W ⋙ N) h (P ⋙ N) T p u a d b c e ha hc s z hl hr D hα hβ
    (doubleRoof_comp F (S ⋙ 𝟭 E) (W ⋙ N) h l r s (eqToIso e) φ ψ il el he)

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


variable {C : Type 1} [SmallCategory C] (J : GrothendieckTopology C)
    {U V : C} (j : V ⟶ U)
set_option quotPrecheck false in
local notation "pull" => J.overMapPullback AddCommGrpCat.{1} j
set_option quotPrecheck false in
local notation "D" => (cochainDoubleFunctor (Sheaf (J.over V) AddCommGrpCat.{1}) 0 ⋙ DerivedCategory.Q)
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

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Forget the commuting module square and identify its underlying maps
with the two derived fractions used in the abelian quotient. -/
theorem moduleRoof_forget
    [PreservesFiniteLimits (SheafOfModules.overMap.{1} (ringCatSheaf O) j)]
    [PreservesFiniteColimits (SheafOfModules.overMap.{1} (ringCatSheaf O) j)]
    (d : Arrow (SheafOfModules.{1} (ringCatSheaf O))) (a : Arrow ModAt(U)) (b : Arrow ModAt(V))
    (φ : G(U).obj a ⟶ G(U).obj B(U,d)) (ψ : G(V).obj b ⟶ G(V).obj B(V,d)) :
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
    let u := W(U).mapArrow.obj a
    let v := W(V).mapArrow.obj b
    let F : ModAt(U) ⥤ ModAt(V) := SheafOfModules.overMap.{1} (ringCatSheaf O) j
    let _ : F.Additive := { map_add := by intros; rfl }
    ∀ (x : Arrow ModAt(U)) (l : x ⟶ a) (r : x ⟶ B(U,d)),
    IsIso (G(U).map l) → G(U).map l ≫ φ = G(U).map r →
    ∀ (z : b ⟶ F.mapArrow.obj a) (s : v ⟶ (pull).mapArrow.obj u),
    W(V).map z.left = s.left → W(V).map z.right = s.right →
    ∀ (hd : B(V,d) = F.mapArrow.obj B(U,d)),
    let e := eqToIso hd
    G(V).map z ≫ (derivedTwoTermRestrictionIso F 0 (a := a) (Iso.refl _)).hom ≫
      F.mapDerivedCategory.map φ ≫ (derivedTwoTermRestrictionIso F 0 (a := B(U,d)) e).inv = ψ →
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
      (D).map s ≫ α ≫ (D).map (k.hom.app t) = β) := by
  intro t u v F hf x l r il el z s hl hr hd e he cu cv cp L R k I I' α β hα hβ
  obtain ⟨_, h, h₁, h₂⟩ := moduleRoof_target J j O d
  exact doubleRoof_underlying F W(U) W(V) (pull) R L h rfl rfl (a := a) (d := B(U,d)) (b := b) (c := B(V,d))
    l r z hd (J.overPullback AddCommGrpCat.{1} U) (J.overPullback AddCommGrpCat.{1} V) (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{1} j).symm
    t h₁ h₂ s (heq_of_eq hl) (heq_of_eq hr) φ ψ il el he α β hα hβ
end HodgeAtoms.Stack.CotangentLocal
