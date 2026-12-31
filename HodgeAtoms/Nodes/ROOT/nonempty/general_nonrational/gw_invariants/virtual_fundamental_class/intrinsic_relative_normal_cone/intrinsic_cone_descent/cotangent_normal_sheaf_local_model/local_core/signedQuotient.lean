module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.moduleQuotientTranspose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.restrictedGood
open CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
public noncomputable section
open CategoryTheory Bicategory Opposite MonoidalCategory MonoidalClosed
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


variable {C : Type 1} [SmallCategory C] (J : GrothendieckTopology C)
    {U V : C} (j : V ⟶ U)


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
/-- Compatibility of good truncation with change of slice over a commutative ring sheaf. -/
theorem goodTruncation_commRing
    [i₀ : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf O))]
    (K : CochainComplex (SheafOfModules.{1} (ringCatSheaf O)) ℤ) (a : Arrow ModAt(U)) (b : Arrow ModAt(V)) :
    let d := (goodTruncationArrow _).obj K
    ∀ (φ : G(U).obj a ⟶ G(U).obj B(U,d)) (ψ : G(V).obj b ⟶ G(V).obj B(V,d)),
    let F : ModAt(U) ⥤ ModAt(V) := SheafOfModules.overMap.{1} (ringCatSheaf O) j
    let _ : F.Additive := { map_add := by intros; rfl }
    let _ := (sliceModuleRestriction_exact (ringCatSheaf O) U).2 j |>.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf O) U).2 j |>.2
    let _ : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf O).over U)) :=
      inferInstanceAs (HasDerivedCategory.{1} ModAt(U))
    let _ : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf O).over V)) :=
      inferInstanceAs (HasDerivedCategory.{1} ModAt(V))
    let F₁ : SheafOfModules.{1} (ringCatSheaf O) ⥤ ModAt(U) := SheafOfModules.overFunctor (ringCatSheaf O) U
    let F₂ : SheafOfModules.{1} (ringCatSheaf O) ⥤ ModAt(V) := SheafOfModules.overFunctor (ringCatSheaf O) V
    let _ := (sliceModuleRestriction_exact (ringCatSheaf O) U).1.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf O) U).1.2
    let _ := (sliceModuleRestriction_exact (ringCatSheaf O) V).1.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf O) V).1.2
    let _ : F₁.Additive := { map_add := by intros; rfl }
    let _ : F₂.Additive := { map_add := by intros; rfl }
    ∀ (M : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf O))) (ρ : DerivedCategory.Q.obj K ≅ M),
    let X := F₁.mapDerivedCategory.obj M
    let Y := F₂.mapDerivedCategory.obj M
    let r := (F₁.mapDerivedCategoryFactors.app K).symm ≪≫ F₁.mapDerivedCategory.mapIso ρ
    let r' := (F₂.mapDerivedCategoryFactors.app K).symm ≪≫ F₂.mapDerivedCategory.mapIso ρ
    let T := DerivedCategory.TStructure.t (C := ModAt(U))
    let S := DerivedCategory.TStructure.t (C := ModAt(V))
    ∀ (θ : G(U).obj a ⟶ X) (η : G(V).obj b ⟶ Y)
      (ν : G(U).obj B(U,d) ≅ (T.truncLE 1).obj ((T.truncGE 0).obj X))
      (μ : G(V).obj B(V,d) ≅ (S.truncLE 1).obj ((S.truncGE 0).obj Y)),
    isGoodTruncationComparison _ X r _ (goodTruncationArrowMapIso F₁ K) ν →
    isGoodTruncationComparison _ Y r' _ (goodTruncationArrowMapIso F₂ K) μ →
    φ ≫ ν.hom ≫ (T.truncLEι 1).app ((T.truncGE 0).obj X) = θ ≫ (T.truncGEπ 0).app X →
    ψ ≫ μ.hom ≫ (S.truncLEι 1).app ((S.truncGE 0).obj Y) = η ≫ (S.truncGEπ 0).app Y →
    ∀ (z : b ⟶ F.mapArrow.obj a),
      (G(V).map z ≫ (derivedTwoTermRestrictionIso F 0 (a := a) (Iso.refl _)).hom) ≫
      F.mapDerivedCategory.map θ ≫ (derivedSliceModuleRestrictionComp (ringCatSheaf O) j).hom.app M = η →
    ∀ (hd : B(V,d) = F.mapArrow.obj B(U,d)),
    G(V).map z ≫ (derivedTwoTermRestrictionIso F 0 (a := a) (Iso.refl _)).hom ≫
      F.mapDerivedCategory.map φ ≫
        (derivedTwoTermRestrictionIso F 0 (a := B(U,d)) (eqToIso hd)).inv = ψ := by
  intro d φ ψ F hf' fl fc loc₁ loc₂ F₁ F₂ l₁ c₁ l₂ c₂ ad₁ ad₂ M ρ X Y r r' T S θ η ν μ hν hμ hφ hψ z he hd
  have happ {A B : Type 2} [Category.{1} A] [Category.{1} B] {F G : A ⥤ B}
      (h : F = G) (x : A) (p : F.obj x = G.obj x) : eqToIso p = (eqToIso h).app x := by
    subst G
    rfl
  have heq := happ (congrArg Functor.mapArrow
    (Stacks.SheafOfModules.overFunctor_eq_comp_overMap (R := ringCatSheaf O) j)) d hd
  rw [heq]
  exact goodTruncation_restricted (ringCatSheaf O) j K M ρ a b z φ ψ θ η ν μ hν hμ hφ hψ he

variable
    [∀ X : C, HasWeakSheafify (J.over X) (Type 1)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type 1)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type 1)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type 1)]
    [HasDerivedCategory.{2} (Sheaf (J.over V) AddCommGrpCat.{1})]

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A map of abelian quotient stacks transposing both pairings agrees with
the two roofs if the corresponding module transpose respects their classes. -/
theorem moduleQuotient_signed
    [i₀ : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf O))]
    (K : CochainComplex (SheafOfModules.{1} (ringCatSheaf O)) ℤ) (i : Arrow ModAt(U)) (k : Arrow ModAt(V)) :
    let d := (goodTruncationArrow _).obj K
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
    let _ : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf O).over U)) :=
      inferInstanceAs (HasDerivedCategory.{1} ModAt(U))
    let _ : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf O).over V)) :=
      inferInstanceAs (HasDerivedCategory.{1} ModAt(V))
    let F₁ : SheafOfModules.{1} (ringCatSheaf O) ⥤ ModAt(U) := SheafOfModules.overFunctor (ringCatSheaf O) U
    let F₂ : SheafOfModules.{1} (ringCatSheaf O) ⥤ ModAt(V) := SheafOfModules.overFunctor (ringCatSheaf O) V
    let _ := (sliceModuleRestriction_exact (ringCatSheaf O) U).1.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf O) U).1.2
    let _ := (sliceModuleRestriction_exact (ringCatSheaf O) V).1.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf O) V).1.2
    let _ : F₁.Additive := { map_add := by intros; rfl }
    let _ : F₂.Additive := { map_add := by intros; rfl }
    ∀ (M : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf O))) (ρ : DerivedCategory.Q.obj K ≅ M),
    let X := F₁.mapDerivedCategory.obj M
    let Y := F₂.mapDerivedCategory.obj M
    let r := (F₁.mapDerivedCategoryFactors.app K).symm ≪≫ F₁.mapDerivedCategory.mapIso ρ
    let r' := (F₂.mapDerivedCategoryFactors.app K).symm ≪≫ F₂.mapDerivedCategory.mapIso ρ
    let T := DerivedCategory.TStructure.t (C := ModAt(U))
    let S := DerivedCategory.TStructure.t (C := ModAt(V))
    ∀ (θ : G(U).obj a ⟶ X) (η : G(V).obj b ⟶ Y)
      (ν : G(U).obj B(U,d) ≅ (T.truncLE 1).obj ((T.truncGE 0).obj X))
      (μ : G(V).obj B(V,d) ≅ (S.truncLE 1).obj ((S.truncGE 0).obj Y)),
    isGoodTruncationComparison _ X r _ (goodTruncationArrowMapIso F₁ K) ν →
    isGoodTruncationComparison _ Y r' _ (goodTruncationArrowMapIso F₂ K) μ →
    φ ≫ ν.hom ≫ (T.truncLEι 1).app ((T.truncGE 0).obj X) = θ ≫ (T.truncGEπ 0).app X →
    ψ ≫ μ.hom ≫ (S.truncLEι 1).app ((S.truncGE 0).obj Y) = η ≫ (S.truncGEπ 0).app Y →
    (∀ (z : b ⟶ F.mapArrow.obj a),
      (z.left ≫ Φ.inv.app a.left) ≫ monoidalInternalDualComparison L i.right =
        (pre (Φ.hom.app i.right ≫ m.right)).app (𝟙_ _) →
      (z.right ≫ Φ.inv.app a.right) ≫ monoidalInternalDualComparison L i.left =
        (pre (Φ.hom.app i.left ≫ m.left)).app (𝟙_ _) →
      (G(V).map z ≫ (derivedTwoTermRestrictionIso F 0 (a := a) (Iso.refl _)).hom) ≫
      F.mapDerivedCategory.map θ ≫ (derivedSliceModuleRestrictionComp (ringCatSheaf O) j).hom.app M = η) →
    Nonempty (τ ≫ ((Over.map j).op.toPseudofunctor.whiskerLeft f ≫ change) ≅ g) := by
  intro d a b φ ψ t u v f g hf hg change hc hn τ s hτ F hf' fl fc ϕ Φ L ml m hl hr
    loc₁ loc₂ F₁ F₂ l₁ c₁ l₂ c₂ ad₁ ad₂ M ρ X Y r r' T S θ η ν μ hν hμ hφ hψ he
  refine moduleQuotient_transpose J j O d i k φ ψ f g hf hg change hc hn τ s hτ m hl hr ?_
  intro z hz hz'
  exact goodTruncation_commRing J j O K a b φ ψ M ρ θ η ν μ hν hμ hφ hψ z (he z hz hz')
    (moduleRoof_target J j O d).1

end HodgeAtoms.Stack.CotangentLocal
