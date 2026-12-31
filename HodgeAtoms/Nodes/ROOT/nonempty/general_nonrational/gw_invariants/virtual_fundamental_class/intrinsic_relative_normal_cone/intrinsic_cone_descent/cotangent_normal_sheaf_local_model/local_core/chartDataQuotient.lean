module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.pointTranspose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.signedInternalHom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardDerivedSlice.api
open CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
public noncomputable section
open CategoryTheory Bicategory Opposite MonoidalCategory MonoidalClosed
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] ReflQuiver.toQuiver CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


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
variable
    [∀ X : C, HasWeakSheafify (J.over X) (Type 1)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type 1)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type 1)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type 1)]
    [HasDerivedCategory.{2} (Sheaf (J.over V) AddCommGrpCat.{1})]

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The derived conormal square on compatible charts gives an isomorphism of their quotient maps after restriction and transpose. -/
theorem moduleQuotient_chartData
    [i₀ : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf O))]
    {E : Type 1} [SmallCategory E] {I : GrothendieckTopology E}
    (R : Sheaf I CommRingCat.{1}) (P₁ P₂ : E)
    [I.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasWeakSheafify I AddCommGrpCat.{1}] [I.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    (v₀ : Sheaf.RingedToposMorphism R O)
    (X₀ : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)))
    [HasWeakSheafify (I.over P₁) AddCommGrpCat.{1}]
    [(I.over P₁).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over P₁)))]
    [HasWeakSheafify (I.over P₂) AddCommGrpCat.{1}]
    [(I.over P₂).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over P₂)))]
    [HasSheafify I (Type 1)] [HasSheafify J (Type 1)]
    (g₀ : P₂ ⟶ P₁)
    {a₁ : v₀.geometric.L.obj ((presheafToSheaf I (Type 1)).obj (yoneda.obj P₁)) ⟶
      (presheafToSheaf J (Type 1)).obj (yoneda.obj U)}
    {a₂ : v₀.geometric.L.obj ((presheafToSheaf I (Type 1)).obj (yoneda.obj P₂)) ⟶
      (presheafToSheaf J (Type 1)).obj (yoneda.obj V)}
    [IsIso a₁] [IsIso a₂]
    (d₁₀ : ChartSliceData R O v₀ P₁ U a₁) (d₂₀ : ChartSliceData R O v₀ P₂ V a₂)
    (hnat : v₀.geometric.L.map ((presheafToSheaf I (Type 1)).map (yoneda.map g₀)) ≫
        a₁ = a₂ ≫ (presheafToSheaf J (Type 1)).map (yoneda.map j))
    (hE₁ : isNormalizedSliceRestriction R P₁ d₁₀.rEt d₁₀.eEt d₁₀.hModuleEt)
    (hF₁ : isNormalizedSliceRestriction O U d₁₀.rFl d₁₀.eFl d₁₀.hModuleFl)
    (hE₂ : isNormalizedSliceRestriction R P₂ d₂₀.rEt d₂₀.eEt d₂₀.hModuleEt)
    (hF₂ : isNormalizedSliceRestriction O V d₂₀.rFl d₂₀.eFl d₂₀.hModuleFl)
    (K : CochainComplex (SheafOfModules.{1} (ringCatSheaf O)) ℤ)
    {M₁ G₁ : ModAt(U)} {M₂ G₂ : ModAt(V)} (du : M₁ ⟶ G₁) (dv : M₂ ⟶ G₂) :
    let i := Arrow.mk du
    let k := Arrow.mk dv
    let d := (goodTruncationArrow _).obj K
    let a := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ ModAt(U))).map
      (@Quiver.Hom.op ModAt(U) (@CategoryStruct.toQuiver ModAt(U)
        (@Category.toCategoryStruct ModAt(U) SheafOfModules.instCategory)) M₁ G₁ du))
    let b := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ ModAt(V))).map
      (@Quiver.Hom.op ModAt(V) (@CategoryStruct.toQuiver ModAt(V)
        (@Category.toCategoryStruct ModAt(V) SheafOfModules.instCategory)) M₂ G₂ dv))
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
    let u := W(U).mapArrow.obj a
    let v := W(V).mapArrow.obj b
    ∀ (f : Q(u) ⟶ (Over.forget U).op.toPseudofunctor.comp P(t))
      (g : Y(v) ⟶ (Over.forget V).op.toPseudofunctor.comp P(t)),
    ∀ (change : (Over.map j).op.toPseudofunctor.comp ((Over.forget U).op.toPseudofunctor.comp P(t)) ⟶
      (Over.forget V).op.toPseudofunctor.comp P(t)),
    (∀ Z : Over V, (change.app ⟨op Z⟩).toFunctor = 𝟭 _) →
    (∀ {Z W : Over V} (h : Z ⟶ W) (z : (P(t)).obj ⟨op W.left⟩),
      HEq ((change.naturality h.op.toLoc).hom.toNatTrans.app z)
        (𝟙 (((P(t)).map h.left.op.toLoc).toFunctor.obj z))) →
    ∀ (τ : Y(v) ⟶ (Over.map j).op.toPseudofunctor.comp Q(u))
      (l : v.left ⟶ (pull).obj u.left) (r : v.right ⟶ (pull).obj u.right)
      (w : v.hom ≫ r = l ≫ (pull).map u.hom),
    Nonempty (τ ≫ res(u) ≅ selectedPushforwardStackCoherence J V v.hom
      ((pull).map u.hom) l r w) →
    let F : ModAt(U) ⥤ ModAt(V) := SheafOfModules.overMap.{1} (ringCatSheaf O) j
    let _ : F.Additive := { map_add := by intros; rfl }
    let _ := (sliceModuleRestriction_exact (ringCatSheaf O) U).2 j |>.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf O) U).2 j |>.2
    let ϕ := sliceMapRingedMorphism O j
    let Φ := sliceMapRingedMorphism_modulePullbackIso O j
    let L := Sheaf.modulePullback (O.over U) (O.over V) ϕ
    let _ : L.Monoidal := Sheaf.modulePullbackMonoidal _ _ ϕ
    ∀ (m : F.mapArrow.obj i ⟶ k),
      (∀ (Z : Over V) (x : (SheafOfModules.dual G₂).val.obj (op Z))
        (z : G₁.val.obj (op ((Over.map j).obj Z))),
        evaluateSheafDualSection (O.over U) G₁ ((Over.map j).obj Z) z (l.hom.app (op Z) x) =
          evaluateSheafDualSection (O.over V) G₂ Z (m.right.val.app (op Z) z) x) →
      (∀ (Z : Over V) (x : (SheafOfModules.dual M₂).val.obj (op Z))
        (z : M₁.val.obj (op ((Over.map j).obj Z))),
        evaluateSheafDualSection (O.over U) M₁ ((Over.map j).obj Z) z (r.hom.app (op Z) x) =
          evaluateSheafDualSection (O.over V) M₂ Z (m.left.val.app (op Z) z) x) →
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
    let E₁ := SheafOfModules.overFunctor.{1} (ringCatSheaf R) P₁
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).1.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).1.2
    let _ : E₁.Additive := { map_add := by intros; rfl }
    let L₁ := (E₁.mapDerivedCategory (C₂ := SheafOfModules.{1} (ringCatSheaf (R.over P₁)))).obj X₀
    let d₁ := (Sheaf.moduleDirectImage d₁₀.vA).map du
    ∀ (c₁ : NormalChartTransitivityData d₁ L₁),
    isNormalChartSliceComparison P₁ U R O v₀ d₁₀.rEt d₁₀.rFl d₁₀.vA d₁₀.square d₁₀.hModuleEt d₁₀.hModuleFl X₀ K du a f c₁ →
    let E₂ := SheafOfModules.overFunctor.{1} (ringCatSheaf R) P₂
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₂).1.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₂).1.2
    let _ : E₂.Additive := { map_add := by intros; rfl }
    let L₂ := (E₂.mapDerivedCategory (C₂ := SheafOfModules.{1} (ringCatSheaf (R.over P₂)))).obj X₀
    let d₂ := (Sheaf.moduleDirectImage d₂₀.vA).map dv
    ∀ (c₂ : NormalChartTransitivityData d₂ L₂),
    isNormalChartSliceComparison P₂ V R O v₀ d₂₀.rEt d₂₀.rFl d₂₀.vA d₂₀.square d₂₀.hModuleEt d₂₀.hModuleFl X₀ K dv b g c₂ →
    (let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).2 g₀ |>.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).2 g₀ |>.2
    let _ : (SheafOfModules.overMap.{1} (ringCatSheaf R) g₀).Additive := ⟨by intros; rfl⟩
    let _ : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf R).over P₁)) :=
      inferInstanceAs (HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over P₁))))
    let _ : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf R).over P₂)) :=
      inferInstanceAs (HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over P₂))))
    let P : SheafOfModules.{1} (ringCatSheaf (R.over P₁)) ⥤ SheafOfModules.{1} (ringCatSheaf (R.over P₂)) :=
      SheafOfModules.overMap.{1} (ringCatSheaf R) g₀
    let H := chartSliceModuleDirectImageBaseChangeIso v₀ g₀ j a₁ a₂ d₁₀ d₂₀ hnat
    ∀ (β : P.mapArrow.obj (Arrow.mk d₁) ⟶ Arrow.mk d₂),
      β.left = H.inv.app M₁ ≫ (Sheaf.moduleDirectImage d₂₀.vA).map m.left →
      β.right = H.inv.app G₁ ≫ (Sheaf.moduleDirectImage d₂₀.vA).map m.right →
      let z := (derivedTwoTermRestrictionIso P (-1) (a := Arrow.mk d₁) (Iso.refl _)).inv ≫
        (cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf (R.over P₂))) (-1) ⋙ DerivedCategory.Q).map β
      P.mapDerivedCategory.map c₁.conormalMap ≫ z =
        (derivedSliceModuleRestrictionComp (ringCatSheaf R) g₀).hom.app X₀ ≫ c₂.conormalMap) →
    Nonempty (τ ≫ ((Over.map j).op.toPseudofunctor.whiskerLeft f ≫ change) ≅ g) := by
  refine fun f g change hc hc' τ l r w hτ m hl hr c₁ cmp₁ c₂ cmp₂ hsq => ?_
  refine moduleQuotient_pointTranspose J j O R P₁ P₂ v₀ X₀
    d₁₀.rEt d₁₀.rFl d₁₀.vA d₁₀.square d₁₀.hModuleEt d₁₀.hModuleFl d₂₀.rEt d₂₀.rFl d₂₀.vA d₂₀.square d₂₀.hModuleEt d₂₀.hModuleFl K du dv
    f g change hc hc' τ l r w hτ m hl hr c₁ cmp₁ c₂ cmp₂ ?_
  exact signedDual_chartInternalHom R O v₀ g₀ j d₁₀ d₂₀ hnat
    d₁₀.hModuleEt d₁₀.hModuleFl hE₁ hF₁ d₂₀.hModuleEt d₂₀.hModuleFl hE₂ hF₂ X₀ du dv m c₁.conormalMap c₂.conormalMap hsq
end HodgeAtoms.Stack.CotangentLocal
