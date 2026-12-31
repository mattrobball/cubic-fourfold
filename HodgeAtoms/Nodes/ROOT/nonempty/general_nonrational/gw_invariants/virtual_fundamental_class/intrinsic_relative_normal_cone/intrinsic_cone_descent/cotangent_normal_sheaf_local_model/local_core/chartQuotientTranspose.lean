module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartDataQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormalData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormalData.api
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

/-- A transpose of a quotient morphism realized by a module square whose
two components satisfy the indicated section conditions. -/
abbrev IsModuleQuotientTranspose
    {M₁ G₁ : ModAt(U)} {M₂ G₂ : ModAt(V)} (du : M₁ ⟶ G₁) (dv : M₂ ⟶ G₂) :
    let a := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ ModAt(U))).map
      (@Quiver.Hom.op ModAt(U) (@CategoryStruct.toQuiver ModAt(U)
        (@Category.toCategoryStruct ModAt(U) SheafOfModules.instCategory)) M₁ G₁ du))
    let b := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ ModAt(V))).map
      (@Quiver.Hom.op ModAt(V) (@CategoryStruct.toQuiver ModAt(V)
        (@Category.toCategoryStruct ModAt(V) SheafOfModules.instCategory)) M₂ G₂ dv))
    let u := W(U).mapArrow.obj a
    let v := W(V).mapArrow.obj b
    ∀ (_τ : Y(v) ⟶ (Over.map j).op.toPseudofunctor.comp Q(u)),
    ∀ (_p _q : {B : Type 1} → B → Prop), Prop := by
  intro a b u v τ p q
  let i := Arrow.mk du
  let k := Arrow.mk dv
  let F := SheafOfModules.overMap.{1} (ringCatSheaf O) j
  exact
    (∃ (l : v.left ⟶ (pull).obj u.left) (r : v.right ⟶ (pull).obj u.right)
      (w : v.hom ≫ r = l ≫ (pull).map u.hom),
    Nonempty (τ ≫ res(u) ≅ selectedPushforwardStackCoherence J V v.hom
      ((pull).map u.hom) l r w) ∧
    ∃ m : F.mapArrow.obj i ⟶ k, p m.left ∧ q m.right ∧
      (∀ (Z : Over V) (x : (SheafOfModules.dual G₂).val.obj (op Z))
        (z : G₁.val.obj (op ((Over.map j).obj Z))),
        evaluateSheafDualSection (O.over U) G₁ ((Over.map j).obj Z) z (l.hom.app (op Z) x) =
          evaluateSheafDualSection (O.over V) G₂ Z (m.right.val.app (op Z) z) x) ∧
      (∀ (Z : Over V) (x : (SheafOfModules.dual M₂).val.obj (op Z))
        (z : M₁.val.obj (op ((Over.map j).obj Z))),
        evaluateSheafDualSection (O.over U) M₁ ((Over.map j).obj Z) z (r.hom.app (op Z) x) =
          evaluateSheafDualSection (O.over V) M₂ Z (m.left.val.app (op Z) z) x))

attribute [local irreducible] Sheaf.moduleDirectImage
-- The induced derived functors use the abelian instances for both slices,
-- written with the restriction of the ring sheaf in two equivalent forms.
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- A flat transpose carrying the two conormal witnesses compatibly gives
the comparison of normalized quotient maps on the two slices. -/
theorem moduleQuotient_chartTranspose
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
    ∀ (τ : Y(v) ⟶ (Over.map j).op.toPseudofunctor.comp Q(u)),
    let F : ModAt(U) ⥤ ModAt(V) := SheafOfModules.overMap.{1} (ringCatSheaf O) j
    ∀ (p q hu hv : {B : Type 1} → B → Prop),
    IsModuleQuotientTranspose J j O du dv τ @p @q →
    (∀ (m : F.mapArrow.obj i ⟶ k), p m.left → q m.right →
      chartSliceConormalSquare J j O R P₁ P₂ v₀ X₀ g₀ d₁₀ d₂₀ hnat du dv m @hu @hv) →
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
    hu c₁.conormalMap → hv c₂.conormalMap →
    Nonempty (τ ≫ ((Over.map j).op.toPseudofunctor.whiskerLeft f ≫ change) ≅ g) := by
  refine fun f g change hc hc' τ p q hu hv ht hsq c₁ cmp₁ c₂ cmp₂ hm hn => ?_
  unfold IsModuleQuotientTranspose at ht
  refine ht.elim fun l hl => hl.elim fun r hr => hr.elim fun w hw => ?_
  refine hw.2.elim fun m h => ?_
  with_reducible_and_instances
    refine moduleQuotient_chartData J j O R P₁ P₂ v₀ X₀ g₀ d₁₀ d₂₀ hnat hE₁ hF₁ hE₂ hF₂ K du dv
      f g change hc hc' τ l r w hw.1 m h.2.2.1 h.2.2.2 c₁ cmp₁ c₂ cmp₂ ?_
  with_reducible_and_instances
    exact chartSliceConormalSquare_apply (hsq m h.1 h.2.1) hE₁ hF₁ hE₂ hF₂ c₁ c₂ hm hn

end HodgeAtoms.Stack.CotangentLocal
