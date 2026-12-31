module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartRestrictionSquareAt
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormalData
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormalData
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal
section
attribute [-instance] ReflQuiver.toQuiver CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {U V : C} {j : V ⟶ U}

variable {O : Sheaf J CommRingCat.{1}}
    [J.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify (J.over U) AddCommGrpCat.{1}]
    [HasSheafify (J.over V) AddCommGrpCat.{1}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
attribute [local irreducible] Sheaf.moduleDirectImage
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of conormal maps on the two slices for the prescribed module change. -/
theorem chartSliceConormalSquare_apply
    {E : Type 1} [SmallCategory E] {I : GrothendieckTopology E}
    {R : Sheaf I CommRingCat.{1}} {P₁ P₂ : E}
    [I.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasWeakSheafify I AddCommGrpCat.{1}] [I.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    {v₀ : Sheaf.RingedToposMorphism R O}
    {X₀ : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))}
    [HasWeakSheafify (I.over P₁) AddCommGrpCat.{1}]
    [(I.over P₁).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over P₁)))]
    [HasWeakSheafify (I.over P₂) AddCommGrpCat.{1}]
    [(I.over P₂).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over P₂)))]
    [HasSheafify I (Type 1)] [HasSheafify J (Type 1)]
    {g₀ : P₂ ⟶ P₁}
    {a₁ : v₀.geometric.L.obj ((presheafToSheaf I (Type 1)).obj (CategoryTheory.yoneda.obj P₁)) ⟶
      (presheafToSheaf J (Type 1)).obj (CategoryTheory.yoneda.obj U)}
    {a₂ : v₀.geometric.L.obj ((presheafToSheaf I (Type 1)).obj (CategoryTheory.yoneda.obj P₂)) ⟶
      (presheafToSheaf J (Type 1)).obj (CategoryTheory.yoneda.obj V)}
    [IsIso a₁] [IsIso a₂]
    {d₁₀ : ChartSliceData R O v₀ P₁ U a₁} {d₂₀ : ChartSliceData R O v₀ P₂ V a₂}
    {hnat : v₀.geometric.L.map ((presheafToSheaf I (Type 1)).map (CategoryTheory.yoneda.map g₀)) ≫
        a₁ = a₂ ≫ (presheafToSheaf J (Type 1)).map (CategoryTheory.yoneda.map j)}
    {M₁ G₁ : SheafOfModules.{1} (ringCatSheaf (O.over U))} {M₂ G₂ : SheafOfModules.{1} (ringCatSheaf (O.over V))} {du : M₁ ⟶ G₁} {dv : M₂ ⟶ G₂}
    {m : (SheafOfModules.overMap (ringCatSheaf O) j).mapArrow.obj (Arrow.mk du) ⟶ Arrow.mk dv}
    {hu hv : {B : Type 1} → B → Prop}
    (hsq : chartSliceConormalSquare J j O R P₁ P₂ v₀ X₀ g₀ d₁₀ d₂₀ hnat du dv m @hu @hv) :
    isNormalizedSliceRestriction R P₁ d₁₀.rEt d₁₀.eEt d₁₀.hModuleEt →
    isNormalizedSliceRestriction O U d₁₀.rFl d₁₀.eFl d₁₀.hModuleFl →
    isNormalizedSliceRestriction R P₂ d₂₀.rEt d₂₀.eEt d₂₀.hModuleEt →
    isNormalizedSliceRestriction O V d₂₀.rFl d₂₀.eFl d₂₀.hModuleFl →
    let E₁ := SheafOfModules.overFunctor.{1} (ringCatSheaf R) P₁
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).1.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).1.2
    let _ : E₁.Additive := { map_add := by intros; rfl }
    let L₁ := (E₁.mapDerivedCategory (C₂ := SheafOfModules.{1} (ringCatSheaf (R.over P₁)))).obj X₀
    let d₁ := (Sheaf.moduleDirectImage d₁₀.vA).map du
    ∀ (c₁ : NormalChartTransitivityData d₁ L₁),
    let E₂ := SheafOfModules.overFunctor.{1} (ringCatSheaf R) P₂
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₂).1.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₂).1.2
    let _ : E₂.Additive := { map_add := by intros; rfl }
    let L₂ := (E₂.mapDerivedCategory (C₂ := SheafOfModules.{1} (ringCatSheaf (R.over P₂)))).obj X₀
    let d₂ := (Sheaf.moduleDirectImage d₂₀.vA).map dv
    ∀ (c₂ : NormalChartTransitivityData d₂ L₂),
    hu c₁.conormalMap → hv c₂.conormalMap →
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).2 g₀ |>.1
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
        (derivedSliceModuleRestrictionComp (ringCatSheaf R) g₀).hom.app X₀ ≫ c₂.conormalMap := by
  unfold chartSliceConormalSquare at hsq
  with_reducible_and_instances exact hsq
end
end HodgeAtoms.Stack.CotangentLocal

namespace HodgeAtoms.Stack.CotangentLocal
section
attribute [local instance 1200] SheafOfModules.instPreadditive
variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {U V : C} {j : V ⟶ U}

variable {O : Sheaf J CommRingCat.{1}}
    [J.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify (J.over U) AddCommGrpCat.{1}]
    [HasSheafify (J.over V) AddCommGrpCat.{1}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
attribute [local irreducible] Sheaf.moduleDirectImage
-- As in chartSliceConormalSquare_apply, identify modules over the two presentations of the restricted ring sheaf.
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- It suffices to compare the conormal maps satisfying the two witness predicates.
The other transitivity data and the normalizations need not enter the comparison. -/
theorem chartSliceConormalSquare_intro
    {E : Type 1} [SmallCategory E] {I : GrothendieckTopology E}
    {R : Sheaf I CommRingCat.{1}} {P₁ P₂ : E}
    [I.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasWeakSheafify I AddCommGrpCat.{1}] [I.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    {v₀ : Sheaf.RingedToposMorphism R O}
    {X₀ : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))}
    [HasWeakSheafify (I.over P₁) AddCommGrpCat.{1}]
    [(I.over P₁).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [loc₁ : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over P₁)))]
    [HasWeakSheafify (I.over P₂) AddCommGrpCat.{1}]
    [(I.over P₂).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [loc₂ : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over P₂)))]
    [HasSheafify I (Type 1)] [HasSheafify J (Type 1)]
    {g₀ : P₂ ⟶ P₁}
    {a₁ : v₀.geometric.L.obj ((presheafToSheaf I (Type 1)).obj (CategoryTheory.yoneda.obj P₁)) ⟶
      (presheafToSheaf J (Type 1)).obj (CategoryTheory.yoneda.obj U)}
    {a₂ : v₀.geometric.L.obj ((presheafToSheaf I (Type 1)).obj (CategoryTheory.yoneda.obj P₂)) ⟶
      (presheafToSheaf J (Type 1)).obj (CategoryTheory.yoneda.obj V)}
    [IsIso a₁] [IsIso a₂]
    {d₁₀ : ChartSliceData R O v₀ P₁ U a₁} {d₂₀ : ChartSliceData R O v₀ P₂ V a₂}
    {hnat : v₀.geometric.L.map ((presheafToSheaf I (Type 1)).map (CategoryTheory.yoneda.map g₀)) ≫
        a₁ = a₂ ≫ (presheafToSheaf J (Type 1)).map (CategoryTheory.yoneda.map j)}
    {M₁ G₁ : SheafOfModules.{1} (ringCatSheaf (O.over U))} {M₂ G₂ : SheafOfModules.{1} (ringCatSheaf (O.over V))} {du : M₁ ⟶ G₁} {dv : M₂ ⟶ G₂}
    {m : (SheafOfModules.overMap (ringCatSheaf O) j).mapArrow.obj (Arrow.mk du) ⟶ Arrow.mk dv}
    {hu hv : {B : Type 1} → B → Prop}
    (hsq :
    let E₁ := SheafOfModules.overFunctor.{1} (ringCatSheaf R) P₁
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).1.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).1.2
    let _ : E₁.Additive := { map_add := by intros; rfl }
    let L₁ := (E₁.mapDerivedCategory (C₂ := SheafOfModules.{1} (ringCatSheaf (R.over P₁)))).obj X₀
    let d₁ := (Sheaf.moduleDirectImage d₁₀.vA).map du
    ∀ (c₁ : L₁ ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf (R.over P₁))) (-1)).obj (Arrow.mk d₁))),
    let E₂ := SheafOfModules.overFunctor.{1} (ringCatSheaf R) P₂
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₂).1.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₂).1.2
    let _ : E₂.Additive := { map_add := by intros; rfl }
    let L₂ := (E₂.mapDerivedCategory (C₂ := SheafOfModules.{1} (ringCatSheaf (R.over P₂)))).obj X₀
    let d₂ := (Sheaf.moduleDirectImage d₂₀.vA).map dv
    ∀ (c₂ : L₂ ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf (R.over P₂))) (-1)).obj (Arrow.mk d₂))),
    hu c₁ → hv c₂ →
    let P : SheafOfModules.{1} (ringCatSheaf (R.over P₁)) ⥤ SheafOfModules.{1} (ringCatSheaf (R.over P₂)) :=
      SheafOfModules.overMap.{1} (ringCatSheaf R) g₀
    let H := chartSliceModuleDirectImageBaseChangeIso v₀ g₀ j a₁ a₂ d₁₀ d₂₀ hnat
    ∀ (β : P.mapArrow.obj (Arrow.mk d₁) ⟶ Arrow.mk d₂),
      β.left = H.inv.app M₁ ≫ (Sheaf.moduleDirectImage d₂₀.vA).map m.left →
      β.right = H.inv.app G₁ ≫ (Sheaf.moduleDirectImage d₂₀.vA).map m.right →
      chartRestrictionSquareAt R P₁ P₂ g₀ X₀ β c₁ c₂) :
    chartSliceConormalSquare J j O R P₁ P₂ v₀ X₀ g₀ d₁₀ d₂₀ hnat du dv m @hu @hv := by
  unfold chartSliceConormalSquare
  refine fun _ _ _ _ c₁ c₂ h₁ h₂ => ?_
  refine fun β hl hr => ?_
  exact (chartRestrictionSquareAt_iff R P₁ P₂ g₀ X₀ β c₁.conormalMap c₂.conormalMap).1
    (hsq c₁.conormalMap c₂.conormalMap h₁ h₂ β hl hr)
end
end HodgeAtoms.Stack.CotangentLocal
