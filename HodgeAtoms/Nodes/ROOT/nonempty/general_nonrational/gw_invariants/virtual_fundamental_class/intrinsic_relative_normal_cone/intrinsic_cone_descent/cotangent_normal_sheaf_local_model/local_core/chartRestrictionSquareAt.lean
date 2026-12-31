module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormalData
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal
attribute [local instance 1200] SheafOfModules.instPreadditive
variable {E : Type 1} [SmallCategory E] {I : GrothendieckTopology E}
    (R : Sheaf I CommRingCat.{1}) (P₁ P₂ : E)
    [I.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [I.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    [(I.over P₁).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [loc₁ : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over P₁)))]
    [(I.over P₂).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [loc₂ : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over P₂)))]
    (g₀ : P₂ ⟶ P₁)
    (X₀ : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)))
    {a : Arrow (SheafOfModules.{1} (ringCatSheaf (R.over P₁)))}
    {a' : Arrow (SheafOfModules.{1} (ringCatSheaf (R.over P₂)))}
    (β : (SheafOfModules.overMap (ringCatSheaf R) g₀).mapArrow.obj a ⟶ a')

set_option quotPrecheck false in
local notation "sliceL[" R "," P₁ "," X₀ "]" => (
    let E₁ := SheafOfModules.overFunctor.{1} (ringCatSheaf R) P₁
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).1.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).1.2
    let _ : E₁.Additive := { map_add := by intros; rfl }
    let L₁ := (E₁.mapDerivedCategory (C₂ := SheafOfModules.{1} (ringCatSheaf (R.over P₁)))).obj X₀
    L₁)

-- Identify restriction of the ring sheaf with the ring sheaf on the slice.
set_option backward.isDefEq.respectTransparency false in
/-- Restrict the first two-term presentation to the smaller slice and compare
the two maps there using the given arrow between presentations. -/
def chartRestrictionSquareAt
    (c₁ : sliceL[R,P₁,X₀] ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj a))
    (c₂ : sliceL[R,P₂,X₀] ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj a')) : Prop :=
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).2 g₀ |>.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).2 g₀ |>.2
    let _ : (SheafOfModules.overMap.{1} (ringCatSheaf R) g₀).Additive := ⟨by intros; rfl⟩
    letI : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf R).over P₁)) := loc₁
    letI : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf R).over P₂)) := loc₂
    let P : SheafOfModules.{1} (ringCatSheaf (R.over P₁)) ⥤ SheafOfModules.{1} (ringCatSheaf (R.over P₂)) :=
      SheafOfModules.overMap.{1} (ringCatSheaf R) g₀
    let z := (derivedTwoTermRestrictionIso P (-1) (a := a) (Iso.refl _)).inv ≫
        (cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf (R.over P₂))) (-1) ⋙ DerivedCategory.Q).map β
    P.mapDerivedCategory.map c₁ ≫ z =
        (derivedSliceModuleRestrictionComp (ringCatSheaf R) g₀).hom.app X₀ ≫ c₂

-- Identify restriction of the ring sheaf with the ring sheaf on the slice.
set_option backward.isDefEq.respectTransparency false in
/-- The restriction square is the equality obtained using the canonical comparison
between derived restriction and the two-term complex of the restricted arrow. -/
theorem chartRestrictionSquareAt_iff
    (c₁ : sliceL[R,P₁,X₀] ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj a))
    (c₂ : sliceL[R,P₂,X₀] ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj a')) :
    chartRestrictionSquareAt R P₁ P₂ g₀ X₀ β c₁ c₂ ↔
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).2 g₀ |>.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).2 g₀ |>.2
    let _ : (SheafOfModules.overMap.{1} (ringCatSheaf R) g₀).Additive := ⟨by intros; rfl⟩
    letI : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf R).over P₁)) := loc₁
    letI : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf R).over P₂)) := loc₂
    let P : SheafOfModules.{1} (ringCatSheaf (R.over P₁)) ⥤ SheafOfModules.{1} (ringCatSheaf (R.over P₂)) :=
      SheafOfModules.overMap.{1} (ringCatSheaf R) g₀
    let z := (derivedTwoTermRestrictionIso P (-1) (a := a) (Iso.refl _)).inv ≫
        (cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf (R.over P₂))) (-1) ⋙ DerivedCategory.Q).map β
    P.mapDerivedCategory.map c₁ ≫ z =
        (derivedSliceModuleRestrictionComp (ringCatSheaf R) g₀).hom.app X₀ ≫ c₂ := Iff.rfl

end HodgeAtoms.Stack.CotangentLocal
