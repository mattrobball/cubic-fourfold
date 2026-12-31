module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- Compatibility of the direct-image comparison on the étale charts
with the flat module comparison via the square and the two counits. -/
def MarkedChartMateEquation
    {C₁ C₂ D₁ D₂ : Type 1} [SmallCategory C₁] [SmallCategory C₂]
    [SmallCategory D₁] [SmallCategory D₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K₂.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J₁ AddCommGrpCat.{1}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify J₂ AddCommGrpCat.{1}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify K₁ AddCommGrpCat.{1}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify K₂ AddCommGrpCat.{1}] [K₂.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {S₁ : Sheaf J₁ CommRingCat.{1}} {S₂ : Sheaf J₂ CommRingCat.{1}}
    {T₁ : Sheaf K₁ CommRingCat.{1}} {T₂ : Sheaf K₂ CommRingCat.{1}}
    (w₁ : RingedToposMorphism S₁ T₁) (w₂ : RingedToposMorphism S₂ T₂)
    (h : RingedToposMorphism S₁ S₂) (g₁ : RingedToposMorphism T₁ T₂)
    (esq : RingedToposMorphism.Iso (w₁.comp g₁) (h.comp w₂))
    (M₁ : SheafOfModules.{1} (ringCatSheaf T₁)) (M₂ : SheafOfModules.{1} (ringCatSheaf T₂))
    (t : (modulePullback T₁ T₂ g₁).obj M₁ ≅ M₂)
    (j : (modulePullback S₁ S₂ h).obj ((moduleDirectImage w₁).obj M₁) ≅
      (moduleDirectImage w₂).obj M₂) : Prop :=
  let B₁ := (moduleDirectImage w₁).obj M₁
  (modulePullbackCompIso w₁ g₁).inv.app B₁ ≫ (modulePullbackTwoIso esq).hom.app B₁ ≫
      (modulePullbackCompIso h w₂).hom.app B₁ ≫ (modulePullback _ _ w₂).map j.hom ≫
        (modulePullbackDirectImageAdjunction _ _ w₂).counit.app M₂ =
    (modulePullback _ _ g₁).map ((modulePullbackDirectImageAdjunction _ _ w₁).counit.app M₁) ≫
      t.hom

/-- Expand the mate equation to the two composites of pullback maps and counits. -/
theorem markedChartMateEquation_iff
    {C₁ C₂ D₁ D₂ : Type 1} [SmallCategory C₁] [SmallCategory C₂]
    [SmallCategory D₁] [SmallCategory D₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K₂.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J₁ AddCommGrpCat.{1}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify J₂ AddCommGrpCat.{1}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify K₁ AddCommGrpCat.{1}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify K₂ AddCommGrpCat.{1}] [K₂.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {S₁ : Sheaf J₁ CommRingCat.{1}} {S₂ : Sheaf J₂ CommRingCat.{1}}
    {T₁ : Sheaf K₁ CommRingCat.{1}} {T₂ : Sheaf K₂ CommRingCat.{1}}
    (w₁ : RingedToposMorphism S₁ T₁) (w₂ : RingedToposMorphism S₂ T₂)
    (h : RingedToposMorphism S₁ S₂) (g₁ : RingedToposMorphism T₁ T₂)
    (esq : RingedToposMorphism.Iso (w₁.comp g₁) (h.comp w₂))
    (M₁ : SheafOfModules.{1} (ringCatSheaf T₁)) (M₂ : SheafOfModules.{1} (ringCatSheaf T₂))
    (t : (modulePullback T₁ T₂ g₁).obj M₁ ≅ M₂)
    (j : (modulePullback S₁ S₂ h).obj ((moduleDirectImage w₁).obj M₁) ≅
      (moduleDirectImage w₂).obj M₂) :
    MarkedChartMateEquation w₁ w₂ h g₁ esq M₁ M₂ t j ↔
  (
  let B₁ := (moduleDirectImage w₁).obj M₁
  (modulePullbackCompIso w₁ g₁).inv.app B₁ ≫ (modulePullbackTwoIso esq).hom.app B₁ ≫
      (modulePullbackCompIso h w₂).hom.app B₁ ≫ (modulePullback _ _ w₂).map j.hom ≫
        (modulePullbackDirectImageAdjunction _ _ w₂).counit.app M₂ =
    (modulePullback _ _ g₁).map ((modulePullbackDirectImageAdjunction _ _ w₁).counit.app M₁) ≫
      t.hom) := Iff.rfl

end HodgeAtoms.Stack
