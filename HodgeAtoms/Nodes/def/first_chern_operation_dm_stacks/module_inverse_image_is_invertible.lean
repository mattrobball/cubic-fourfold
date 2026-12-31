module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.module_inverse_image_local_chart_cover
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.module_inverse_image_local_chart_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- The module inverse image pulls back local rank-one trivializations to trivializations over
its inverse-image coefficient ring. -/
@[blueprint "module_inverse_image_is_invertible"]
theorem moduleInverseImage_isInvertible
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ Y : D, HasWeakSheafify (K.over Y) AddCommGrpCat.{w}]
    [∀ Y : D, (K.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf R))
    [hM : TauCeti.SheafOfModules.IsInvertible M] :
    TauCeti.SheafOfModules.IsInvertible
      ((CategoryTheory.Sheaf.moduleInverseImage f R).obj M) := by
  let t : TauCeti.SheafOfModules.LocalTrivializations M :=
    TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M
  obtain ⟨I, Y, index, p, hY⟩ :=
    HodgeAtoms.Stack.moduleInverseImageLocalChartCover f t.X t.coversTop
  have hIso := HodgeAtoms.Stack.moduleInverseImageLocalChartIso f R M t Y index p
  let t' : TauCeti.SheafOfModules.LocalTrivializations
      ((CategoryTheory.Sheaf.moduleInverseImage f R).obj M) :=
    { I := I
      X := Y
      coversTop := hY
      iso := fun i => Classical.choice (hIso i) }
  exact t'.isInvertible

end HodgeAtoms.Stack
