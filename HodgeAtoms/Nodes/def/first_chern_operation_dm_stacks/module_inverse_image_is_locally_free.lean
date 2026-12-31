module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.module_inverse_image_local_chart_cover
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.module_inverse_image_local_generators_over_free_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- The module inverse image carries locally free sheaves of modules to locally free sheaves of
modules over the inverse-image coefficient ring. -/
@[blueprint "module_inverse_image_is_locally_free"]
theorem moduleInverseImage_isLocallyFree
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
    (q : SheafOfModules.LocalGeneratorsData.{w} M) [q.IsLocallyFreeData] [q.IsFiniteType] :
    SheafOfModules.isLocallyFree
      (ringCatSheaf ((CategoryTheory.Sheaf.ringedInverseImage f).obj R))
      ((CategoryTheory.Sheaf.moduleInverseImage f R).obj M) := by
  obtain ⟨I, Y, index, p, hY⟩ :=
    HodgeAtoms.Stack.moduleInverseImageLocalChartCover f q.X q.coversTop
  have hIso := HodgeAtoms.Stack.moduleInverseImage_localGenerators_over_freeIso f R M q Y index p
  let q' : ((CategoryTheory.Sheaf.moduleInverseImage f R).obj M).LocalGeneratorsData :=
    { I := I
      X := Y
      coversTop := hY
      generators i := (SheafOfModules.free.generatingSections
        (R := (ringCatSheaf ((CategoryTheory.Sheaf.ringedInverseImage f).obj R)).over (Y i))
        ((q.generators (index i)).I)).equivOfIso (Classical.choice (hIso i)) }
  have : q'.IsLocallyFreeData := ⟨fun _i => inferInstance⟩
  exact q'.isLocallyFree

end HodgeAtoms.Stack
