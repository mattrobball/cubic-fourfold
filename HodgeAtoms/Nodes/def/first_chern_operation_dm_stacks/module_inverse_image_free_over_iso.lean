module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- The module inverse image of the unit module sheaf restricts to the unit module over the inverse-image coefficient ring. -/
@[blueprint "module_inverse_image_free_over_iso"]
theorem moduleInverseImageFreeOverIso
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ Y : D, HasWeakSheafify (K.over Y) AddCommGrpCat.{w}]
    [∀ Y : D, (K.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w})
    (Y0 : D) :
    Nonempty
      (_root_.SheafOfModules.unit
        ((ringCatSheaf ((CategoryTheory.Sheaf.ringedInverseImage f).obj R)).over Y0) ≅
        ((CategoryTheory.Sheaf.moduleInverseImage f R).obj
          (_root_.SheafOfModules.unit (ringCatSheaf R))).over Y0) := by
  exact ⟨Iso.refl _⟩

end HodgeAtoms.Stack
