module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.module_inverse_image_free_over_iso

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ Y, HasWeakSheafify (K.over Y) AddCommGrpCat.{w}]
  [∀ Y, (K.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Free modules transport along a module inverse image followed by restriction
to a slice: for a finite index type, the restriction to `Y` of the module
inverse image of the free module is isomorphic to the free module over the
restricted inverse-image ring. -/
@[blueprint "module_inverse_image_over_free_iso"]
theorem moduleInverseImage_over_freeIso
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w})
    {Y : D} (I : Type w) [Finite I] :
    Nonempty ((((moduleInverseImage f R).obj
        (SheafOfModules.free (R := ringCatSheaf R) I)).over Y) ≅
      SheafOfModules.free
        (R := (ringCatSheaf ((ringedInverseImage f).obj R)).over Y) I) := by
  have : PreservesFiniteLimits (moduleInverseImage f R) :=
    (moduleInverseImage_exact f R).1
  have : (moduleInverseImage f R).Additive :=
    Functor.additive_of_preserves_binary_products (moduleInverseImage f R)
  let F := moduleInverseImage f R ⋙
    SheafOfModules.overFunctor (ringCatSheaf ((ringedInverseImage f).obj R)) Y
  have : F.Additive := inferInstance
  let _ := Fintype.ofFinite I
  have : PreservesBiproduct (fun _ : I ↦ 𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) F :=
    ⟨fun {b} hb => ⟨isBilimitOfTotal _ (by
      change (∑ i, F.map (b.π i) ≫ F.map (b.ι i)) = 𝟙 _
      simpa only [← F.map_comp, ← F.map_sum, F.map_id] using
        congrArg F.map (IsBilimit.total hb))⟩⟩
  obtain ⟨eUnit⟩ := HodgeAtoms.Stack.moduleInverseImageFreeOverIso f R Y
  exact ⟨(F.mapIso (TauCeti.SheafOfModules.biproductIsoFree (R := R) I).symm) ≪≫
    (F.mapBiproduct (fun _ : I ↦ 𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))) ≪≫
    (biproduct.mapIso (fun _ ↦ eUnit.symm)) ≪≫
    TauCeti.SheafOfModules.biproductIsoFree
      (R := ((ringedInverseImage f).obj R).over Y) I⟩

end CategoryTheory.Sheaf
