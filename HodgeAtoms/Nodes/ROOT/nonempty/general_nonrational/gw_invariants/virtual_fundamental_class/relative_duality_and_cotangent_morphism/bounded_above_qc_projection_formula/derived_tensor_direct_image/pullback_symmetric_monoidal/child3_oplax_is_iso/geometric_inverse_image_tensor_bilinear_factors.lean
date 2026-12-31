module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.module_inverse_image_tensor_presheaf_bilinear_factors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.module_tensor_presheaf_map_sheafification_lift
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- The transported pure-tensor pairing factors through the target sheaf tensor product. -/
@[blueprint "module_inverse_image_tensor_bilinear_factors"]
theorem moduleInverseImageTensorBilinearFactors
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (f : GeometricMorphism J K)
    (M N : SheafOfModules.{w} (ringCatSheaf R)) :
    let B := (ringedInverseImage f).obj R
    let L := CategoryTheory.Sheaf.moduleInverseImage f R
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})
    let V := SheafOfModules.toSheaf (ringCatSheaf B) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})
    letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    letI : f.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.L
    ∃ g : L.obj M ⊗ L.obj N ⟶ L.obj (M ⊗ N),
      moduleTensorBilinearSheafMap B (L.obj M) (L.obj N) ≫ V.map g =
        Functor.LaxMonoidal.μ f.L (U.obj M) (U.obj N) ≫
          f.L.map (moduleTensorBilinearSheafMap R M N) := by
  dsimp only
  let B := (ringedInverseImage f).obj R
  let L := CategoryTheory.Sheaf.moduleInverseImage f R
  let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})
  let V := SheafOfModules.toSheaf (ringCatSheaf B) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})
  letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  letI : f.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.L
  let b := moduleTensorBilinearSheafMap B (L.obj M) (L.obj N)
  let t := Functor.LaxMonoidal.μ f.L (U.obj M) (U.obj N) ≫
    f.L.map (moduleTensorBilinearSheafMap R M N)
  obtain ⟨q, hq⟩ := moduleInverseImageTensorPresheafBilinearFactors R f M N
  exact moduleTensorPresheafMapSheafificationLift B (L.obj M) (L.obj N)
    (L.obj (M ⊗ N)) q t hq

end CategoryTheory.Sheaf
