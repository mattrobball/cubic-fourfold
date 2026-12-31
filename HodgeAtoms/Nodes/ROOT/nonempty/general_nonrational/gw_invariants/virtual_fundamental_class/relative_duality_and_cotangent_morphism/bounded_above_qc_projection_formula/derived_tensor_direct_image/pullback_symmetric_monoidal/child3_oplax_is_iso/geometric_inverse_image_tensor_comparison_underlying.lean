module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_geometric_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.module_inverse_image_tensor_pairing_after_product_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.module_inverse_image_tensor_oplax_mate_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.module_inverse_image_tensor_mate_underlying_counit

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- The tensor mate sends the transported pure-tensor pairing to the target pure-tensor pairing. -/
@[blueprint "module_inverse_image_tensor_comparison_underlying"]
theorem moduleInverseImageTensorComparisonUnderlying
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
    let L := moduleInverseImage f R
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})
    let V := SheafOfModules.toSheaf (ringCatSheaf B) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})
    letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    letI : f.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.L
    let φ₀ : RingedToposMorphism R B := { geometric := f, structureMap := 𝟙 _ }
    letI := moduleDirectImageLaxMonoidal R B φ₀
    letI : L.OplaxMonoidal := (moduleInverseImageDirectImageAdjunction φ₀).leftAdjointOplaxMonoidal
    ∀ (d : L.obj (M ⊗ N) ⟶ L.obj M ⊗ L.obj N),
      d = Functor.OplaxMonoidal.δ L M N →
      (Functor.LaxMonoidal.μ f.L (U.obj M) (U.obj N) ≫
          f.L.map (moduleTensorBilinearSheafMap R M N)) ≫ V.map d =
        moduleTensorBilinearSheafMap B (L.obj M) (L.obj N) := by
  intro B L U V φ₀ d hd
  letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  letI : f.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.L
  letI := moduleDirectImageLaxMonoidal R B φ₀
  letI : L.OplaxMonoidal :=
    (moduleInverseImageDirectImageAdjunction φ₀).leftAdjointOplaxMonoidal
  rw [hd]
  rw [moduleInverseImageTensorOplaxMateFormula R f M N]
  rw [moduleInverseImageTensorMateUnderlyingCounit R f M N _]
  exact moduleInverseImageTensorPairingAfterProductDescent R f M N

end CategoryTheory.Sheaf
