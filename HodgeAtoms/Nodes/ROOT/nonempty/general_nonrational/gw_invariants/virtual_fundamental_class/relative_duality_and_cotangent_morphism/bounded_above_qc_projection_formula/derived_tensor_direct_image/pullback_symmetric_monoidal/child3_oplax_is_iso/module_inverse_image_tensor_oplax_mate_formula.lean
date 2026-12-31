module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_geometric_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- The tensor comparison of the module inverse image is the mate of the unit-tensor composite
for the associated module adjunction. -/
@[blueprint "module_inverse_image_tensor_oplax_mate_formula"]
theorem moduleInverseImageTensorOplaxMateFormula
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
    let φ₀ : RingedToposMorphism R B := { geometric := f, structureMap := 𝟙 _ }
    let G := moduleDirectImage φ₀
    let a := moduleInverseImageDirectImageAdjunction φ₀
    letI := moduleDirectImageLaxMonoidal R B φ₀
    letI : L.OplaxMonoidal := a.leftAdjointOplaxMonoidal
    Functor.OplaxMonoidal.δ L M N =
      (a.homEquiv (M ⊗ N) (L.obj M ⊗ L.obj N)).symm
        ((a.unit.app M ⊗ₘ a.unit.app N) ≫
          Functor.LaxMonoidal.μ G (L.obj M) (L.obj N)) := by
  intro B L φ₀ G a
  letI := moduleDirectImageLaxMonoidal R B φ₀
  letI : L.OplaxMonoidal := a.leftAdjointOplaxMonoidal
  rw [Adjunction.leftAdjointOplaxMonoidal_δ]

end CategoryTheory.Sheaf
