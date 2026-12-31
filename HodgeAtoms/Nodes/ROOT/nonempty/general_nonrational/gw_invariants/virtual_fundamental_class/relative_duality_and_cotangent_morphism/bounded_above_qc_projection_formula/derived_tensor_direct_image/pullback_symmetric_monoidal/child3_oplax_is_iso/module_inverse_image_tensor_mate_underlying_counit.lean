module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_geometric_adjunction
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- The underlying sheaf map of a module-adjunction transpose is the geometric inverse image
of the transposed map followed by the geometric counit. -/
@[blueprint "module_inverse_image_tensor_mate_underlying_counit"]
theorem moduleInverseImageTensorMateUnderlyingCounit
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
    let V := SheafOfModules.toSheaf (ringCatSheaf B) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})
    let φ₀ : RingedToposMorphism R B := { geometric := f, structureMap := 𝟙 _ }
    let G := moduleDirectImage φ₀
    let a := moduleInverseImageDirectImageAdjunction φ₀
    ∀ (k : M ⊗ N ⟶ G.obj (L.obj M ⊗ L.obj N)),
      V.map ((a.homEquiv (M ⊗ N) (L.obj M ⊗ L.obj N)).symm k) =
        f.L.map ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{w})).map k) ≫
          f.adj.counit.app (V.obj (L.obj M ⊗ L.obj N)) := by
  intro B L V φ₀ G a k
  rw [Adjunction.homEquiv_counit]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  rfl

end CategoryTheory.Sheaf
