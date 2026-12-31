module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_space
import HodgeAtoms.Nodes.«def».chow.deformation_space.rigidity
import HodgeAtoms.Nodes.«def».chow.deformation_space.local_comparison

public section
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Maps between scheme deformations agreeing on the underlying base and preserving
the parameter over a common scheme coincide. -/
theorem bivariantDeformationRigid {X Y B : Scheme.{0}} (I : X.IdealSheafData)
    (J : Y.IdealSheafData) (x : X ⟶ B) (y : Y ⟶ B) :
    let D := Scheme.IdealSheafData.deformationSpace I
    let E := Scheme.IdealSheafData.deformationSpace J
    ∀ (f g : D.left ⟶ E.left),
      f ≫ E.hom ≫ (𝔸(PUnit.{1}; Y) ↘ Y) = g ≫ E.hom ≫ (𝔸(PUnit.{1}; Y) ↘ Y) →
      f ≫ E.hom ≫ AffineSpace.map PUnit.{1} y = D.hom ≫ AffineSpace.map PUnit.{1} x →
      g ≫ E.hom ≫ AffineSpace.map PUnit.{1} y = D.hom ≫ AffineSpace.map PUnit.{1} x → f = g := by
  intro D E f g hb hf hg
  have he (u : D.left ⟶ E.left)
      (h : u ≫ E.hom ≫ AffineSpace.map PUnit.{1} y = D.hom ≫ AffineSpace.map PUnit.{1} x)
      (i : PUnit.{1}) :
      (u ≫ E.hom).appTop (AffineSpace.coord Y i) = D.hom.appTop (AffineSpace.coord X i) := by
    rw [← AffineSpace.map_appTop_coord y, ← AffineSpace.map_appTop_coord x,
      ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← Scheme.Hom.comp_appTop, Category.assoc, h]
  apply Scheme.IdealSheafData.deformationSpace_hom_ext J
  · apply AffineSpace.hom_ext
    · simpa only [Category.assoc] using hb
    · exact fun i => (he f hf i).trans (he g hg i).symm
  · intro z
    rw [he f hf]
    exact Scheme.IdealSheafData.isSMulRegular_deformationSpace_parameter I z

end HodgeAtoms.Stack
