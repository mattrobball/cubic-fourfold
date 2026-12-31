module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.graded_cone_algebra
public import TauCeti.AlgebraicGeometry.AffineSpace.Ring
public import Mathlib.CategoryTheory.Monoidal.Mod
public import TauCeti.AlgebraicGeometry.RelativeSpec.Graded

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped CommRingObj

namespace HodgeAtoms.Cones

universe u

set_option maxHeartbeats 1000000 in
/-- On any scheme, the relative spectrum of a graded cone algebra with its augmentation vertex
and the multiplication action of the relative affine line induced by the grading. -/
structure Cone (U : Scheme.{u}) (B : GradedConeAlgebra U) where
  /-- The vertex as an arrow over the base, from the identity of the base. -/
  vertex : Over.mk (𝟙 U) ⟶ ((MorphismProperty.Over.forget _ _ U).obj ((gradedRelativeSpec U).obj (op B.B)).fst)
  /-- Scaling over the base, with the unit and multiplication laws of the affine-line monoid. -/
  scaling : ModObj ((AffineSpace PUnit.{u + 1} U).asOver U)
    (((MorphismProperty.Over.forget _ _ U).obj ((gradedRelativeSpec U).obj (op B.B)).fst))
  /-- Scaling by zero factors through the vertex. -/
  scaling_zero :
    let C := ((MorphismProperty.Over.forget _ _ U).obj ((gradedRelativeSpec U).obj (op B.B)).fst)
    let zero : C ⟶ (AffineSpace PUnit.{u + 1} U).asOver U := 0
    (lift zero (𝟙 C)) ≫ scaling.smul =
      Over.homMk (((gradedRelativeSpec U).obj (op B.B)).fst.hom) (Category.comp_id _) ≫ vertex
  /-- On each affine chart, a scalar multiple pulls back a homogeneous section of degree
  `n` to its original pullback multiplied by the `n`th power of the scalar. -/
  scaling_homogeneous :
    let Q := GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B.B
    let A : CommMon U.Modules := Q.obj
    letI : A.X.IsQuasicoherent := Q.property
    ∀ (W : U.AffineZariskiSite) (T : Over U)
      (a : T ⟶ (AffineSpace PUnit.{u + 1} U).asOver U)
      (x : T.left ⟶ A.relativeSpecCover.X W)
      (hx : x ≫ A.relativeSpecCover.f W ≫ A.relativeSpecToBase = T.hom),
      let xOver : T ⟶ Over.mk A.relativeSpecToBase := Over.homMk (x ≫ A.relativeSpecCover.f W) <|
        (Category.assoc _ _ _).trans hx
      ∃ y : T.left ⟶ A.relativeSpecCover.X W,
        y ≫ A.relativeSpecCover.f W = (lift a xOver ≫ scaling.smul).left ∧
        ∀ (n : ℕ) (b : Γ(B.B.obj.X n, W.1)),
          let f := (Scheme.ΓSpecIso (CommRingCat.of Γ(A.X, W.1))).inv
            ((GradedQuasicoherentAlgebra.ιTotal B.B n).app W.1 b)
          y.appTop f = (AffineSpace.homAsOverEquiv T a PUnit.unit) ^ n * x.appTop f

end HodgeAtoms.Cones
