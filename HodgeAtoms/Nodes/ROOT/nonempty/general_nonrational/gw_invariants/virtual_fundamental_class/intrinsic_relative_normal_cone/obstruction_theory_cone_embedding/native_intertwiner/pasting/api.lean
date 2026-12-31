module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe vc uc w

/-- Destructuring of the scalar multiplication comparison pasting predicate: it holds
exactly when product and iterated comparison isomorphisms exist satisfying the three
projection and cell equations. -/
theorem scalarMultiplicationComparisonPasting_exists {C : Type uc} [Category.{vc} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{w}}
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
    {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
    {L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P}
    {input inner product iterated : (totalStack P).CoGrothendieck}
    (compareInner : ScalarActionComparisonAt
      (Pseudofunctor.CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)))
      (Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)) input inner)
    (compareProduct : ScalarActionComparisonAt
      (Pseudofunctor.CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)))
      (Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)) input product)
    (compareIterated : ScalarActionComparisonAt
      (Pseudofunctor.CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)))
      (Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)) inner iterated)
    (sourceCell : product ⟶ iterated)
    {r : R.obj (op compareInner.point.base)}
    (native : ScalarMultiplicationAt L compareInner.point r)
    (h : scalarMultiplicationComparisonPasting compareInner compareProduct compareIterated
      sourceCell native) :
    ∃ (v : compareProduct.point ≅ native.product)
      (u : compareIterated.point ≅ native.iterated),
      (Pseudofunctor.CoGrothendieck.map
          (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X)
            (totalStackProj P))).map v.hom =
        compareProduct.projection.inv ≫ compareInner.projection.hom ≫
          eqToHom native.productProjection ∧
      (Pseudofunctor.CoGrothendieck.map
          (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X)
            (totalStackProj P))).map u.hom =
        compareIterated.projection.inv ≫ compareInner.action.hom ≫
          eqToHom native.iteratedProjection ∧
      sourceCell ≫ compareIterated.action.hom ≫
          (Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)).map u.hom =
        compareProduct.action.hom ≫
          (Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)).map v.hom ≫ native.cell :=
  h

end HodgeAtoms.Stack
