module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientCarrierMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Discrete.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe schemeLevel sheafLevel u



/-- The quotient comparison over the test site. Its torsor sheaf is the sheaf
of sections of the geometric torsor, using the two specified point-sheaf models. -/
structure NormalQuotientPointModel {U : Scheme.{schemeLevel}} {A C : Over U}
    [GrpObj A] [ModObj A C]
    (δ : A ⟶ C) {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel}} (d : B₀ ⟶ B₁)
    {K : Type*} [Category* K] (tests : D ⥤ Over U)
    (geometry : K ⥤ (quotientSlice A C).CoGrothendieck)
    (picard : K ⥤ (abelianQuotientStack J B₀ B₁ d).CoGrothendieck) where
  base : geometry ⋙ Pseudofunctor.CoGrothendieck.forget (quotientSlice A C) ≅
    picard ⋙ Pseudofunctor.CoGrothendieck.forget (abelianQuotientStack J B₀ B₁ d) ⋙ tests
  groupPoints : tests.op ⋙ yoneda.obj A ⋙ uliftFunctor.{max schemeLevel sheafLevel, schemeLevel} ≅ B₀.obj ⋙ forget AddCommGrpCat
  conePoints : tests.op ⋙ yoneda.obj C ⋙ uliftFunctor.{max schemeLevel sheafLevel, schemeLevel} ≅ B₁.obj ⋙ forget AddCommGrpCat
  differential : ∀ (V : D) (v : tests.obj V ⟶ A),
    d.hom.app (op V) (groupPoints.hom.app (op V) (ULift.up v)) =
      conePoints.hom.app (op V) (ULift.up (v ≫ δ))
  sections : ∀ z, let x := geometry.obj z; let y := picard.obj z
    (Over.post tests ⋙ Over.map (base.inv.app z)).op ⋙
      yoneda.obj (Over.mk x.fiber.π) ⋙ uliftFunctor.{max schemeLevel sheafLevel, schemeLevel} ≅ y.fiber.torsor.sheaf.obj
  overCone : ∀ z, let x := geometry.obj z; let y := picard.obj z
    ∀ (W : Over y.base) (e : (Over.post tests ⋙ Over.map (base.inv.app z)).obj W ⟶ Over.mk x.fiber.π),
      y.fiber.toB W ((sections z).hom.app (op W) (ULift.up e)) =
        conePoints.hom.app (op W.left) (ULift.up (e.left ≫ x.fiber.eps))
  equivariant : ∀ z, let x := geometry.obj z; let y := picard.obj z
    letI := x.fiber.act
    let liftTest := Over.post tests ⋙ Over.map (base.inv.app z)
    ∀ (W : Over y.base) (v : tests.obj W.left ⟶ A)
        (e : liftTest.obj W ⟶ Over.mk x.fiber.π),
      let act := @SMul.smul _ _ (y.fiber.torsor.mulAction (op W)).toSMul
      ∃ ve : liftTest.obj W ⟶ Over.mk x.fiber.π,
        ve.left = CartesianMonoidalCategory.lift v e.left ≫ γ[A, x.fiber.E] ∧
        (sections z).hom.app (op W) (ULift.up ve) =
          act (abelianSheafToGrpSheafObjEquiv (B₀.over y.base) (op W)
            (Multiplicative.ofAdd (groupPoints.hom.app (op W.left) (ULift.up v))))
              ((sections z).hom.app (op W) (ULift.up e))
  naturality : ∀ {z w} (f : z ⟶ w),
    let x := geometry.obj z; let x' := geometry.obj w
    let y := picard.obj z
    let liftTest := Over.post tests ⋙ Over.map (base.inv.app z)
    let liftTest' := Over.post tests ⋙ Over.map (base.inv.app w)
    ∀ (W : Over y.base) (e : liftTest.obj W ⟶ Over.mk x.fiber.π),
      let W' := (Over.map (picard.map f).base).obj W
      ∃ e' : liftTest'.obj W' ⟶ Over.mk x'.fiber.π,
        e'.left = e.left ≫ normalQuotientCarrierMap (geometry.map f) ∧
        (sections w).hom.app (op W') (ULift.up e') =
          (picard.map f).fiber.toIso.hom.hom.hom.app (op W)
            ((sections z).hom.app (op W) (ULift.up e))




universe v












end HodgeAtoms.Stack

