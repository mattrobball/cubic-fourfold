module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPointModel

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack.CotangentLocal

universe schemeLevel sheafLevel u

universe v

set_option backward.isDefEq.respectTransparency false in
theorem normalPointUnit {U : Scheme.{schemeLevel}} {A C : Over U}
    [GrpObj A] [ModObj A C]
    {δ : A ⟶ C} {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel}} {d : B₀ ⟶ B₁}
    {K : Type*} [Category* K] {tests : D ⥤ Over U}
    {geom : K ⥤ (quotientSlice A C).CoGrothendieck}
    {picard : K ⥤ (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    (P : NormalQuotientPointModel δ d tests geom picard) (z w : K)
    (unit : (geom.obj z).fiber.E ⟶ (geom.obj w).fiber.E)
    (f : (picard.obj z).base ⟶ (picard.obj w).base)
    (hf : (geom.obj z).fiber.π ≫ P.base.hom.app z ≫ tests.map f =
      unit ≫ (geom.obj w).fiber.π ≫ P.base.hom.app w) :
    ∃ a : (picard.obj z).fiber.torsor.sheaf.obj ⟶
        (Over.map f).op ⋙ (picard.obj w).fiber.torsor.sheaf.obj,
      ∀ (W : Over (picard.obj z).base)
        (e : (Over.post tests ⋙ Over.map (P.base.inv.app z)).obj W ⟶
          Over.mk (geom.obj z).fiber.π),
        let W' := (Over.map f).obj W
        ∃ e' : (Over.post tests ⋙ Over.map (P.base.inv.app w)).obj W' ⟶
            Over.mk (geom.obj w).fiber.π,
          e'.left = e.left ≫ unit ∧
          (P.sections w).hom.app (op W') (ULift.up e') =
            a.app (op W) ((P.sections z).hom.app (op W) (ULift.up e)) := by
  let liftTest (x : K) := Over.post tests ⋙ Over.map (P.base.inv.app x)
  let push (W : Over (picard.obj z).base)
      (e : (liftTest z).obj W ⟶ Over.mk (geom.obj z).fiber.π) :
      (liftTest w).obj ((Over.map f).obj W) ⟶ Over.mk (geom.obj w).fiber.π :=
    Over.homMk (e.left ≫ unit) (by
      have he : e.left ≫ (geom.obj z).fiber.π =
          tests.map W.hom ≫ P.base.inv.app z := Over.w e
      change (e.left ≫ unit) ≫ (geom.obj w).fiber.π =
        tests.map (W.hom ≫ f) ≫ P.base.inv.app w
      refine (cancel_mono (P.base.hom.app w)).1 ?_
      erw [Category.assoc, Category.assoc,
        ← hf, ← Category.assoc, he, Functor.map_comp]
      simp
      erw [Category.comp_id])
  let F (x : K) := (liftTest x).op ⋙ yoneda.obj (Over.mk (geom.obj x).fiber.π) ⋙
    uliftFunctor.{max schemeLevel sheafLevel, schemeLevel}
  let b : F z ⟶ (Over.map f).op ⋙ F w :=
    { app := fun W => ↾fun e => ULift.up (push W.unop e.down)
      naturality := by
        intro W V i
        ext e
        apply ULift.ext
        apply Over.OverMorphism.ext
        change (((liftTest z).map i.unop ≫ e.down).left ≫ unit) =
          ((liftTest w).map ((Over.map f).map i.unop) ≫ push W.unop e.down).left
        exact Category.assoc _ _ _ }
  refine ⟨(P.sections z).inv ≫ b ≫ Functor.whiskerLeft (Over.map f).op
    (P.sections w).hom, fun W e => ⟨push W e, rfl, ?_⟩⟩
  have hi := congrArg (fun k : F z ⟶ F z => k.app (op W) (ULift.up e))
    (P.sections z).hom_inv_id
  exact congrArg (fun t : (F z).obj (op W) => (P.sections w).hom.app (op ((Over.map f).obj W))
    (b.app (op W) t)) hi.symm

end HodgeAtoms.Stack.CotangentLocal
