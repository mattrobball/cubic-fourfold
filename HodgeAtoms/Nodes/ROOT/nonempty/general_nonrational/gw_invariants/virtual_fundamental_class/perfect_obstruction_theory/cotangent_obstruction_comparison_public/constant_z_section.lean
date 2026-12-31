module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
public import TauCeti.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.AB

public section

open CategoryTheory MonoidalCategory

universe w

namespace HodgeAtoms.Stack

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- The constant integer sheaf represents global sections of abelian sheaves,
by evaluation at one on the presheaf side of sheafification. -/
@[blueprint "HodgeAtoms.Stack.constantZSectionEquiv_exists"]
theorem constantZSectionEquiv_exists
    {C : Type w} [Category.{w} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{w}] :
    let P := (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ))
    let Z := (constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ))
    let U := sheafCompose J (forget AddCommGrpCat.{w})
    ∃ e : ∀ M : Sheaf J AddCommGrpCat.{w}, (Z ⟶ M) ≃ (𝟙_ (Sheaf J (Type w)) ⟶ U.obj M),
      ∀ M (a : Z ⟶ M) (V : Cᵒᵖ), (e M a).hom.app V PUnit.unit =
        (((sheafificationAdjunction J AddCommGrpCat.{w}).homEquiv P M a).app V) (ULift.up 1) := by
  intro P Z U
  let E (M : Sheaf J AddCommGrpCat.{w}) :
      (P ⟶ M.obj) ≃ (𝟙_ (Sheaf J (Type w)) ⟶ U.obj M) :=
    { toFun := fun a => ObjectProperty.homMk {
        app V := ↾(fun _ => a.app V (ULift.up 1) : PUnit → M.obj.obj V)
        naturality V W f := by
          ext x
          have h := a.naturality f
          change 𝟙 _ ≫ a.app W = a.app V ≫ M.obj.map f at h
          rw [Category.id_comp] at h
          exact congrArg (fun m => m (ULift.up 1)) h }
      invFun := fun s => {
        app V := (AddCommGrpCat.uliftZMultiplesAddEquiv (M.obj.obj V)).symm
          (s.hom.app V PUnit.unit)
        naturality V W f := by
          rw [show P.map f = 𝟙 _ from rfl, Category.id_comp]
          apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
          rw [AddCommGrpCat.uliftZMultiplesAddEquiv_comp, AddEquiv.apply_symm_apply,
            AddEquiv.apply_symm_apply]
          exact congrArg (fun m => m PUnit.unit) (s.hom.naturality f) }
      left_inv := by
        intro a
        apply NatTrans.ext
        funext V
        exact (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm_apply_apply (a.app V)
      right_inv := by
        intro s
        ext V x
        exact AddCommGrpCat.uliftZMultiplesAddEquiv_symm_apply_one
          (G := M.obj.obj V) (s.hom.app V PUnit.unit) }
  exact ⟨fun M => ((sheafificationAdjunction J AddCommGrpCat.{w}).homEquiv P M).trans
    (E M), fun _ _ _ => rfl⟩

end HodgeAtoms.Stack
