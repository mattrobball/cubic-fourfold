module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Sites.Sheafification
public import TauCeti.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf

/-- In degree `0`, extending a `R`-linear map `unit R ⟶ M` by the `ℤ`-unit map gives a
bijection from module-sheaf maps to maps from the constant `ℤ`-sheaf to the forgotten module:
both sides identify with `M.sections`. -/
theorem constZUnitMap_bijective
    {C : Type v} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}]
    (R : Sheaf J RingCat.{v}) (M : SheafOfModules.{v} R) :
    Function.Bijective fun (f : SheafOfModules.unit R ⟶ M) =>
      ((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
        ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{v} ℤ)))
        ((SheafOfModules.toSheaf.{v} R).obj (SheafOfModules.unit R)) |>.symm
        { app := fun V => (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (1 : R.obj.obj V)
          naturality := by
            intro V W f
            ext z
            change z.down • (1 : R.obj.obj W) = (R.obj.map f) (z.down • (1 : R.obj.obj V))
            rw [map_zsmul, map_one] }) ≫ (SheafOfModules.toSheaf.{v} R).map f := by
  set U := SheafOfModules.toSheaf.{v} R with hU
  set c := (constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift.{v} ℤ))
  set ι : c ⟶ U.obj (SheafOfModules.unit R) :=
    (sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
      ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{v} ℤ)))
      (U.obj (SheafOfModules.unit R)) |>.symm
      { app := fun V => (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (1 : R.obj.obj V)
        naturality := by
          intro V W f
          ext z
          change z.down • (1 : R.obj.obj W) = (R.obj.map f) (z.down • (1 : R.obj.obj V))
          rw [map_zsmul, map_one] } with hι
  set ψ : (c ⟶ U.obj M) → (SheafOfModules.unit R ⟶ M) := fun g =>
    (SheafOfModules.unitHomEquiv M).symm (PresheafOfModules.sectionsMk
      (fun X => ConcreteCategory.hom (((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
          ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{v} ℤ)))
          (U.obj M) g) |>.app X) (ULift.up 1))
      (fun {X Y} h => by
        have hθ := by
          simpa only [Functor.const_obj_map, Category.id_comp] using
            (((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
              ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{v} ℤ)))
              (U.obj M)) g).naturality h
        have h2 := congrArg (fun k => k (ULift.up 1)) hθ
        simp only [CategoryTheory.comp_apply] at h2
        rw [show ConcreteCategory.hom (𝟙 (AddCommGrpCat.of (ULift.{v} ℤ))) (ULift.up 1) =
            ULift.up 1 from
          (AddCommGrpCat.uliftZMultiplesAddEquiv_apply_eq _).symm.trans
            AddCommGrpCat.uliftZMultiplesAddEquiv_id] at h2
        have h4 : ∀ z, ⇑(((sheafToPresheaf J AddCommGrpCat.{v}).obj (U.obj M)).map h) z = M.val.map h z := fun z => rfl
        rw [h4] at h2
        exact h2.symm)) with hψ
  show Function.Bijective fun (f : SheafOfModules.unit R ⟶ M) => ι ≫ U.map f
  have hτapp : ∀ X : Cᵒᵖ, ConcreteCategory.hom
      (((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
        ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{v} ℤ)))
        (U.obj (SheafOfModules.unit R)) ι).app X) (ULift.up 1) = (1 : R.obj.obj X) := by
    intro X
    rw [hι, Equiv.apply_symm_apply]
    exact AddCommGrpCat.uliftZMultiplesAddEquiv_symm_apply_one _
  have hleft : ∀ f : SheafOfModules.unit R ⟶ M, ψ (ι ≫ U.map f) = f := by
    intro f
    have hval : ∀ X : Cᵒᵖ,
        ConcreteCategory.hom (((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
          ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{v} ℤ)))
          (U.obj M) (ι ≫ U.map f)).app X) (ULift.up 1) =
          f.val.app X (1 : R.obj.obj X) := by
      intro X
      have h1 := Adjunction.homEquiv_naturality_right
        (sheafificationAdjunction J AddCommGrpCat.{v}) ι (U.map f)
      rw [h1, NatTrans.comp_app, CategoryTheory.comp_apply, hτapp X]
      rfl
    apply (SheafOfModules.unitHomEquiv M).injective
    show M.unitHomEquiv ((SheafOfModules.unitHomEquiv M).symm (PresheafOfModules.sectionsMk
      (fun X => ConcreteCategory.hom (((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
          ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{v} ℤ)))
          (U.obj M) (ι ≫ U.map f)) |>.app X) (ULift.up 1))
      (fun {X Y} h => by
        have hθ := by
          simpa only [Functor.const_obj_map, Category.id_comp] using
            (((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
              ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{v} ℤ)))
              (U.obj M)) (ι ≫ U.map f)).naturality h
        have h2 := congrArg (fun k => k (ULift.up 1)) hθ
        simp only [CategoryTheory.comp_apply] at h2
        rw [show ConcreteCategory.hom (𝟙 (AddCommGrpCat.of (ULift.{v} ℤ))) (ULift.up 1) =
            ULift.up 1 from
          (AddCommGrpCat.uliftZMultiplesAddEquiv_apply_eq _).symm.trans
            AddCommGrpCat.uliftZMultiplesAddEquiv_id] at h2
        have h4 : ∀ z, ⇑(((sheafToPresheaf J AddCommGrpCat.{v}).obj (U.obj M)).map h) z = M.val.map h z := fun z => rfl
        rw [h4] at h2
        exact h2.symm))) = M.unitHomEquiv f
    rw [Equiv.apply_symm_apply]
    apply PresheafOfModules.sections_ext
    intro X
    rw [SheafOfModules.unitHomEquiv_apply_coe]
    exact hval X
  constructor
  · intro x y h
    rw [← hleft x, ← hleft y]
    exact congrArg ψ h
  · intro g
    refine ⟨ψ g, ?_⟩
    apply (sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv _ _ |>.injective
    have h1 := Adjunction.homEquiv_naturality_right
      (sheafificationAdjunction J AddCommGrpCat.{v}) ι (U.map (ψ g))
    rw [h1]
    apply NatTrans.ext
    funext X
    apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
    rw [AddCommGrpCat.uliftZMultiplesAddEquiv_apply_eq,
      AddCommGrpCat.uliftZMultiplesAddEquiv_apply_eq]
    rw [NatTrans.comp_app, CategoryTheory.comp_apply, hτapp X]
    have h5 : ConcreteCategory.hom (((sheafToPresheaf J AddCommGrpCat.{v}).map
        (U.map (ψ g))).app X) (1 : R.obj.obj X) = (ψ g).val.app X (1 : R.obj.obj X) := rfl
    rw [h5]
    simp only [hψ]
    have h6 : ∀ (s' : M.val.sections) (X : Cᵒᵖ),
        ((SheafOfModules.unitHomEquiv M).symm s').val.app X (1 : R.obj.obj X) = s'.val X := by
      intro s' X
      rw [TauCeti.SheafOfModules.unitHomEquiv_symm_val_app s' X (1 : R.obj.obj X), one_smul]
    rw [h6]
    rfl

end HodgeAtoms.Stack
