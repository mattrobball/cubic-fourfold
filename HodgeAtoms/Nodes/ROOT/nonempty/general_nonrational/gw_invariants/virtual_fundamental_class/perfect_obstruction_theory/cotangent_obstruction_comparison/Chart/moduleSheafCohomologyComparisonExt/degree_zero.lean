module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Chart.moduleSheafCohomologyComparisonExt.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Chart.constZUnitMap_bijective

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf

/-- In degree zero the Ext form of the module-sheaf cohomology comparison is bijective, by the
degree-zero identification of module maps with maps out of the constant integer sheaf. -/
theorem moduleSheafCohomologyComparison_ext_bijective_zero
    {C : Type v} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}] (R : Sheaf J RingCat.{v})
    [HasDerivedCategory.{w} (SheafOfModules.{v} R)]
    [HasExt.{w} (SheafOfModules.{v} R)]
    [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
    (M : SheafOfModules.{v} R) :
    Function.Bijective fun x : Abelian.Ext.{w} (SheafOfModules.unit R) M 0 =>
      (Abelian.Ext.mk₀
        (((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
          ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{v} ℤ)))
          ((SheafOfModules.toSheaf.{v} R).obj (SheafOfModules.unit R))).symm
          { app := fun V => (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (1 : R.obj.obj V)
            naturality := by
              intro V W f
              ext z
              change z.down • (1 : R.obj.obj W) = (R.obj.map f) (z.down • (1 : R.obj.obj V))
              rw [map_zsmul, map_one] })).comp
        (x.mapExactFunctor (SheafOfModules.toSheaf.{v} R)) (zero_add 0) := by
  let iota : (constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift.{v} ℤ)) ⟶
      (SheafOfModules.toSheaf.{v} R).obj (SheafOfModules.unit R) :=
    ((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
      ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{v} ℤ)))
      ((SheafOfModules.toSheaf.{v} R).obj (SheafOfModules.unit R))).symm
      { app := fun V => (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (1 : R.obj.obj V)
        naturality := by
          intro V W f
          ext z
          change z.down • (1 : R.obj.obj W) = (R.obj.map f) (z.down • (1 : R.obj.obj V))
          rw [map_zsmul, map_one] }
  change Function.Bijective fun x : Abelian.Ext.{w} (SheafOfModules.unit R) M 0 =>
    (Abelian.Ext.mk₀ iota).comp
      (x.mapExactFunctor (SheafOfModules.toSheaf.{v} R)) (zero_add 0)
  let U := SheafOfModules.toSheaf.{v} R
  let Z : AddCommGrpCat.{v} := AddCommGrpCat.of (ULift.{v} ℤ)
  let e1 : Abelian.Ext.{w} (SheafOfModules.unit R) M 0 ≃ (SheafOfModules.unit R ⟶ M) :=
    Abelian.Ext.homEquiv₀
  let e2 : Abelian.Ext.{v} ((constantSheaf J AddCommGrpCat.{v}).obj Z) (U.obj M) 0 ≃
      (((constantSheaf J AddCommGrpCat.{v}).obj Z) ⟶ U.obj M) :=
    Abelian.Ext.homEquiv₀
  have hf : Function.Bijective (fun f : SheafOfModules.unit R ⟶ M =>
      iota ≫ U.map f) := by
    simpa only [iota] using constZUnitMap_bijective (J := J) R M
  have key : ∀ x : Abelian.Ext.{w} (SheafOfModules.unit R) M 0,
      e2 ((Abelian.Ext.mk₀ iota).comp
        (x.mapExactFunctor U) (zero_add 0)) =
        iota ≫ U.map (e1 x) := by
    intro x
    have hx : x = Abelian.Ext.mk₀ (e1 x) := by
      dsimp only [e1]
      exact (Abelian.Ext.mk₀_homEquiv₀_apply x).symm
    conv_lhs => rw [hx]
    have hmk : ∀ a : (constantSheaf J AddCommGrpCat.{v}).obj Z ⟶ U.obj M,
        e2 (Abelian.Ext.mk₀ a) = a := by
      intro a
      dsimp only [e2]
      have h := Abelian.Ext.homEquiv₀_symm_apply
        (X := (constantSheaf J AddCommGrpCat.{v}).obj Z) (Y := U.obj M) a
      rw [← h]
      exact Equiv.apply_symm_apply _ _
    rw [Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mk₀_comp_mk₀]
    exact hmk (iota ≫ U.map (e1 x))
  have hfun : (fun x : Abelian.Ext.{w} (SheafOfModules.unit R) M 0 =>
      (Abelian.Ext.mk₀ iota).comp
        (x.mapExactFunctor U) (zero_add 0)) =
      e2.symm ∘ (fun f : SheafOfModules.unit R ⟶ M =>
        iota ≫ U.map f) ∘ e1 := by
    funext x
    apply e2.injective
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact key x
  rw [hfun]
  exact e2.symm.bijective.comp (hf.comp e1.bijective)

end HodgeAtoms.Stack
