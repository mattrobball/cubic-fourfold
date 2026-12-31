module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite

namespace HodgeAtoms.Stack

universe u

/-- Sections of the internal Hom sheaf are separated by their restrictions to all objects over
the base, evaluated at the identity object of each slice and on all sections of the source. -/
theorem ihomSection_ext_of_restrictions
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}}
    (M N : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))
    {U : C} {s t : ((ihom M).obj N).val.obj (op U)}
    (h : ∀ (V : C) (g : V ⟶ U) (x : M.val.obj (op V)),
      ((SheafOfModules.ihomObjEquiv (R := R) M N V
          (((ihom M).obj N).val.map g.op s)).val.app (op (Over.mk (𝟙 V)))) x =
      ((SheafOfModules.ihomObjEquiv (R := R) M N V
          (((ihom M).obj N).val.map g.op t)).val.app (op (Over.mk (𝟙 V)))) x) :
    s = t := by
  apply (SheafOfModules.ihomObjEquiv (R := R) M N U).injective
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hW := h W.unop.left W.unop.hom x
  rw [SheafOfModules.ihomObjEquiv_map_app (R := R) M N s W.unop.hom
      (𝟙 W.unop.left) x,
    SheafOfModules.ihomObjEquiv_map_app (R := R) M N t W.unop.hom
      (𝟙 W.unop.left) x,
    Category.id_comp] at hW
  exact hW

end HodgeAtoms.Stack
