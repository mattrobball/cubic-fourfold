module

public meta import HodgeAtoms.Blueprint.Attr

public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace HodgeAtoms

universe u

/-- For any scheme `X` and `X`-modules `F`, `L`, `Q`: after the underlying tensor map, a module
morphism `F ⊗ L ⟶ Q` acts on a pure tensor of sections through the section tensor map
`tmulRight`. -/
@[blueprint "twist_square_forget_tensor_map"]
theorem forgetTensorMap_comp_apply_tmulRight
    {X : Scheme.{u}} {F L : X.Modules}
    (U : X.Opensᵒᵖ)
    (s : ↥(PresheafOfModulesOfCommRing.obj
      ((SheafOfModules.forget
        (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)).obj F) U))
    (t : ↥(PresheafOfModulesOfCommRing.obj
      ((SheafOfModules.forget
        (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)).obj L) U)) :
    ∀ {Q : X.Modules} (p : F ⊗ L ⟶ Q),
    (ModuleCat.Hom.hom
      (((Functor.LaxMonoidal.μ
        (SheafOfModules.forget
          (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))
        F L).app U) ≫
        ((SheafOfModules.forget
          (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)).map p).app U))
        (s ⊗ₜ t) =
      Scheme.Modules.Hom.app p U.unop (Scheme.Modules.tmulRight (X := X)
        (F := F) (L := L) (U := U.unop) t s) := by
  intro Q p
  exact (ModuleCat.comp_apply _ _ _).trans
    (congrArg (fun y => Scheme.Modules.Hom.app p U.unop y)
      (Scheme.Modules.tmulRight_apply F t s).symm)

end HodgeAtoms
