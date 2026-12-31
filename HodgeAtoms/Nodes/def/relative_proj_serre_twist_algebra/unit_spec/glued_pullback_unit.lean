module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Gluing
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.unit_property.pullback_unit_of_pushforward

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

/-- Gluing a compatible family of unit maps: the lift to the glued module pulls back
on each diagram object to the corresponding unit map, composed with the inverse
transpose of the gluing projection. -/
theorem gluedPullbackLift_unit_eq
    {J : Type u} [SmallCategory J] {F : J ⥤ Scheme.{u}} (D : TauCeti.ModulesGlueData F)
    [∀ {i j : J} (a : i ⟶ j), IsOpenImmersion (F.map a)]
    [(F ⋙ Scheme.forget).IsLocallyDirected] [Quiver.IsThin J]
    (v : ∀ j, 𝟙_ (F.obj j).Modules ⟶ D.obj j)
    (hv : ∀ {i j : J} (a : i ⟶ j),
      (SheafOfModules.unitToPushforwardObjUnit (colimit.ι F j).toRingCatSheafHom ≫
        (Scheme.Modules.pushforward (colimit.ι F j)).map (v j)) ≫ D.transition a =
        SheafOfModules.unitToPushforwardObjUnit (colimit.ι F i).toRingCatSheafHom ≫
          (Scheme.Modules.pushforward (colimit.ι F i)).map (v i)) :
    ∃ g : 𝟙_ (colimit F).Modules ⟶ D.glued, ∀ j,
      (Scheme.Modules.pullback (colimit.ι F j)).map g ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction (colimit.ι F j)).homEquiv
          D.glued (D.obj j)).symm (D.π j) =
        (Scheme.Modules.pullbackObjUnitIso (colimit.ι F j)).hom ≫ v j := by
  let p : ∀ j, 𝟙_ (colimit F).Modules ⟶
      (Scheme.Modules.pushforward (colimit.ι F j)).obj (D.obj j) :=
    fun j => SheafOfModules.unitToPushforwardObjUnit (colimit.ι F j).toRingCatSheafHom ≫
      (Scheme.Modules.pushforward (colimit.ι F j)).map (v j)
  have hp : ∀ {i j : J} (a : i ⟶ j), p j ≫ D.transition a = p i := hv
  refine ⟨D.lift p hp, fun j => ?_⟩
  exact pullbackMapComp_eq_of_pushforwardEq (colimit.ι F j)
    (((Scheme.Modules.pullbackPushforwardAdjunction (colimit.ι F j)).homEquiv
      D.glued (D.obj j)).symm (D.π j))
    (D.π j)
    (Equiv.apply_symm_apply _ _)
    (D.lift_π p hp j)

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
