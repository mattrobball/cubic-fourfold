module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.unit_property.projection_abstract

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

/-- Abstract form of the chart-agreement equation: a pushforward equality for the
unit morphisms implies the corresponding pullback equality. -/
@[blueprint "pullback_map_comp_eq_of_pushforward_eq"]
theorem pullbackMapComp_eq_of_pushforwardEq
    {X Y : Scheme.{u}} (f : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (c : (Scheme.Modules.pullback f).obj M ⟶ N)
    (π : M ⟶ (Scheme.Modules.pushforward f).obj N)
    (hc : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N c = π)
    {g : 𝟙_ Y.Modules ⟶ M} {v : 𝟙_ X.Modules ⟶ N}
    (h : g ≫ π = SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
      (Scheme.Modules.pushforward f).map v) :
    (Scheme.Modules.pullback f).map g ≫ c =
      (Scheme.Modules.pullbackObjUnitIso f).hom ≫ v := by
  refine mapComp_eq_of_homEquiv_projection
    (Scheme.Modules.pullbackPushforwardAdjunction f) g c
    ((Scheme.Modules.pullbackObjUnitIso f).hom ≫ v) π hc ?_
  show g ≫ π = (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
    ((Scheme.Modules.pullbackObjUnitIso f).hom ≫ v)
  rw [Adjunction.homEquiv_naturality_right,
    Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom f]
  exact h

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
