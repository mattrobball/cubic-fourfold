module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Reflexive.DualMap
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Curry
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

/-- The pullback-unit comparison sends a pulled-back unit section to the structure map. -/
theorem pullbackObjUnitIso_hom_app_pullbackSections {X Y : Scheme.{u}} (g : Y ⟶ X)
    (U : X.Opens) (r : Γ(X, U)) :
    (Scheme.Modules.pullbackObjUnitIso g).hom.app (g ⁻¹ᵁ U)
      (Scheme.Hom.pullbackSections g (𝟙_ X.Modules) U r) = (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom r := by
  have h := pullbackObjUnitIso_pullbackSectionsLE (f := g) (U := U) (W := g ⁻¹ᵁ U) le_rfl r
  rw [@Scheme.Hom.pullbackSectionsLE_self _ _ g (𝟙_ X.Modules) U r] at h
  exact h

/-- Naturality of `pullbackSections` in the coefficient morphism. -/
theorem pullbackSections_map_apply {X Y : Scheme.{u}} (g : Y ⟶ X) {M N : X.Modules}
    (φ : M ⟶ N) (U : X.Opens) (s : Γ(M, U)) :
    ((Scheme.Modules.pullback g).map φ).app (g ⁻¹ᵁ U) (Scheme.Hom.pullbackSections g M U s) =
      Scheme.Hom.pullbackSections g N U (Scheme.Modules.Hom.app φ U s) :=
  Scheme.Hom.pullbackSections_naturality g M U φ s

/-- Pulling back a restricted section is the restriction of the pulled-back section. -/
theorem pullbackSections_restrict_apply {X Y : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules)
    {U V : X.Opens} (h : V ≤ U) (s : Γ(M, U)) :
    Scheme.Hom.pullbackSections g M V (M.presheaf.map (homOfLE h).op s) =
      ((Scheme.Modules.pullback g).obj M).presheaf.map
        (homOfLE ((TopologicalSpace.Opens.map g.base).map (homOfLE h)).le).op
        (Scheme.Hom.pullbackSections g M U s) :=
  (Scheme.Hom.pullbackSections_restrict g M U (homOfLE h) s).symm

/-- `pullbackSectionsLE` for `le_rfl` is `pullbackSections`. -/
theorem pullbackSectionsLE_self_apply {X Y : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules)
    (U : X.Opens) (s : Γ(M, U)) :
    g.pullbackSectionsLE M U (g ⁻¹ᵁ U) le_rfl s = Scheme.Hom.pullbackSections g M U s :=
  Scheme.Hom.pullbackSectionsLE_self g M U s

end HodgeAtoms
