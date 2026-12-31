module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Transported pullback of a regular function is the `appLE` ring map. -/
@[blueprint "pullback_obj_unit_iso_pullback_sections_le"]
theorem pullbackObjUnitIso_pullbackSectionsLE {Z X : Scheme.{u}} (f : Z ⟶ X)
    (U : X.Opens) (W : Z.Opens) (hW : W ≤ f ⁻¹ᵁ U) (s : Γ(𝟙_ X.Modules, U)) :
    (Scheme.Modules.pullbackObjUnitIso f).hom.app W
      (f.pullbackSectionsLE (𝟙_ X.Modules) U W hW s) = f.appLE U W hW s := by
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  have hn := PresheafOfModules.naturality_apply (Scheme.Modules.pullbackObjUnitIso f).hom.val
    (homOfLE hW).op (f.pullbackSections (𝟙_ X.Modules) U s)
  erw [hn]
  have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε f U s
  simp only [Scheme.Modules.sectionsFunctor_ε] at hε
  erw [hε]
  rfl

end HodgeAtoms
