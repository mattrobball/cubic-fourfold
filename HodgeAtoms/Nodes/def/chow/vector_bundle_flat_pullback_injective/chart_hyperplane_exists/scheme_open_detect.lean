module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.HomComplexVanishingDifferential

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A scheme-module morphism is zero if all of its restrictions to open subschemes
are zero on global sections. -/
theorem schemeModule_hom_eq_zero_of_open_pullback_top
    {T : Scheme.{u}} {A B : T.Modules} (φ : A ⟶ B)
    (h : ∀ U : T.Opens, ((Scheme.Modules.pullback U.ι).map φ).app ⊤ = 0) : φ = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  ext s
  rw [Stacks.SheafOfModules.zero_val_app_apply U s]
  change φ.app U.unop s = 0
  have hinj := (Scheme.Modules.bijective_pullbackSectionsLE_ι B U.unop ⊤ rfl).1
  apply hinj
  have hn := (Scheme.Opens.ι U.unop).pullbackSectionsLE_naturality A U.unop ⊤
    (by simp) φ s
  rw [h U.unop] at hn
  change (0 : Γ((Scheme.Modules.pullback (Scheme.Opens.ι U.unop)).obj B, ⊤)) = _ at hn
  rw [map_zero]
  exact hn.symm

end HodgeAtoms.Stack
