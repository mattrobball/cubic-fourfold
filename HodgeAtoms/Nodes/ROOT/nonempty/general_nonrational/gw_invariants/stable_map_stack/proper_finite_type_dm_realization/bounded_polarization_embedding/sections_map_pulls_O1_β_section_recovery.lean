module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The adjoint composite `c^* β ≫ counit` recovers a global section `v` from the pullback of
`β⁻¹ v`. -/
@[blueprint "sections_map_pulls_O1_β_section_recovery"]
theorem sectionsMapPullsO1_β_section_recovery {X Y : Scheme.{u}} (c : X ⟶ Y)
    (F : Y.Modules) [F.IsQuasicoherent] (L : InvertibleSheaf X)
    (β : F ≅ (Scheme.Modules.pushforward c).obj L.obj) (v : Γ(L.obj, ⊤)) :
    let ψ := (Scheme.Modules.pullback c).map β.hom ≫
      (Scheme.Modules.pullbackPushforwardAdjunction c).counit.app L.obj
    ψ.app ⊤ (c.pullbackSectionsLE F ⊤ ⊤ (by simp) (β.inv.app ⊤ v)) = v := by
  intro ψ
  have hh : (Scheme.Modules.pullbackPushforwardAdjunction c).homEquiv F L.obj ψ = β.hom :=
    (Adjunction.homEquiv_apply_eq _ _ _).2 (Adjunction.homEquiv_counit _ _ _ _).symm
  have key := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply c ψ ⊤
    (β.inv.app ⊤ v)
  refine Eq.trans (b := (((Scheme.Modules.pullbackPushforwardAdjunction c).homEquiv F L.obj
    ψ).app ⊤) (β.inv.app ⊤ v)) ?_ ?_
  · rw [Scheme.Hom.pullbackSectionsLE_top]
    exact key.symm
  · rw [hh]
    have h3 := congrArg (fun φ : (Scheme.Modules.pushforward c).obj L.obj ⟶ _ =>
      (Scheme.Modules.Hom.app φ ⊤) (show Γ((Scheme.Modules.pushforward c).obj L.obj, ⊤) from v))
      β.inv_hom_id
    simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
      ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h3
    exact h3

end HodgeAtoms
