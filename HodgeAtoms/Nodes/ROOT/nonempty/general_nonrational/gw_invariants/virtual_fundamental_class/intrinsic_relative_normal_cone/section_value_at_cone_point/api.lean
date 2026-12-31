module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point

/-!
# Laws of the value of a section at a point of the relative spectrum of a symmetric algebra
-/

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- The value of a section at a point is the functional of the point at the pulled back section. -/
theorem conePointSectionValue_eq {U : Scheme.{u}} (N : QuasicoherentSheaf U) (T : Over U)
    (x : T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj N)))) (w : Γ(N.obj, ⊤)) :
    conePointSectionValue N T x w =
      (relativeSpecSymmetricAlgebraPullbackHomEquiv N T x).app ⊤ (T.hom.pullbackSections N.obj ⊤ w) := by
  rfl

/-- The pullback of a functional, on the pullback of a section, is the pullback of its value. -/
theorem pulledFunctional_pullbackSections {U Y Z : Scheme.{u}} (N : U.Modules) (h : Z ⟶ Y) (f : Y ⟶ U)
    (g : Z ⟶ U) (hw : h ≫ f = g) (ℓ : (Scheme.Modules.pullback f).obj N ⟶ 𝟙_ Y.Modules) (w : Γ(N, ⊤)) :
    ((Scheme.Modules.pullbackCongr hw.symm).hom.app N ≫ (Scheme.Modules.pullbackComp h f).inv.app N ≫
      (Scheme.Modules.pullback h).map ℓ ≫ (Scheme.Modules.pullbackObjUnitIso h).hom).app ⊤
        (g.pullbackSections N ⊤ w) =
      h.appTop (show Γ(Y, ⊤) from ℓ.app ⊤ (f.pullbackSections N ⊤ w)) := by
  subst hw
  have h₁ := Scheme.Hom.pullbackSections_comp f N ⊤ h w
  have h₂ := Scheme.Hom.pullbackSections_naturality h _ ⊤ ℓ (f.pullbackSections N ⊤ w)
  have h₃ := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε h ⊤
    (show Γ(Y, ⊤) from ℓ.app ⊤ (f.pullbackSections N ⊤ w))
  simp only [Scheme.Modules.sectionsFunctor_ε] at h₃
  have h₀ : (Scheme.Modules.pullbackCongr (rfl : h ≫ f = h ≫ f).symm).hom.app N = 𝟙 _ := by
    simp [Scheme.Modules.pullbackCongr]
  rw [h₀, Category.id_comp]
  refine (congrArg (fun a => (Scheme.Modules.pullbackObjUnitIso h).hom.app ⊤
    (((Scheme.Modules.pullback h).map ℓ).app ⊤ a)) h₁).trans ?_
  exact (congrArg (fun a => (Scheme.Modules.pullbackObjUnitIso h).hom.app ⊤ a) h₂).trans h₃

/-- The value of a section at a restricted point is the pullback of its value. -/
theorem conePointSectionValue_comp {U : Scheme.{u}} (N : QuasicoherentSheaf U) {T' T : Over U} (g : T' ⟶ T)
    (x : T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj N)))) (w : Γ(N.obj, ⊤)) :
    conePointSectionValue N T' (g ≫ x) w = g.left.appTop (conePointSectionValue N T x w) := by
  have h := pulledFunctional_pullbackSections N.obj g.left T.hom T'.hom (Over.w g)
    (relativeSpecSymmetricAlgebraPullbackHomEquiv N T x) w
  refine Eq.trans ?_ h
  rw [conePointSectionValue_eq, relativeSpecSymmetricAlgebraPullbackHomEquiv_comp]
  rfl

/-- The value of a section at the image of a point under a map of sheaves is the value of its image. -/
theorem conePointSectionValue_map {U : Scheme.{u}} {N' N : QuasicoherentSheaf U} (a : N' ⟶ N) (T : Over U)
    (x : T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj N)))) (w : Γ(N'.obj, ⊤)) :
    conePointSectionValue N' T (x ≫ (MorphismProperty.Over.forget _ _ U).map
      ((relativeSpec U).map ((symmetricAlgebra U).map a).op)) w =
      conePointSectionValue N T x (Scheme.Modules.Hom.app a.hom ⊤ w) := by
  rw [conePointSectionValue_eq, relativeSpecSymmetricAlgebraPullbackHomEquiv_comp_relativeSpec_map]
  exact congrArg (fun b => (relativeSpecSymmetricAlgebraPullbackHomEquiv N T x).app ⊤ b)
    (Scheme.Hom.pullbackSections_naturality T.hom _ ⊤ (show N'.obj ⟶ N.obj from a.hom) w)

end HodgeAtoms.Stack
