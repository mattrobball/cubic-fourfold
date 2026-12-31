module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Local transitivity of the section maps implies transitivity of the glued
projective-bundle morphisms. -/
@[blueprint "projective_bundle_map_comp_pullback_chartwise"]
theorem projectiveBundleMap_comp_pullback_chartwise
    {X Y Z : Scheme} (g : Z ⟶ Y) (f : Y ⟶ X)
    (E : X.Modules) (F : Y.Modules) (H : Z.Modules)
    [E.IsQuasicoherent] [F.IsQuasicoherent] [H.IsQuasicoherent]
    (φ : (Scheme.Modules.pullback f).obj E ⟶ F)
    (ψ : (Scheme.Modules.pullback g).obj F ⟶ H)
    [Epi φ] [Epi ψ]
    [Epi ((Scheme.Modules.pullbackComp g f).inv.app E ≫
      (Scheme.Modules.pullback g).map φ ≫ ψ)]
    (hsections :
      let χ : (Scheme.Modules.pullback (g ≫ f)).obj E ⟶ H :=
        (Scheme.Modules.pullbackComp g f).inv.app E ≫
          (Scheme.Modules.pullback g).map φ ≫ ψ
      ∀ (U : X.affineOpens) (V : Y.affineOpens) (W : Z.affineOpens)
        (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens))
        (hWV : (W : Z.Opens) ≤ g ⁻¹ᵁ (V : Y.Opens))
        (hWU : (W : Z.Opens) ≤ (g ≫ f) ⁻¹ᵁ (U : X.Opens))
        (s : Γ(E, (U : X.Opens))),
        (ψ.app (W : Z.Opens))
            (((Scheme.Modules.pullback g).obj F).presheaf.map (homOfLE hWV).op
              (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app
                (V : Y.Opens)
                ((φ.app (V : Y.Opens))
                  (((Scheme.Modules.pullback f).obj E).presheaf.map (homOfLE hVU).op
                    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app
                      (U : X.Opens) s))))) =
          (χ.app (W : Z.Opens))
            (((Scheme.Modules.pullback (g ≫ f)).obj E).presheaf.map (homOfLE hWU).op
              (((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)).unit.app E).app
                (U : X.Opens) s))) :
    Scheme.Modules.projectiveBundleMap g F H ψ ≫
        Scheme.Modules.projectiveBundleMap f E F φ =
      Scheme.Modules.projectiveBundleMap (g ≫ f) E H
        ((Scheme.Modules.pullbackComp g f).inv.app E ≫
          (Scheme.Modules.pullback g).map φ ≫ ψ) :=
  projectiveBundleMap_comp_pullback_universe g f E F H φ ψ

end HodgeAtoms
