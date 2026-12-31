module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Data.Fintype.Order
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_section_formula_universe

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The section map associated to a composite pullback epimorphism is the
composite of the two section maps on nested affine charts. -/
@[blueprint "projective_bundle_map_comp_pullback_section_formula"]
theorem projectiveBundleMap_comp_pullback_section_formula
    {X Y Z : Scheme} (g : Z ⟶ Y) (f : Y ⟶ X)
    (E : X.Modules) (F : Y.Modules) (H : Z.Modules)
    [E.IsQuasicoherent] [F.IsQuasicoherent] [H.IsQuasicoherent]
    (φ : (Scheme.Modules.pullback f).obj E ⟶ F)
    (ψ : (Scheme.Modules.pullback g).obj F ⟶ H) :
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
              (U : X.Opens) s)) := by
  intro χ U V W hVU hWV hWU s
  have h := HodgeAtoms.projectiveBundleMap_comp_pullback_section_formula_universe
    g f E F H φ ψ U V W hVU hWV hWU s
  simp only [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply] at h
  exact h

end HodgeAtoms
