module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- The section map associated to a composite pullback epimorphism is the
composite of the two section maps on nested affine charts, at the universe
of the schemes. -/
@[blueprint "projective_bundle_map_comp_pullback_section_formula_universe"]
theorem projectiveBundleMap_comp_pullback_section_formula_universe
    {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X)
    (E : X.Modules) (F : Y.Modules) (H : Z.Modules)
    [E.IsQuasicoherent] [F.IsQuasicoherent] [H.IsQuasicoherent]
    (φ : (Scheme.Modules.pullback f).obj E ⟶ F)
    (ψ : (Scheme.Modules.pullback g).obj F ⟶ H) :
    ∀ (U : X.affineOpens) (V : Y.affineOpens) (W : Z.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens))
      (hWV : (W : Z.Opens) ≤ g ⁻¹ᵁ (V : Y.Opens))
      (hWU : (W : Z.Opens) ≤ (g ≫ f) ⁻¹ᵁ (U : X.Opens))
      (s : Γ(E, (U : X.Opens))),
      (ψ.app (W : Z.Opens))
          (g.pullbackSectionsLE F (V : Y.Opens) (W : Z.Opens) hWV
            ((φ.app (V : Y.Opens))
              (f.pullbackSectionsLE E (U : X.Opens) (V : Y.Opens) hVU s))) =
        (((Scheme.Modules.pullbackComp g f).inv.app E ≫
          (Scheme.Modules.pullback g).map φ ≫ ψ).app (W : Z.Opens))
          ((g ≫ f).pullbackSectionsLE E (U : X.Opens) (W : Z.Opens) hWU s) := by
  intro U V W hVU hWV hWU s
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have hcomp := Scheme.Hom.pullbackSectionsLE_comp f E (U := (U : X.Opens)) g (V := (V : Y.Opens)) hVU hWV s
  have hcomp' : ((Scheme.Modules.pullbackComp g f).inv.app E).app (W : Z.Opens)
        ((g ≫ f).pullbackSectionsLE E (U : X.Opens) (W : Z.Opens) hWU s)
      = g.pullbackSectionsLE ((Scheme.Modules.pullback f).obj E) (V : Y.Opens)
          (W : Z.Opens) hWV
          (f.pullbackSectionsLE E (U : X.Opens) (V : Y.Opens) hVU s) := hcomp
  rw [hcomp']
  have hnat : ((Scheme.Modules.pullback g).map φ).app (W : Z.Opens)
        (g.pullbackSectionsLE ((Scheme.Modules.pullback f).obj E) (V : Y.Opens)
          (W : Z.Opens) hWV
          (f.pullbackSectionsLE E (U : X.Opens) (V : Y.Opens) hVU s))
      = g.pullbackSectionsLE F (V : Y.Opens) (W : Z.Opens) hWV
          (φ.app (V : Y.Opens)
            (f.pullbackSectionsLE E (U : X.Opens) (V : Y.Opens) hVU s)) :=
    Scheme.Hom.pullbackSectionsLE_naturality g ((Scheme.Modules.pullback f).obj E)
      (V : Y.Opens) (W : Z.Opens) hWV φ
      (f.pullbackSectionsLE E (U : X.Opens) (V : Y.Opens) hVU s)
  rw [hnat]

end HodgeAtoms
