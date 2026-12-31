module
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory MonoidalClosed
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Evaluate the transpose of an eigenvector in the dual bundle. -/
theorem bigJFixed_point_pairing {D : Scheme.{0}} (C V : FiniteLocallyFreeSheaf D)
    (v : V.obj ⟶ C.dual.obj) (T : C.obj ⟶ C.obj) (c : Γ(D, ⊤))
    (h : v ≫ (pre T).app (𝟙_ D.Modules) =
      v ≫ Scheme.Modules.globalSectionsSmul C.dual.obj c) :
    let r := (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫ (pre v).app (𝟙_ D.Modules)
    T ≫ r = r ≫ Scheme.Modules.globalSectionsSmul V.dual.obj c := by
  have hT : T ≫ (FiniteLocallyFreeSheaf.evalIso C).hom.hom =
      (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
        (pre ((pre T).app (𝟙_ D.Modules))).app (𝟙_ D.Modules) := by
    have hn := congrArg (fun f => f.hom)
      (FiniteLocallyFreeSheaf.evalIso_naturality (X := D) (ObjectProperty.homMk T))
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      FiniteLocallyFreeSheaf.dualFunctor_map_hom] at hn
    simpa using hn
  have hsmul : (pre (Scheme.Modules.globalSectionsSmul V.obj c)).app (𝟙_ D.Modules) =
      Scheme.Modules.globalSectionsSmul V.dual.obj c := by
    rw [Scheme.Modules.pre_globalSectionsSmul, Scheme.Modules.ihom_map_globalSectionsSmul]
  have h2 : v ≫ (pre T).app (𝟙_ D.Modules) =
      Scheme.Modules.globalSectionsSmul V.obj c ≫ v :=
    h.trans (Scheme.Modules.globalSectionsSmul_naturality v c).symm
  have hpre : (pre ((pre T).app (𝟙_ D.Modules))).app (𝟙_ D.Modules) ≫
        (pre v).app (𝟙_ D.Modules) =
      (pre v).app (𝟙_ D.Modules) ≫ Scheme.Modules.globalSectionsSmul V.dual.obj c := by
    have step1 : (pre ((pre T).app (𝟙_ D.Modules))).app (𝟙_ D.Modules) ≫
          (pre v).app (𝟙_ D.Modules) =
        (pre (v ≫ (pre T).app (𝟙_ D.Modules))).app (𝟙_ D.Modules) := by
      rw [MonoidalClosed.pre_map, CategoryTheory.NatTrans.comp_app]
    rw [step1, h2, MonoidalClosed.pre_map, CategoryTheory.NatTrans.comp_app, hsmul]
  show T ≫ ((FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫ (pre v).app (𝟙_ D.Modules)) =
    ((FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫ (pre v).app (𝟙_ D.Modules)) ≫
      Scheme.Modules.globalSectionsSmul V.dual.obj c
  calc T ≫ ((FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫ (pre v).app (𝟙_ D.Modules))
      = (T ≫ (FiniteLocallyFreeSheaf.evalIso C).hom.hom) ≫ (pre v).app (𝟙_ D.Modules) := by
        simp
    _ = (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
          ((pre ((pre T).app (𝟙_ D.Modules))).app (𝟙_ D.Modules) ≫
            (pre v).app (𝟙_ D.Modules)) := by
        rw [hT]; simp
    _ = (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
          ((pre v).app (𝟙_ D.Modules) ≫
            Scheme.Modules.globalSectionsSmul V.dual.obj c) := by
        rw [hpre]
    _ = ((FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫ (pre v).app (𝟙_ D.Modules)) ≫
          Scheme.Modules.globalSectionsSmul V.dual.obj c := by
        simp

end HodgeAtoms
