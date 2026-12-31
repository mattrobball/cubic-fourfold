module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

theorem pullbackMidRebracket {W GX X Z : Scheme} (f' : W ⟶ GX) (g : GX ⟶ X)
    (a q : X ⟶ Z) (E : Z.Modules) :
    ∀ (φ : (Scheme.Modules.pullback a).obj E ⟶ (Scheme.Modules.pullback q).obj E),
    (Scheme.Modules.pullbackComp (f' ≫ g) a).inv.app E ≫
        (Scheme.Modules.pullback (f' ≫ g)).map φ ≫
        (Scheme.Modules.pullbackComp (f' ≫ g) q).hom.app E =
      eqToHom (congrArg (fun t => (Scheme.Modules.pullback t).obj E)
          (Category.assoc f' g a)) ≫
        (Scheme.Modules.pullbackComp f' (g ≫ a)).inv.app E ≫
        (Scheme.Modules.pullback f').map
          ((Scheme.Modules.pullbackComp g a).inv.app E ≫
            (Scheme.Modules.pullback g).map φ ≫
            (Scheme.Modules.pullbackComp g q).hom.app E) ≫
        (Scheme.Modules.pullbackComp f' (g ≫ q)).hom.app E ≫
        eqToHom (congrArg (fun t => (Scheme.Modules.pullback t).obj E)
          (Category.assoc f' g q).symm) := by
  intro φ
  have hA := Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app
    f' g a E
  have hB := Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app
    f' g q E
  have hC : (Scheme.Modules.pullback f').map ((Scheme.Modules.pullback g).map φ) ≫
        (Scheme.Modules.pullbackComp f' g).hom.app
          ((Scheme.Modules.pullback q).obj E) =
      (Scheme.Modules.pullbackComp f' g).hom.app
          ((Scheme.Modules.pullback a).obj E) ≫
        (Scheme.Modules.pullback (f' ≫ g)).map φ := by
    have h := (Scheme.Modules.pullbackComp f' g).hom.naturality φ
    simp only [Functor.comp_map] at h
    exact h
  have hins : (Scheme.Modules.pullback f').map ((Scheme.Modules.pullback g).map φ) =
      (Scheme.Modules.pullback f').map ((Scheme.Modules.pullback g).map φ) ≫
        (Scheme.Modules.pullbackComp f' g).hom.app
          ((Scheme.Modules.pullback q).obj E) ≫
        (Scheme.Modules.pullbackComp f' g).inv.app
          ((Scheme.Modules.pullback q).obj E) := by
    rw [Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hA, reassoc_of% hins, reassoc_of% hC, reassoc_of% hB]
  simp

end HodgeAtoms
