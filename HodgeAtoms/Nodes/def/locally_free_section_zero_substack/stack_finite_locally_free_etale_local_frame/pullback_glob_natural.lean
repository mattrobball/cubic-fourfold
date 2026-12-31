module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSections
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Pulling back global sections along a scheme morphism commutes with a finite locally free
isomorphism: first applying the isomorphism and then pulling back equals pulling back and
then applying the pulled-back isomorphism, modulo the identifications of the underlying
pullbacks. -/
@[blueprint "finiteLocallyFree_pullbackGlob_natural"]
theorem finiteLocallyFree_pullbackGlob_natural {T' T : Scheme.{u}} (u : T ⟶ T')
    {E E' : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf T'} (α : E ≅ E')
    (τ : E.obj.presheaf.obj (op ⊤)) :
    (((CategoryTheory.eqToIso
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj u E')).inv.app ⊤).hom
      ((Stacks.AlgebraicGeometry.pullbackGlobalSections u E'.obj).hom ((α.hom.hom).app ⊤ |>.hom τ))) =
    ((((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback u).map α.hom).hom.app
        ⊤).hom
      (((CategoryTheory.eqToIso
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj u E)).inv.app
          ⊤).hom ((Stacks.AlgebraicGeometry.pullbackGlobalSections u E.obj).hom τ))) := by
  simp [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_map_hom,
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj,
    Stacks.AlgebraicGeometry.pullbackGlobalSections_natural]
  simp only [← CategoryTheory.ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    CategoryTheory.eqToIso.inv, eqToHom_trans, eqToHom_refl]
  have hcast : Scheme.Modules.Hom.app
        (CategoryTheory.eqToHom
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj u E).symm) ⊤ ≫
      Scheme.Modules.Hom.app
        (CategoryTheory.eqToHom
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj u E)) ⊤ = 𝟙 _ := by
    rw [← Scheme.Modules.Hom.comp_app, eqToHom_trans, eqToHom_refl,
      Scheme.Modules.Hom.id_app]
  congr 1
  congr 1
  calc Stacks.AlgebraicGeometry.pullbackGlobalSections u E.obj ≫
        Scheme.Modules.Hom.app ((Scheme.Modules.pullback u).map α.hom.hom) ⊤ ≫
        Scheme.Modules.Hom.app
          (CategoryTheory.eqToHom
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
              u E').symm) ⊤
      = Stacks.AlgebraicGeometry.pullbackGlobalSections u E.obj ≫
          ((Scheme.Modules.Hom.app
              (CategoryTheory.eqToHom
                (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
                  u E).symm) ⊤ ≫
            Scheme.Modules.Hom.app
              (CategoryTheory.eqToHom
                (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
                  u E)) ⊤) ≫
            Scheme.Modules.Hom.app ((Scheme.Modules.pullback u).map α.hom.hom) ⊤) ≫
          Scheme.Modules.Hom.app
            (CategoryTheory.eqToHom
              (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
                u E').symm) ⊤ := by
        rw [hcast]
        simp
    _ = Stacks.AlgebraicGeometry.pullbackGlobalSections u E.obj ≫
          Scheme.Modules.Hom.app
            (CategoryTheory.eqToHom
              (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
                u E).symm) ⊤ ≫
          Scheme.Modules.Hom.app
            (CategoryTheory.eqToHom
              (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
                u E)) ⊤ ≫
          Scheme.Modules.Hom.app ((Scheme.Modules.pullback u).map α.hom.hom) ⊤ ≫
          Scheme.Modules.Hom.app
            (CategoryTheory.eqToHom
              (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
                u E').symm) ⊤ := by
        simp only [CategoryTheory.Category.assoc]

end HodgeAtoms.Stack
