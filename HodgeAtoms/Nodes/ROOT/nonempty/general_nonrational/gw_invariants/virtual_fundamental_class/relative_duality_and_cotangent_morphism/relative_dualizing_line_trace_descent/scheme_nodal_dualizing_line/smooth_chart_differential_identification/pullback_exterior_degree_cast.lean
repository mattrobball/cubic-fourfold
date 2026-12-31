module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine

public section

open CategoryTheory AlgebraicGeometry
universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The affine description of a pulled-back exterior power commutes with a
change of the degree by an equality, and with a linear change of the module. -/
@[blueprint "HodgeAtoms.pullback_exterior_degree_cast"]
theorem pullback_exterior_degree_cast {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (f : Spec R ⟶ Y) [IsOpenImmersion f] (E : Y.Modules) {M N : ModuleCat.{u} R}
    (eE : (Scheme.Modules.pullback f).obj E ≅ tilde M) (e : M ≃ₗ[R] N)
    (n m : ℕ) (h : n = m) :
    (Scheme.Modules.pullback f).map
        (eqToHom (congrArg (fun k => (SheafOfModules.exteriorPower Y.sheaf k).obj E) h.symm)) ≫
      (((asIso ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E) ≪≫
          (SheafOfModules.exteriorPower (Spec R).sheaf n).mapIso eE) ≪≫
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).symm) ≪≫
          (tilde.functor R).mapIso
            (LinearEquiv.ofEq (⋀[R]^n M) (⋀[R]^m M) (congrArg (fun k => ⋀[R]^k M) h) ≪≫ₗ
              e.exteriorPower m).toModuleIso).hom =
    ((asIso ((Scheme.Modules.pullbackExteriorPowerComparison f m).app E) ≪≫
        (SheafOfModules.exteriorPower (Spec R).sheaf m).mapIso
          (eE ≪≫ (tilde.functor R).mapIso e.toModuleIso)) ≪≫
        (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso m N).symm).hom := by
  subst h
  have h0 : LinearEquiv.ofEq (⋀[R]^n M) (⋀[R]^n M) rfl ≪≫ₗ
      e.exteriorPower n = e.exteriorPower n := by
    ext x
    rfl
  have hn : (tilde.functor R).map (ModuleCat.ofHom (e.exteriorPower n).toLinearMap) ≫
        (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).hom =
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).hom ≫
        (SheafOfModules.exteriorPower (Spec R).sheaf n).map
          ((tilde.functor R).map e.toModuleIso.hom) := by
    have h1 : ModuleCat.ofHom (e.exteriorPower n).toLinearMap =
        ModuleCat.exteriorPower.map e.toModuleIso.hom n := by
      rw [LinearEquiv.exteriorPower_toLinearMap]
      rfl
    rw [h1]
    exact TauCeti.AlgebraicGeometry.tildeExteriorPowerIso_hom_naturality n e.toModuleIso.hom
  have hn' : (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).inv ≫
        (tilde.functor R).map (ModuleCat.ofHom (e.exteriorPower n).toLinearMap) =
      (SheafOfModules.exteriorPower (Spec R).sheaf n).map
          ((tilde.functor R).map e.toModuleIso.hom) ≫
        (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact hn
  rw [h0]
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, asIso_hom, LinearEquiv.toModuleIso_hom,
    Functor.map_comp, Category.assoc]
  congr 2

end HodgeAtoms
