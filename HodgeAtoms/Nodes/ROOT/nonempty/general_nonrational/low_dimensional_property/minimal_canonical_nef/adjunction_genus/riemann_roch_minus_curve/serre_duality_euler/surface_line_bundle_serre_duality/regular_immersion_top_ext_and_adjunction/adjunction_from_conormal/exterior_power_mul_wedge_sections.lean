module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Mul
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.exterior_power_mul_unit

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace HodgeAtoms
universe u

/-- Exterior multiplication of sheaves of modules sends a tensor of wedge sections to the
wedge of the concatenated sections. -/
@[blueprint "exterior_power_mul_wedge_sections"]
theorem exteriorPowerMul_app_tmulRight_wedge {Y : Scheme.{u}} (E : Y.Modules)
    (r' r'' : ℕ) (U : Y.Opens) (v : Fin r' → Γ(E, U)) (z : Fin r'' → Γ(E, U)) :
    AlgebraicGeometry.Scheme.Modules.Hom.app
        (SheafOfModules.exteriorPowerMul E r' r'') U
        (AlgebraicGeometry.Scheme.Modules.tmulRight
          ((SheafOfModules.exteriorPower Y.sheaf r').obj E)
          (E.exteriorPowerSections U r'' (ModuleCat.exteriorPower.mk z))
          (E.exteriorPowerSections U r' (ModuleCat.exteriorPower.mk v))) =
      E.exteriorPowerSections U (r' + r'')
        (ModuleCat.exteriorPower.mk (Fin.append v z)) := by
  have h := congrArg (fun φ => (φ.app (Opposite.op U)).hom
      (ModuleCat.exteriorPower.mk v ⊗ₜ ModuleCat.exteriorPower.mk z))
    (exteriorPowerMul_sheafificationUnit (R := Y.sheaf) E r' r'')
  have hs : ∀ (n : ℕ) (m : Fin n → Γ(E, U)),
      E.exteriorPowerSections U n (ModuleCat.exteriorPower.mk m) =
        (((TauCeti.SheafOfModules.sheafificationForgetAdjunction Y.sheaf).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) n).obj E.val) ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)).map
            (SheafOfModules.exteriorPowerIso n E).inv).app (Opposite.op U)).hom
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := Y.sheaf.obj) E.val (Opposite.op U)) m) :=
    fun n m =>
    (AlgebraicGeometry.Scheme.Modules.exteriorPowerSections_mk E U m).trans
      ((SheafOfModules.exteriorPowerMk_def (R := Y.sheaf) E (Opposite.op U) m).trans
        (congrArg (fun φ => ((SheafOfModules.exteriorPowerIso n E).inv.val.app (Opposite.op U)).hom
            ((φ.app (Opposite.op U)).hom (ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := Y.sheaf.obj) E.val (Opposite.op U)) m)))
          (TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app Y.sheaf
            ((PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) n).obj E.val)).symm))
  rw [hs r'' z, hs r' v]
  refine (congrArg (AlgebraicGeometry.Scheme.Modules.Hom.app
      (SheafOfModules.exteriorPowerMul E r' r'') U)
    (AlgebraicGeometry.Scheme.Modules.tmulRight_apply _ _ _)).trans (Eq.trans ?_ (h.trans ?_))
  · rfl
  · let M := PresheafOfModulesOfCommRing.obj (R := Y.sheaf.obj) E.val (Opposite.op U)
    have hmul := (congrArg (fun φ => φ.hom (ModuleCat.exteriorPower.mk (M := M) v ⊗ₜ
        ModuleCat.exteriorPower.mk (M := M) z))
      (PresheafOfModulesOfCommRing.exteriorPowerMul_app (R := Y.sheaf.obj) E.val r' r''
        (Opposite.op U))).trans (ModuleCat.exteriorPower.mul_mk M v z)
    exact (congrArg
      (((TauCeti.SheafOfModules.sheafificationForgetAdjunction Y.sheaf).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) (r' + r'')).obj E.val) ≫
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)).map
          (SheafOfModules.exteriorPowerIso (r' + r'') E).inv).app (Opposite.op U)).hom
      hmul).trans (hs (r' + r'') (Fin.append v z)).symm

end HodgeAtoms
