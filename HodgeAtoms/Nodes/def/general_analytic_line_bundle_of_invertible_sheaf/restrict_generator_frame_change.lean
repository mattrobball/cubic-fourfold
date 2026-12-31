module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Basic

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens

namespace HodgeAtoms

/-- Restricting the change of frame expresses the same relation on a smaller open. -/
theorem restrictGenerator_eq_frameChange_smul {Y : Scheme} (M : Y.Modules)
    {V₁ V₂ W : Y.Opens}
    (iso₁ : SheafOfModules.free (R := Y.ringCatSheaf.over V₁) PUnit ≅ M.over V₁)
    (iso₂ : SheafOfModules.free (R := Y.ringCatSheaf.over V₂) PUnit ≅ M.over V₂)
    (hW₁ : W ≤ V₁) (hW₂ : W ≤ V₂) :
    M.presheaf.map (homOfLE hW₁).op (Scheme.Modules.trivializationGenerator M iso₁) =
      Y.presheaf.map (homOfLE (le_inf hW₁ hW₂)).op
          (Scheme.Modules.trivializationCoordinate M iso₂ (infLERight V₁ V₂)
            (M.presheaf.map (infLELeft V₁ V₂).op
              (Scheme.Modules.trivializationGenerator M iso₁))) •
        M.presheaf.map (homOfLE hW₂).op
          (Scheme.Modules.trivializationGenerator M iso₂) := by
  have hWU : W ≤ V₁ ⊓ V₂ := le_inf hW₁ hW₂
  have hU :=
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator M iso₂
      (infLERight V₁ V₂)
      (M.presheaf.map (infLELeft V₁ V₂).op (Scheme.Modules.trivializationGenerator M iso₁))
  have hL :
      M.presheaf.map (homOfLE hW₁).op (Scheme.Modules.trivializationGenerator M iso₁) =
        M.presheaf.map (homOfLE hWU).op
          (M.presheaf.map (infLELeft V₁ V₂).op
            (Scheme.Modules.trivializationGenerator M iso₁)) := by
    rw [← Functor.map_comp_apply, ← op_comp]
    congr 1
  have hR :
      M.presheaf.map (homOfLE hW₂).op (Scheme.Modules.trivializationGenerator M iso₂) =
        M.presheaf.map (homOfLE hWU).op
          (M.presheaf.map (infLERight V₁ V₂).op
            (Scheme.Modules.trivializationGenerator M iso₂)) := by
    rw [← Functor.map_comp_apply, ← op_comp]
    congr 1
  have happ := congrArg (M.presheaf.map (homOfLE hWU).op) hU
  have hsmul := Scheme.Modules.map_smul M (homOfLE hWU)
    (Scheme.Modules.trivializationCoordinate M iso₂ (infLERight V₁ V₂)
      (M.presheaf.map (infLELeft V₁ V₂).op (Scheme.Modules.trivializationGenerator M iso₁)))
    (M.presheaf.map (infLERight V₁ V₂).op (Scheme.Modules.trivializationGenerator M iso₂))
  exact hL.trans (happ.trans (hsmul.trans (by rw [hR])))

end HodgeAtoms
