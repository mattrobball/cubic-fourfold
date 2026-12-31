module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback
import StacksFrontier.AlgebraicGeometry.Descent.IdealSheafFpqcDescent

/-!
# The zero locus of a map from a quasi-coherent sheaf to the structure sheaf
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory

universe u

namespace HodgeAtoms

/-- A morphism `g` factors through the closed subscheme cut out by the image ideal of
`o : M ⟶ O_T` exactly when the pullback of `o` along `g` vanishes. -/
theorem exists_fac_subschemeι_imageIdealSheaf_iff {T T' : Scheme.{u}} (M : T.Modules)
    [M.IsQuasicoherent] (o : M ⟶ SheafOfModules.unit T.ringCatSheaf) (g : T' ⟶ T) :
    (∃ h : T' ⟶ o.imageIdealSheaf.subscheme, h ≫ o.imageIdealSheaf.subschemeι = g) ↔
      (Scheme.Modules.pullback g).map o = 0 := by
  have hp := Scheme.Modules.Hom.imageIdealSheaf_pullback (M := M) o g
  rw [← Stacks.AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_bot_iff_exists, ← hp,
    Scheme.Modules.Hom.imageIdealSheaf_eq_bot_iff]
  exact Preadditive.IsIso.comp_right_eq_zero _ _

end HodgeAtoms
