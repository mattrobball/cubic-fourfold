module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
import Oka.AlgebraicGeometry.Modules.Coherent
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Locality
import Oka.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- A TauCeti invertible module on a locally Noetherian scheme is coherent in Oka's sense. -/
@[blueprint "invertible_oka_coherent"]
theorem invertibleOkaCoherent {X : Scheme.{u}} [IsLocallyNoetherian X] (M : X.Modules)
    [TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M] :
    SheafOfModules.IsCoherent M := by
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible (R := X.ringCatSheaf) M
  haveI : ∀ i, SheafOfModules.IsCoherent (M.over (t.X i)) := by
    intro i
    haveI hfree : SheafOfModules.IsCoherent
        (SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1}) :=
      AlgebraicGeometry.Scheme.isCoherent_free X PUnit.{u + 1}
    haveI hover : SheafOfModules.IsCoherent
        ((SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1}).over (t.X i)) :=
      SheafOfModules.IsCoherent.over _ (t.X i)
    have e : (SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1}).over (t.X i) ≅
        M.over (t.X i) :=
      (SheafOfModules.overFreeIso (R := X.ringCatSheaf) PUnit.{u + 1} (t.X i)).symm ≪≫
        t.iso i
    exact SheafOfModules.IsCoherent.of_iso (R := X.ringCatSheaf.over (t.X i))
      (M := (SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1}).over (t.X i))
      (N := M.over (t.X i)) e
  exact SheafOfModules.IsCoherent.of_coversTop M t.X t.coversTop

end HodgeAtoms
