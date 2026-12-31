module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Module.FinitePresentation
import TauCeti.AlgebraicGeometry.IdealSheaf.Tilde
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Finite presentation of an affine kernel passes to the associated ideal sheaf. -/
theorem kerSpecMap_isFinitePresentation {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (h : Module.FinitePresentation R ↥(RingHom.ker φ.hom)) :
    (Spec.map φ).ker.sheaf.IsFinitePresentation := by
  rw [Scheme.Hom.ker_Spec_map]
  exact (SheafOfModules.isFinitePresentation (Spec R).ringCatSheaf).prop_of_iso
    (Scheme.IdealSheafData.ofIdealTopSheafIsoTilde (R := R) (RingHom.ker φ.hom)).symm
    (TauCeti.AlgebraicGeometry.isFinitePresentation_tilde (R := R)
      (ModuleCat.of R ↥(RingHom.ker φ.hom)))

end HodgeAtoms.Stack
