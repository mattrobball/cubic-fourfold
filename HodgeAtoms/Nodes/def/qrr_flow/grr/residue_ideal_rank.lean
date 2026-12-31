module

public import StacksFrontier.AlgebraicGeometry.Picard.DiagonalFibreDivisor
public import StacksFrontier.AlgebraicGeometry.Divisors.EtaQuasicoherent
public import StacksFrontier.AlgebraicGeometry.ClosedImmersion.IdealSheafUniqueness
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
public import StacksFrontier.AlgebraicGeometry.Divisors.TensorPower
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerCoherence

public section
open CategoryTheory AlgebraicGeometry Stacks.SheafOfModules.Invertible
namespace HodgeAtoms

/-- Twisting a line by the ideal of a section of a smooth curve gives a line. -/
theorem qrrCoverResidue_idealRank {B Z : Scheme.{0}} (g : B ⟶ Z)
    [SmoothOfRelativeDimension 1 g] [IsSeparated g] (s : Z ⟶ B)
    [AlgebraicGeometry.IsClosedImmersion s] (hs : s ≫ g = 𝟙 Z) (L : B.Modules)
    (hL : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} L 1) :
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0}
      (tensorProduct B.presheaf B.ringCatSheaf.property
        (Stacks.ClosedImmersion.idealSheaf s.toLRSHom.toShHom) L) 1 := by
  have := Stacks.Hilbert.isEffectiveCartierDivisor_ker_section s hs
  have hI := Stacks.Divisors.Eta.isInvertible_idealSheaf s.ker
  let e : Stacks.ClosedImmersion.idealSheaf s.toLRSHom.toShHom ≅
      Stacks.Divisors.Eta.idealSheaf s.ker :=
    eqToIso (congrArg (fun f : Z ⟶ B => Stacks.ClosedImmersion.idealSheaf f.toLRSHom.toShHom)
      s.toImage_imageι.symm) ≪≫
      Stacks.ClosedImmersion.idealSheafCompIso
        (Scheme.forgetToLocallyRingedSpace.mapIso (asIso s.toImage)) s.imageι.toLRSHom
  have := Stacks.SheafOfModules.isInvertible_of_iso B.presheaf B.ringCatSheaf.property e.symm
  have := (Stacks.Chow.GenuineChern.isInvertible_iff_isFiniteLocallyFreeOfRank_one L).mpr hL
  apply (Stacks.Chow.GenuineChern.isInvertible_iff_isFiniteLocallyFreeOfRank_one _).mp
  exact Stacks.SheafOfModules.tensorProduct_isInvertible B.presheaf B.ringCatSheaf.property
    (Stacks.ClosedImmersion.idealSheaf s.toLRSHom.toShHom) L

end HodgeAtoms
