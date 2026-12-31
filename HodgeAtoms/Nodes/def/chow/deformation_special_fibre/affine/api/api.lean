module

public import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine.api
import all HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine.api

public section

open CategoryTheory AlgebraicGeometry Opposite
namespace HodgeAtoms

/-- The component of the Rees symbol on each affine open is the symbol
map of the ideal of sections over that open. -/
theorem Scheme.IdealSheafData.extReesSymbol_app {X : Scheme.{0}}
    (I : X.IdealSheafData) (W : X.AffineZariskiSite) :
    (Scheme.IdealSheafData.extReesSymbol I).app (op W) =
      CommRingCat.ofHom (extendedReesAlgebra.symbol (I.ideal ⟨W.1, W.2⟩)).toRingHom :=
  by exact Eq.refl _

end HodgeAtoms
