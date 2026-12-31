module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap

/-!
# API for the toric morphism of a subdivision at a cell
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Toric

namespace HodgeAtoms.ConeComplex.Subdivision

/-- The unfolding equation of the toric morphism of a subdivision at a cell, on schemes. -/
theorem toricMap_left {K : ConeComplex.{0}} (Δ : K.Subdivision) (c : K.Cell)
    [Fintype (K.rays c)] :
    (Δ.toricMap c).left = (Δ.isSubdivision_affineSpace c).toFanHom.algebraicMap ≫
      (Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c)) (Δ.fan c).lattice).hom := by rfl

end HodgeAtoms.ConeComplex.Subdivision
