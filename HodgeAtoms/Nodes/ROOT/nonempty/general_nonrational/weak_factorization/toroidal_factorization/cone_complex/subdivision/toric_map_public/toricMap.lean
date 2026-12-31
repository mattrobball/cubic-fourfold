module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision
public import TauCeti.Geometry.Toric.Algebraic.Fan.AffineSpace.Scheme
public import TauCeti.Geometry.Toric.Algebraic.Fan.Over
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
import TauCeti.Geometry.Convex.Cone.Basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map

/-!
# The toric morphism of a subdivision at a cell

The fan of a subdivision at a cell subdivides the orthant fan of the cell. The toric
morphism of this subdivision, composed with the identification of the toric scheme of the orthant
fan with affine space, is a morphism to affine space over `Spec ℂ`.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Toric

namespace HodgeAtoms.ConeComplex.Subdivision

universe u


/-- The toric morphism over `Spec ℂ` of the subdivision of the orthant of a cell, from the toric
scheme of the fan of the cell to the affine space on the rays of the cell. -/
@[blueprint "toric_map_of_cell_subdivision"]
noncomputable def toricMap {K : ConeComplex.{0}} (Δ : K.Subdivision) (c : K.Cell)
    [Fintype (K.rays c)] :
    (Δ.fan c).algebraicRealization.asOver (Spec (.of ℂ)) ⟶
      𝔸(K.rays c; Spec (.of ℂ)).asOver (Spec (.of ℂ)) :=
  (Δ.isSubdivision_affineSpace c).toFanHom.algebraicMap.asOver (Spec (.of ℂ)) ≫
    (Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c)) (Δ.fan c).lattice).hom.asOver
      (Spec (.of ℂ))

end HodgeAtoms.ConeComplex.Subdivision
