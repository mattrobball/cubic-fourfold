module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.toric_proper

/-!
# The toric morphism of a subdivision at a cell is proper
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

variable {K : ConeComplex.{0}} (Δ : K.Subdivision) (c : K.Cell) [Fintype (K.rays c)]

/-- The toric morphism of a subdivision at a cell is proper. -/
theorem isProper_toricMap : IsProper (Δ.toricMap c).left := by
  have h1 := isProper_toFanHom_algebraicMap (Δ.isSubdivision_affineSpace c)
  rw [ConeComplex.Subdivision.toricMap_left]
  have h2 {X Y : Scheme.{0}} (e : X ≅ Y) : IsProper e.hom := inferInstance
  exact MorphismProperty.comp_mem @IsProper _ _ h1 (h2 _)

end HodgeAtoms
