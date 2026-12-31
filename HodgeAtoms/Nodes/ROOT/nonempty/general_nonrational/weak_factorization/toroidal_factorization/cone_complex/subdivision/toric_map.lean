module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision
public import TauCeti.Geometry.Toric.Algebraic.Fan.AffineSpace.Scheme
public import TauCeti.Geometry.Toric.Algebraic.Fan.Over
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
import TauCeti.Geometry.Convex.Cone.Basis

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

/-- The fan of a subdivision at a cell subdivides the fan of faces of the positive orthant. -/
theorem isSubdivision_affineSpace {K : ConeComplex.{u}} (Δ : K.Subdivision) (c : K.Cell)
    [Fintype (K.rays c)] :
    (Δ.fan c).IsSubdivision
      (Fan.affineSpace (Pi.basisFun ℤ (K.rays c)) (Δ.fan c).lattice) := by
  classical
  have hb : (fun j ↦ K.cellLattice c (Pi.basisFun ℤ (K.rays c) j)) =
      Pi.basisFun ℝ (K.rays c) := by
    funext j k
    by_cases h : j = k <;> simp [ConeComplex.cellLattice, h]
  have hs : (PointedCone.hull ℝ (Set.range fun j ↦
      K.cellLattice c (Pi.basisFun ℤ (K.rays c) j))) =
      PointedCone.positive ℝ (K.rays c → ℝ) := by
    rw [hb]
    ext v
    rw [Module.Basis.mem_pointedCone_hull_range_iff, PointedCone.mem_positive, Pi.le_def]
    simp
  refine ⟨fun σ hσ => ⟨_, (Fan.mem_affineSpace_cones _ _).2 (.refl _), ?_⟩, ?_⟩
  · rw [hs]
    intro v hv
    have := (Δ.fan c).subset_support hσ hv
    rwa [Δ.support_eq] at this
  · rw [Fan.support_affineSpace, hs, Δ.support_eq]


end HodgeAtoms.ConeComplex.Subdivision
