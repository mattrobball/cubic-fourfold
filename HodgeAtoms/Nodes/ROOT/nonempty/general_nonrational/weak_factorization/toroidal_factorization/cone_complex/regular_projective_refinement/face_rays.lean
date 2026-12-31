module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.exists_smooth_star

/-!
# Rays of a subdivision on a face

Lattice vectors of a face cell, extended by zero: being primitive and spanning a cone of the
subdivision do not depend on the cell.
-/

public section

namespace HodgeAtoms

open TauCeti TauCeti.Toric

universe u

variable {K : ConeComplex.{u}} {Δ : K.Subdivision}

/-- Extension by zero of lattice vectors, compared with extension by zero of real vectors. -/
theorem cellLattice_faceExtendInt {d c : K.Cell} (h : K.rays d ⊆ K.rays c)
    (a : K.rays d → ℤ) :
    K.cellLattice c (ConeComplex.faceExtendInt h a) =
      ConeComplex.faceExtend h (K.cellLattice d a) := by
  classical
  funext r
  change ((ConeComplex.faceExtendInt h a r : ℤ) : ℝ) = _
  rw [ConeComplex.faceExtendInt_apply, ConeComplex.faceExtend_apply]
  by_cases hr : r.1 ∈ K.rays d
  · rw [dite_eq_left hr, dite_eq_left hr]
    rfl
  · rw [dite_eq_right hr, dite_eq_right hr, Int.cast_zero]

/-- The cone spanned by extended vectors is the extension of the cone. -/
theorem map_faceExtend_hull {d c : K.Cell} (h : K.rays d ⊆ K.rays c)
    (s : Set (K.rays d → ℝ)) : (PointedCone.hull ℝ s).map (ConeComplex.faceExtend h) =
      PointedCone.hull ℝ (ConeComplex.faceExtend h '' s) := Submodule.map_span _ _

/-- A lattice vector on a ray of a cell fan has nonnegative coordinates. -/
theorem nonneg_of_hull_mem {c : K.Cell} {a : K.rays c → ℤ}
    (ha : PointedCone.hull ℝ {K.cellLattice c a} ∈ (Δ.fan c).cones) (r : K.rays c) : 0 ≤ a r := by
  have h1 : K.cellLattice c a ∈ (Δ.fan c).support :=
    (Δ.fan c).subset_support ha (PointedCone.subset_hull rfl)
  rw [Δ.support_eq c] at h1
  have h2 := Pi.le_def.1 ((PointedCone.mem_positive ℝ (K.rays c → ℝ)).1 h1) r
  have h3 : (0 : ℝ) ≤ (a r : ℝ) := h2
  exact_mod_cast h3

/-- Extension by zero preserves and reflects primitive vectors. -/
theorem isPrimitive_faceExtendInt_iff {d c : K.Cell} (h : K.rays d ⊆ K.rays c)
    (a : K.rays d → ℤ) : IsPrimitive (ConeComplex.faceExtendInt h a) ↔ IsPrimitive a := by
  classical
  rw [isPrimitive_def, isPrimitive_def]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.comp (ConeComplex.faceExtendInt h), hf⟩
  · rintro ⟨f, hf⟩
    refine ⟨f.comp (LinearMap.funLeft ℤ ℤ (Set.inclusion h)), ?_⟩
    rw [← hf, LinearMap.comp_apply]
    congr 1
    funext r
    rw [LinearMap.funLeft_apply, ConeComplex.faceExtendInt_apply]
    exact dite_eq_left r.2

/-- A lattice vector of a face cell spans a cone of the subdivision there if and only if its
extension by zero spans one in the larger cell. -/
theorem hull_faceExtendInt_mem_iff {d c : K.Cell} (h : K.rays d ⊆ K.rays c)
    (hdc : K.faceLE d c) (a : K.rays d → ℤ) :
    PointedCone.hull ℝ {K.cellLattice c (ConeComplex.faceExtendInt h a)} ∈ (Δ.fan c).cones ↔
      PointedCone.hull ℝ {K.cellLattice d a} ∈ (Δ.fan d).cones := by
  rw [← Δ.map_faceExtend_mem_iff h hdc, map_faceExtend_hull, Set.image_singleton,
    cellLattice_faceExtendInt]

end HodgeAtoms
