module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The image of a closed set saturated under the fibers of the induced points map is
closed in the image, when that map is a quotient onto its image. -/
@[blueprint "points_saturated_closed_image_closed"]
theorem closed_image_of_saturated {F : SchemePresheaf.{u}} {W : Scheme.{u}}
    (a : yoneda.obj W ⟶ F) {T : Set W} (hT : IsClosed T)
    (hsat : ∀ v w : W, Points.map a (schemePoint W v) =
      Points.map a (schemePoint W w) → (v ∈ T ↔ w ∈ T))
    (hquot : Topology.IsQuotientMap
      (Set.rangeFactorization (fun v : W => Points.map a (schemePoint W v)))) :
    IsClosed (Set.rangeFactorization (fun v : W => Points.map a (schemePoint W v)) '' T) := by
  let q := Set.rangeFactorization (fun v : W => Points.map a (schemePoint W v))
  have hpreEq : q ⁻¹' (q '' T) = T := by
    ext v
    constructor
    · intro hv
      obtain ⟨w, hw, hwv⟩ := hv
      have hpt : Points.map a (schemePoint W v) = Points.map a (schemePoint W w) :=
        (congrArg Subtype.val hwv).symm
      exact (hsat v w hpt).mpr hw
    · intro hv
      exact ⟨v, hv, rfl⟩
  have hpre : IsClosed (q ⁻¹' (q '' T)) := hpreEq.symm ▸ hT
  change IsClosed (q '' T)
  exact ((Topology.isQuotientMap_iff_isClosed.mp hquot).2 (q '' T)).mpr hpre

end HodgeAtoms.Stack
