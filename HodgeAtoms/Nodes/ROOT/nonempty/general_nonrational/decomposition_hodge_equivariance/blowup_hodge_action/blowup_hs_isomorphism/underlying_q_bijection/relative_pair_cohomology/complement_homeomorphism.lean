module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.complement_homeomorphism.center_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.complement_homeomorphism.off_center_homeomorphism
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Hironaka.Scheme.BlowUp.UniversalProperty

public section

open CategoryTheory

namespace HodgeAtoms

/-- The blow-down maps the inverse image of the center onto the center and restricts to
a homeomorphism of complex points between the complements of the center and of its
inverse image. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.complement_homeomorphism"]
theorem relative_pair_cohomology_complement_homeomorphism
    {B X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))}
    (φ : B ⟶ X)
    (I : X.left.IdealSheafData)
    (hXsmooth : AlgebraicGeometry.Smooth X.hom)
    (hXconnected : _root_.IsConnected (Set.univ : Set X.left))
    (hXprojective : AlgebraicGeometry.IsProjective X.hom)
    (hZsmooth : AlgebraicGeometry.Smooth (I.subschemeι ≫ X.hom))
    (hZconnected : _root_.IsConnected (Set.univ : Set I.subscheme))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : topologicalKrullDim X.left = topologicalKrullDim I.subscheme + r)
    (hblowup : AlgebraicGeometry.IsBlowUp I φ.left) :
    let Z : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.subschemeι ≫ X.hom)
    let i : Z ⟶ X := Over.homMk I.subschemeι rfl
    let zPoints : Set (AlgebraicGeometry.ComplexPoint X) :=
      Set.range (AlgebraicGeometry.Point.map i)
    let dPoints : Set (AlgebraicGeometry.ComplexPoint B) :=
      (AlgebraicGeometry.Point.map φ) ⁻¹' zPoints
    (∀ y ∈ zPoints, ∃ b ∈ dPoints, AlgebraicGeometry.Point.map φ b = y) ∧
      ∃ e : ↥dPointsᶜ ≃ₜ ↥zPointsᶜ,
        ∀ x : ↥dPointsᶜ, ((e x : AlgebraicGeometry.ComplexPoint X)) =
          AlgebraicGeometry.Point.map φ (x :
            AlgebraicGeometry.ComplexPoint B) := by
  intro Z i zPoints dPoints
  refine ⟨?_, ?_⟩
  · exact relative_pair_cohomology_complement_homeomorphism_center_surjective
      φ I hXsmooth hXconnected hZsmooth hZconnected r hr hcodim hblowup
  · exact relative_pair_cohomology_complement_homeomorphism_off_center φ I hblowup

end HodgeAtoms
