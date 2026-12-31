module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology

namespace HodgeAtoms

/-- Both induced maps on complex points of the identity isomorphism bundled in
`masterCenterNormalData` are the identity map on the complex points of `Z`. -/
theorem masterCenterNormalData_inducedTopCat_id
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    TopCat.ofHom (Point.continuousMap
        (masterCenterNormalData X I r hr codimension).2.1.inv) =
      𝟙 (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))) ∧
    TopCat.ofHom (Point.continuousMap
        (masterCenterNormalData X I r hr codimension).2.1.hom) =
      𝟙 (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))) := by
  exact ⟨rfl, rfl⟩

end HodgeAtoms
