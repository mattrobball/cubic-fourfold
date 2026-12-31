module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_classes_given_geometry
public import HodgeAtoms.Nodes.def.projective_variety

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The standard complex degeneration carries the two exceptional hyperplane classes.
The actions and the line bundles used for both classes belong to the same degeneration. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes"]
theorem exceptionalHyperplaneClasses
    (X : Over S)
    (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (Z : X.left.IdealSheafData)
    [ConnectedSpace Z.subscheme] [IsIntegral Z.subscheme]
    [Smooth (Z.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : Z.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (Z.subschemeι z)) :
    ∃ g : degenerationGeometry X Z
        ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1), projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩,
      Nonempty (DegenerationHyperplaneClasses g) := by
  obtain ⟨g⟩ := degenerationGeometryExists X hX Z r hr hcodim
  obtain ⟨h⟩ := hyperplaneClassesGivenGeometry X hX Z r hr hcodim g
  exact ⟨g, ⟨h⟩⟩

end HodgeAtoms
