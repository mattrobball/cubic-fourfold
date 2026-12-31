module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace HodgeAtoms

universe u

/-- For a lax monoidal functor `F`, an object `E`, an object `A` and a map `η : E ⟶ F.obj A`, the
comparison map `E ⊗ F(𝟙) ⟶ F(A)` built from `η`, the lax structure `μ` and the right unitor is
compatible with the lax monoidal unit `ε`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.projection_unit_square.unit_square"]
theorem tensorPushforwardUnit_comparison_unit_square
    {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
    (F : C ⥤ D) [F.LaxMonoidal] {E : D} {A : C} (η : E ⟶ F.obj A) :
    E ◁ Functor.LaxMonoidal.ε F ≫
        (η ▷ F.obj (𝟙_ C) ≫ Functor.LaxMonoidal.μ F A (𝟙_ C) ≫ F.map (ρ_ A).hom) =
      (ρ_ E).hom ≫ η := by
  rw [whisker_exchange_assoc, ← Functor.LaxMonoidal.right_unitality, rightUnitor_naturality]

end HodgeAtoms
