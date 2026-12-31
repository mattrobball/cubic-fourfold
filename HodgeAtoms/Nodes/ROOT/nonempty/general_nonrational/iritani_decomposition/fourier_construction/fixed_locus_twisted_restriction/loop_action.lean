module
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.homology
public section
open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory

/-- Evaluation on a conormal generator detects the derived action of a scalar. -/
theorem bigJFixed_loop_action {Z : StackInGroupoids.{0}}
    {X Y : DerivedCategory (DifferentialStackModules Z)} (u v : X ⟶ Y)
    (d : 𝟙_ (DifferentialStackModules Z) ⟶ 𝟙_ _) :
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules Z) (-1)
    ∀ (F : 𝟙_ _ ≅ H.obj X), F.hom ≫ H.map v = d ≫ F.hom ≫ H.map u →
      H.map v = H.map (derivedUnitAction (Z := Z) d X ≫ u) := by
  intro H F h
  have hr : d ≫ (λ_ (𝟙_ (DifferentialStackModules Z))).inv =
      (λ_ (𝟙_ _)).inv ≫ d ▷ 𝟙_ _ := by
    rw [unitors_inv_equal]
    exact rightUnitor_inv_naturality d
  apply (cancel_epi F.hom).mp
  rw [h,H.map_comp]
  unfold H
  erw [homologyFunctor_map_derivedUnitAction]
  simp only [Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← reassoc_of% hr]
  erw [leftUnitor_naturality_assoc F.hom, Iso.inv_hom_id_assoc]
end HodgeAtoms
