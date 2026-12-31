module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.doubling.DoubleCechAgrees
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.equalize.api

public noncomputable section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite

universe u
set_option backward.isDefEq.respectTransparency true
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

variable {X B S : StackInGroupoids.{u}}
theorem doubleCech_augmentation_agree
    (hX : IsDeligneMumford X) (aX : SmoothAtlas X.toSchPseudofunctor) :
      let Y := representedSmoothCech X hX.isAlgebraicStack aX
      ∃ (δ : Y ⟶ semiSimplexDoubleFunctor.op ⋙ Y)
        (hp : δ ≫ semiSimplexDoubleMap₁ Y = 𝟙 Y) (hq : δ ≫ semiSimplexDoubleMap₂ Y = 𝟙 Y),
      let φ := relativeCotangentAugmentation hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) aX hX
      DoubleCechAgrees Y δ hp hq φ := by
  let f : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let models := relativeCechAlgebraicSpaceModels hX.isAlgebraicStack f
    (stackIdentity_isRepresentable X) aX
  obtain ⟨δ, hp, hq, hδ⟩ := relativeCechDoubleDiagonalModels f aX.map
    (fun n => (models n).1.1) (fun n => (models n).1.2)
  exact ⟨δ, hp, hq,
    doubleCech_augmentation_agree_of_models hX.isAlgebraicStack aX hX δ hp hq hδ⟩

end HodgeAtoms.Stack
