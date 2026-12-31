module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}



section Components

attribute [local irreducible] SheafOfModules.pullback SheafOfModules.pushforward
  moduleDirectImage moduleInverseImage




/-- For a ringed-topos morphism φ, the transported unit modulePullbackDirectImageUnit R S φ and counit modulePullbackDirectImageCounit R S φ satisfy the left and right adjunction triangle identities. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles"]
theorem modulePullbackDirectImageTriangles
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    let L := modulePullback R S φ
    let R' := moduleDirectImage φ
    (Functor.whiskerRight (modulePullbackDirectImageUnit R S φ) L ≫
      (Functor.associator L R' L).hom ≫
      Functor.whiskerLeft L (modulePullbackDirectImageCounit R S φ) =
      𝟙 (𝟭 _ ⋙ L)) ∧
    (Functor.whiskerLeft R' (modulePullbackDirectImageUnit R S φ) ≫
      (Functor.associator R' L R').inv ≫
      Functor.whiskerRight (modulePullbackDirectImageCounit R S φ) R' =
      𝟙 (R' ⋙ 𝟭 _)) := by
  obtain ⟨hl, hr⟩ :=
    adjunction_triangles_of_objEq (modulePullbackCompAdjunction R S φ)
      (modulePullbackDirectImageComparisonObj φ)
      (modulePullbackDirectImageUnitApp R S φ) (modulePullbackDirectImageCounitApp R S φ)
      (modulePullbackDirectImageUnitApp_eq R S φ) (modulePullbackDirectImageCounitApp_eq R S φ)
      (fun f => modulePullbackDirectImageCounitNaturality R S φ f)
  exact adjunction_triangles_of_components (L := modulePullback R S φ) (R' := moduleDirectImage φ)
    (modulePullbackDirectImageUnit R S φ) (modulePullbackDirectImageCounit R S φ)
    (modulePullbackDirectImageUnitApp R S φ) (modulePullbackDirectImageCounitApp R S φ)
    (fun _ => rfl) (fun _ => rfl) hl hr

end Components

end CategoryTheory.Sheaf
