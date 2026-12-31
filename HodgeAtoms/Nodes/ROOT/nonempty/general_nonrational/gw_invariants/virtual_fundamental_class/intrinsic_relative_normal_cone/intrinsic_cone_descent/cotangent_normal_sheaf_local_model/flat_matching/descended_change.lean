module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api.ringedToposCotangentDescendedMap_apply
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.adjunction_endpoint_transport

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_paste.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.right_post
public section

namespace HodgeAtoms.Stack
open HodgeAtoms.Stack CategoryTheory.Sheaf.RingedToposMorphism

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans Bicategory

attribute [local instance] _root_.Child1

universe w

section DescendedMapApply

variable {C D E E' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory E] [SmallCategory E']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {M : GrothendieckTopology E} {M' : GrothendieckTopology E'}
  {R : Sheaf J CommRingCat.{w}} {B : Sheaf K CommRingCat.{w}}
  {T : Sheaf M CommRingCat.{w}} {T' : Sheaf M' CommRingCat.{w}}
  (ε : RingedToposMorphism R B) (η : RingedToposMorphism R R)
  (p : RingedToposMorphism B B) (q₀ : RingedToposMorphism T T) (q : RingedToposMorphism T T')
  (F : RingedToposMorphism T B) (F' : RingedToposMorphism T' B)
  (e : RingedToposMorphism.Iso (ε.comp p) (η.comp ε))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

set_option backward.isDefEq.respectTransparency false in
/-- When the first comparison descends to the identity, changing its base
map on the same total site gives the second descended comparison. -/
theorem chartDescended_change
    (d₀ : RingedToposMorphism.Iso (F.comp p) (q₀.comp F))
    (d : RingedToposMorphism.Iso (F.comp p) (q.comp F'))
    (z : (ringedInverseImage F.geometric).obj T ⟶ (ringedInverseImage F'.geometric).obj T')
    (hz : z ≫ F'.structureMap = F.structureMap)
    (h : (squareBaseRingMap F F q₀ p d₀).val ≫ z = (squareBaseRingMap F F' q p d).val) :
    let K := ringedToposCotangentComplex.{w} F
    let L := (unboundedTotalDirectImage ε).obj K
    ∀ (u : L ⟶ (ringedToposTotalLeftPullback R R η).obj L),
      u ≫ ringedToposCotangentDescendedMap ε ε η p q₀ F F e d₀ = 𝟙 L →
      u ≫ ringedToposCotangentDescendedMap ε ε η p q F F' e d =
        (unboundedTotalDirectImage ε).map
          (cotangentIdentityChange F.structureMap F'.structureMap z hz) := by
  intro K L u hu
  let c := cotangentIdentityChange F.structureMap F'.structureMap z hz
  have hb : ringedToposCotangentBaseChange.{w} F F q₀ p d₀ ≫ c =
      ringedToposCotangentBaseChange.{w} F F' q p d := by
    rw [ringedToposCotangentBaseChange_def, ringedToposCotangentBaseChange_def]
    exact ringedToposCotangentMap_postcomp F.structureMap F.structureMap F'.structureMap p
      _ z _ _ hz _ h
  have hc : ringedToposCotangentDescendedMap ε ε η p q₀ F F e d₀ ≫
      (unboundedTotalDirectImage ε).map c =
      ringedToposCotangentDescendedMap ε ε η p q F F' e d := by
    rw [ringedToposCotangentDescendedMap_apply, ringedToposCotangentDescendedMap_apply]
    dsimp only
    rw [← Adjunction.homEquiv_naturality_right, Category.assoc, Category.assoc, hb]
    rfl
  rw [← hc, ← Category.assoc, hu, Category.id_comp]

end DescendedMapApply
end HodgeAtoms.Stack
