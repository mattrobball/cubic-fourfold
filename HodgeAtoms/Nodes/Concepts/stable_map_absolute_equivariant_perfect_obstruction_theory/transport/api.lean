module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api.ringedToposCotangentDescendedMap_apply
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.adjunction_endpoint_transport

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans Bicategory

attribute [local instance] _root_.Child1

universe w

section DescendedMapApply

variable {C C' D D' E E' : Type w}
  [SmallCategory C] [SmallCategory C'] [SmallCategory D] [SmallCategory D']
  [SmallCategory E] [SmallCategory E']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
  {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
  {M : GrothendieckTopology E} {M' : GrothendieckTopology E'}
  {R : Sheaf J CommRingCat.{w}} {R' : Sheaf J' CommRingCat.{w}}
  {B : Sheaf K CommRingCat.{w}} {B' : Sheaf K' CommRingCat.{w}}
  {T : Sheaf M CommRingCat.{w}} {T' : Sheaf M' CommRingCat.{w}}
  (ε : RingedToposMorphism R B) (ε' : RingedToposMorphism R' B')
  (η : RingedToposMorphism R R')
  (p : RingedToposMorphism B B') (q : RingedToposMorphism T T')
  (F : RingedToposMorphism T B) (F' : RingedToposMorphism T' B')
  (e : RingedToposMorphism.Iso (ε.comp p) (η.comp ε'))
  (d : RingedToposMorphism.Iso (F.comp p) (q.comp F'))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]

/-- Postcomposition of the comparison on the total site induces
postcomposition of the descended comparison by derived direct image. -/
theorem cotangentTowerDescended_comp
    (v : ringedToposCotangentComplex.{w} (q.comp F') ⟶ ringedToposCotangentComplex.{w} F')
    (hv : ringedToposCotangentBaseChange F (q.comp F') (RingedToposMorphism.id _) p
      (d.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _))) ≫ v =
        ringedToposCotangentBaseChange F F' q p d) :
    ringedToposCotangentDescendedMap ε ε' η p (RingedToposMorphism.id _) F (q.comp F') e
      (d.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _))) ≫
      (unboundedTotalDirectImage ε').map v =
        ringedToposCotangentDescendedMap ε ε' η p q F F' e d := by
  rw [ringedToposCotangentDescendedMap_apply, ringedToposCotangentDescendedMap_apply]
  dsimp only
  rw [← Adjunction.homEquiv_naturality_right, Category.assoc, Category.assoc, hv]

end DescendedMapApply

/-- Conjugate the middle term by an isomorphism before applying a functor.
This transports the two squares with the prescribed outer comparisons. -/
theorem cotangentTowerComparison_push
    {C D : Type*} [Category* C] [Category* D] (W : C ⥤ D)
    {A B E L : C} {U X Y R : D}
    (ρ : X ⟶ U) (m : Y ⟶ W.obj L) (β : Y ⟶ R)
    (ζ : U ⟶ W.obj A) (f : A ⟶ B) (g : B ⟶ E) (r : W.obj E ⟶ R)
    (l : B ≅ L) (a : U ⟶ W.obj L)
    (hρ : IsIso ρ) (hm : IsIso m) (hζ : IsIso ζ) (hr : IsIso r)
    (ha : ζ ≫ W.map f ≫ W.map l.hom = a)
    (hb : m ≫ W.map (l.inv ≫ g) ≫ r = β)
    {goal : Prop}
    (k : ∀ (j : Y ⟶ W.obj B) (v : W.obj B ⟶ W.obj L),
      IsIso (ρ ≫ ζ) → IsIso j → IsIso r →
      j ≫ v = m →
      (ρ ≫ ζ) ≫ W.map f ≫ v = ρ ≫ a →
      j ≫ W.map g ≫ r = β → goal) : goal := by
  refine k (m ≫ W.map l.inv) (W.map l.hom) (by infer_instance)
    (by infer_instance) (by infer_instance) ?_ ?_ ?_
  · rw [Category.assoc, ← W.map_comp, l.inv_hom_id, W.map_id, Category.comp_id]
  · rw [Category.assoc, ha]
  · rw [Category.assoc, ← Category.assoc (W.map l.inv), ← W.map_comp, hb]

end HodgeAtoms.Stack
