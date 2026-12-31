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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.descended_paste
import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists.etale_to_stack_module.ringed_iso_formal
public section

namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory.Sheaf.RingedToposMorphism

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans Bicategory

attribute [local instance] _root_.Child1

universe w

section DescendedMapApply

variable {C C' D D' E E' : Type (w + 1)}
  [SmallCategory C] [SmallCategory C'] [SmallCategory D] [SmallCategory D']
  [SmallCategory E] [SmallCategory E']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
  {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
  {M : GrothendieckTopology E} {M' : GrothendieckTopology E'}
  {R : Sheaf J CommRingCat.{w + 1}} {R' : Sheaf J' CommRingCat.{w + 1}}
  {B : Sheaf K CommRingCat.{w + 1}} {B' : Sheaf K' CommRingCat.{w + 1}}
  {T : Sheaf M CommRingCat.{w + 1}} {T' : Sheaf M' CommRingCat.{w + 1}}
  (ε' : RingedToposMorphism R' B')
  (p : RingedToposMorphism B B') (q : RingedToposMorphism T T')
  (F : RingedToposMorphism T B) (F' : RingedToposMorphism T' B')
  [HasDerivedCategory.{w + 1} (SheafOfModules.{w + 1} (ringCatSheaf R))]
  [HasDerivedCategory.{w + 1} (SheafOfModules.{w + 1} (ringCatSheaf R'))]
  [HasDerivedCategory.{w + 1} (SheafOfModules.{w + 1} (ringCatSheaf B))]
  [HasDerivedCategory.{w + 1} (SheafOfModules.{w + 1} (ringCatSheaf B'))]

set_option backward.isDefEq.respectTransparency false in
/-- Cancel change of rings directly on a total site. Only the receiving chart needs an augmentation. -/
theorem bigJFixed_cancel_base
    {C₀ : Type (w + 1)} [SmallCategory C₀] {J₀ : GrothendieckTopology C₀}
    {B₀ : Sheaf J₀ CommRingCat.{w + 1}}
    [HasDerivedCategory.{w + 1} (SheafOfModules.{w + 1} (ringCatSheaf B₀))]
    (ε₀ : RingedToposMorphism R' B₀) (η₀ : RingedToposMorphism R' R')
    (p₀ : RingedToposMorphism B₀ B') (F₀ : RingedToposMorphism T B₀)
    (e₀ : RingedToposMorphism.Iso (ε₀.comp p₀) (η₀.comp ε'))
    (d : RingedToposMorphism.Iso (F₀.comp p₀) (F.comp p))
    (u : RingedToposMorphism.Iso (F.comp p) (q.comp F'))
    (v : RingedToposMorphism.Iso (F₀.comp p₀) (q.comp F'))
    (hv : d.trans u = v)
    {L : DerivedCategory.{w + 1} (SheafOfModules.{w + 1} (ringCatSheaf R'))}
    (r : L ⟶ (ringedToposTotalLeftPullback R' R' η₀).obj
      ((unboundedTotalDirectImage ε₀).obj (ringedToposCotangentComplex.{w + 1} F₀)))
    [IsIso r]
    {V : DerivedCategory.{w + 1} (SheafOfModules.{w + 1} (ringCatSheaf R'))}
    (D₁ : V ⟶ L)
    (i : V ⟶ (unboundedTotalDirectImage ε').obj
      ((ringedToposTotalLeftPullback B B' p).obj (ringedToposCotangentComplex.{w + 1} F))) :
    let δ := ringedToposIsoSymm (RingedToposMorphism.leftUnitor (F.comp p))
    let N := ringedToposCotangentDescendedMap ε₀ ε' η₀ p₀ q F₀ F' e₀ v
    let A := r ≫ ringedToposCotangentDescendedMap ε₀ ε' η₀ p₀ (RingedToposMorphism.id _)
      F₀ (F.comp p) e₀ (d.trans δ)
    IsIso A → IsIso N →
    D₁ ≫ r ≫ N = i ≫ (unboundedTotalDirectImage ε').map
      (ringedToposCotangentBaseChange.{w + 1} F F' q p u) →
    i ≫ (unboundedTotalDirectImage ε').map
      (ringedToposCotangentBaseChange.{w + 1} F (F.comp p) (RingedToposMorphism.id _) p δ) =
      D₁ ≫ A := by
  intro δ N A hA hN hD
  obtain ⟨hk,hh⟩ := bigJFixed_square_paste F p (F.comp p) q F' (RingedToposMorphism.Iso.refl _) u
  rw [ringedIso_refl_trans, ringedIso_refl_trans] at hh
  obtain ⟨_,hr⟩ := bigJFixed_descended_paste ε₀ ε' η₀ p₀ q F₀ F' e₀ (F.comp p) d u
  rw [hv] at hr
  let k := (inverseImageTwoMorphismComparison u.toGeometricIso).hom.app T ≫
    (inverseImageCompositionComparison q.geometric F'.geometric).hom.app T ≫
    (ringedInverseImage F'.geometric).map q.structureMap
  let m := (unboundedTotalDirectImage ε').map
    (cotangentIdentityChange (F.comp p).structureMap F'.structureMap k hk)
  have hb : ringedToposCotangentBaseChange.{w + 1} F (F.comp p) (RingedToposMorphism.id _) p δ ≫
      cotangentIdentityChange (F.comp p).structureMap F'.structureMap k hk =
      ringedToposCotangentBaseChange.{w + 1} F F' q p u := by
    rw [ringedToposCotangentBaseChange_def, ringedToposCotangentBaseChange_def]
    exact ringedToposCotangentMap_postcomp F.structureMap (F.comp p).structureMap F'.structureMap p
      _ k _ _ hk _ hh
  have right : A ≫ m = r ≫ N := by
    unfold A
    rw [Category.assoc]
    exact congrArg (r ≫ ·) hr
  have hi : IsIso (A ≫ m) := by rw [right]; infer_instance
  have hm := IsIso.of_isIso_comp_left A m
  apply (cancel_mono m).mp
  rw [Category.assoc, Category.assoc, right, hD]
  unfold m
  rw [← CategoryTheory.Functor.map_comp, hb]

end DescendedMapApply
end HodgeAtoms
