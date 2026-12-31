module

import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.coherent_slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.slice_comparison_unique

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.paste_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.fibre_product_lift
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair

public section

open CategoryTheory AlgebraicGeometry Bicategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Extend the comparison after inserting the extra marked point. -/
theorem forgettingCone_insert {S : Scheme.{0}}
    {F G B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (q : F ⟶ G) (a : G ⟶ B) (p : F ⟶ B) (P : sliceExtension F ⟶ sliceExtension B)
    (i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F))
    (j : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G))
    (k : B ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension B))
    (hi : IsSliceInclusion.{1, 0, 0, 1} F i) (hj : IsSliceInclusion.{1, 0, 0, 1} G j)
    (hk : IsSliceInclusion.{1, 0, 0, 1} B k)
    (ip : i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft P ≅ p ≫ k)
    (θ : q ≫ a ≅ p) :
    Nonempty (sliceExtensionMap q ≫ sliceExtensionMap a ≅ P) := by
  obtain ⟨u⟩ := IsCoherentSliceComparison.nonempty_sliceInclusion_iso hj hk a
    (sliceExtensionMap a) (sliceMap_isCoherentSliceComparison a)
  obtain ⟨v⟩ := sliceExtensionMap_paste_inclusion q a (sliceExtensionMap a) i j k hi hj u
  exact ⟨strongTransIsoOfSliceRestriction hi (v ≪≫ whiskerRightIso θ k ≪≫ ip.symm)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Bundle the extended insertion over the given presentations of the two bases. -/
theorem forgettingSlice_over {S : Scheme.{0}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (a : F ⟶ H) :
    let X := StackOver.ofSlice F hFG hFS
    let Y := StackOver.ofSlice H hHG hHS
    ∀ (x : StackInGroupoids.Hom X.X (schemeStack S))
      (y : StackInGroupoids.Hom Y.X (schemeStack S)),
      x = X.toBase → y = Y.toBase →
      ∃ i : StackOver.Hom (⟨X.X, x⟩ : StackOver S) ⟨Y.X, y⟩,
        i.left = sliceExtensionMap a ∧
        Nonempty ((i.left ≫ y : X.X.toSchPseudofunctor ⟶
          (schemeStack S).toSchPseudofunctor) ≅ x) := by
  intro X Y x y hx hy
  subst x y
  let i := StackOver.ofSliceMap hFG hHG hFS hHS a
  exact ⟨i, StackOver.ofSliceMap_left hFG hHG hFS hHS a, ⟨eqToIso i.w⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The two identities induced by the reflexive realization equalities preserve
the verticality of the total comparison. -/
theorem forgettingSlice_padded {S : Scheme.{0}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (a : F ⟶ H) :
    ∃ e : Pseudofunctor.CoGrothendieck.map
        (𝟙 (sliceExtension F) ≫ sliceExtensionMap a ≫ 𝟙 (sliceExtension H)) ⋙
          sliceExtensionTotalComparison H ≅
        sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map a,
      ∀ x, (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F).obj x).base) (e.hom.app x) := by
  have hr (K L : SchPseudofunctor.{0}) (b : K ⟶ L) : b ≫ 𝟙 L = b := by
    refine cat_strongTrans_ext (fun V => rfl) fun f x => heq_of_eq ?_
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.id_naturality_hom_app]
    exact Category.comp_id ((b.naturality f).hom.toNatTrans.app x)
  rw [strongTrans_id_comp_eq, hr, ← StackOver.ofSliceMap_left hFG hHG hFS hHS a]
  exact StackOver.ofSliceMap_comparison hFG hHG hFS hHS a

end HodgeAtoms.Stack
