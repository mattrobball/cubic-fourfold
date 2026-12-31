module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic
import StacksFrontier.AlgebraicGeometry.Crystalline.FirstOrderIdealAffine.BaseChangeSplitting
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_transition_morphisms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1

import StacksFrontier.CategoryTheory.Sites.Cohomology.Slice.RestrictionOfComplexes

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Isomorphisms of derived modules are detected on the slices over all objects. -/
theorem isIso_of_sliceProjectionStd_map
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ y, (K.over y).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [∀ y, HasWeakSheafify (K.over y) AddCommGrpCat.{u}]
    [∀ y, (K.over y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (S : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf S))]
    [∀ y, HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf (S.over y)))]
    {P Q : DerivedCategory (SheafOfModules.{u} (ringCatSheaf S))} (f : P ⟶ Q)
    (h : ∀ y, IsIso ((Sheaf.ringedToposTotalLeftPullback S (S.over y)
      (sliceProjectionStd S y)).map f)) : IsIso f := by
  apply (DerivedCategory.isIso_iff _ f).mpr
  intro n
  apply Stacks.SheafOfModules.isIso_of_isIso_val_app
  intro V
  let y := V.unop
  let : HasDerivedCategory.{u} (SheafOfModules.{u} ((ringCatSheaf S).over y)) :=
    inferInstanceAs (HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf (S.over y))))
  let := (sliceModuleRestriction_exact (ringCatSheaf S) y).1.1
  let := (sliceModuleRestriction_exact (ringCatSheaf S) y).1.2
  let B := SheafOfModules.overFunctor.{u} (ringCatSheaf S) y
  have : B.Additive := Stacks.Root.SheafOfModules.overFunctor_additive (ringCatSheaf S) y
  let e := totalLeftPullback_exactIso S (S.over y) (sliceProjectionStd S y) B
    (sliceProjectionStd_modulePullbackIso S y)
  have hm : IsIso (B.mapDerivedCategory.map f) := (NatIso.isIso_map_iff e f).mp (h y)
  have : IsIso (B.map ((DerivedCategory.homologyFunctor _ n).map f)) :=
    (Stacks.CategoryTheory.Functor.isIso_homologyFunctor_map_mapDerivedCategory_map_iff
      B f n).mp ((DerivedCategory.isIso_iff _ (B.mapDerivedCategory.map f)).mp hm n)
  exact Stacks.SheafOfModules.isIso_val_app_of_isIso
    (B.map ((DerivedCategory.homologyFunctor _ n).map f)) (op (Over.mk (𝟙 y)))

end HodgeAtoms.Stack
