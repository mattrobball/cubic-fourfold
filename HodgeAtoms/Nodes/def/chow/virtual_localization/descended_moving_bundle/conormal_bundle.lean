module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.lies_over
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.ambient
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
import Oka.AlgebraicGeometry.Modules.Tilde
import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.RingTheory.Nagata
import TauCeti.Topology.Sheaves.Cohomology.Instances
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- The morphism of stacks over the field underlying an equivariant map from the trivial action. -/
abbrev trivialActionUnderlyingMap {k : Type u} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (X : AffineEquivariantDMStack k 1)
    (α : (trivialCoherentAction (yonedaGrp.obj
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val).action ⟶ X.action.action) :
    StackOver.Hom (OnBase F) X.toStackOver :=
  coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
    F (trivialCoherentAction _ F.val) X.stack X.action α

set_option genInjectivity false in
set_option genSizeOf false in
/-- Let `T'` act trivially on `F`, let `α : F ⟶ X` be equivariant over `i`, let `M` be a
`T'`-linearized module on `F` and `h : M ⟶ i^*Ω_{X/k}`. A descended conormal bundle is a finite
locally free module `N` on `[F/T']` whose dual pulls back to `M` with its linearization, with a
surjection `q` from the dual of `N` to the conormal sheaf of `[F/T'] ⟶ [X/T']` whose composite with
the conormal differential is `h`. -/
@[blueprint "descended_conormal_bundle"]
structure DescendedConormalBundle {k : Type u} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : AffineEquivariantDMStack k 1)
    (α : (trivialCoherentAction (yonedaGrp.obj
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val).action ⟶ X.action.action)
    (M : DifferentialStackModules (OnBase F).X)
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))).X (OnBase F))
        hF.1 (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))) (OnBase F) hF.1)).obj M ≅
      (dmModulePullback (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))) F).smul
        hF.1 (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))) (OnBase F) hF.1)).obj M)
    (h : M ⟶ (dmModulePullback (trivialActionUnderlyingMap F X α).left X.isDM.1 hF.1).obj
      (dmBaseDifferentials X.isDM.1 X.toStackOver.toBase)) where
  /-- The module `N` on `[F/T']`. -/
  bundle : StackFiniteLocallyFreeModule
    (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
      F (trivialCoherentAction _ F.val)).X
  /-- The dual of its pullback to `F` is `M`. -/
  identification : (SheafOfModules.restrictScalars
      (structureSheafComparison (OnBase F).X).hom).obj
    (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
      (stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
        F (trivialCoherentAction _ F.val)).left (stackFiniteLocallyFree_dual bundle))) ≅ M
  /-- The linearization of `M` is the one given by the descent to `[F/T']`. -/
  linearization : IsLabelledQuotientModuleLinearization
    (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
    (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1)))
    (splitTorusOverSpecIso k (ULift.{u} (Fin 1))) hF.1
    (groupSchemeActionProduct_isDeligneMumford
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1)))
      (OnBase F) hF.1)
    (stackFiniteLocallyFree_dual bundle) M identification lin
  /-- The surjection from the dual of `N` to the conormal sheaf of `[F/T'] ⟶ [X/T']`. -/
  conormal : StackConormalSurjection
    (stackActionQuotientMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
      F X.stack (trivialCoherentAction _ F.val) X.action α).left bundle
  /-- Followed by the conormal differential it is `h`. -/
  conormal_over : ConormalSurjectionLiesOver (i := (trivialActionUnderlyingMap F X α).left)
    (hF := hF.1) (hX := X.isDM.1)
    (stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
      F (trivialCoherentAction _ F.val)).left
    (stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
      X.stack X.action).left
    conormal X.toStackOver.toBase identification h

end HodgeAtoms
