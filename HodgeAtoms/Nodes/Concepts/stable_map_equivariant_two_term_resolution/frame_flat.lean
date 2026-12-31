module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.unit.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pull_square

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.descent
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.comparisons
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_equalizer
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.group_square_flat
import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.linearization
import StacksFrontier.AlgebraicGeometry.Cohomology.KunnethLowDegree.DirectImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth

public noncomputable section
open CategoryTheory.Limits

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The module pullback along a representable flat morphism of Deligne–Mumford stacks preserves equalizers. -/
theorem framePullbackPreservesEqualizers
    {X Y : StackInGroupoids.{0}} (f : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hf : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) f) :
    PreservesLimitsOfShape WalkingParallelPair (dmModulePullback f hX hY) := by
  rw [dmModulePullback_def]
  have := (representableFlat_modulePullback_exact f hX hY hf).1
  infer_instance

variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{0}} {t : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (a : DmStackGroupAction (G := G) X t)
    (hp : IsDeligneMumford (groupSchemeActionProduct G ⟨X,t⟩).X)
    (ht : IsDeligneMumford (tripDom (G := G) t))

set_option backward.isDefEq.respectTransparency false in
/-- For a flat group acting on a Deligne–Mumford stack with Deligne–Mumford action products, projection, action and triple projection pullbacks preserve equalizers. -/
theorem frameActionPreservesEqualizers
    [AlgebraicGeometry.Flat G.hom] :
    let p := groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩
    PreservesLimitsOfShape WalkingParallelPair (dmModulePullback p hX hp) ∧
    PreservesLimitsOfShape WalkingParallelPair (dmModulePullback a.smul hX hp) ∧
    PreservesLimitsOfShape WalkingParallelPair (dmModulePullback (a.faceDrop.vcomp p) hX ht) := by
  intro p
  have hG : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) (groupToBase (G := G)) :=
    schemeStackMap_representableFlat G.hom
  refine ⟨framePullbackPreservesEqualizers p hX hp ?_,
    framePullbackPreservesEqualizers a.smul hX hp ?_,
    framePullbackPreservesEqualizers (a.faceDrop.vcomp p) hX ht ?_⟩
  · exact isRepresentableWith_fst_of_isTwoCartesian
      (isTwoCartesian_groupSchemeActionProjection (G := G) (toBaseX := t)) hG
  · exact isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_groupSchemeAction a) hG
  · dsimp only [p]
    rw [a.faceDrop_snd]
    exact twoFibreProductSnd_isRepresentableWith (gSqToS (G := G)) t
      (gSqToS_flat (G := G) inferInstance)

set_option backward.isDefEq.respectTransparency false in
/-- For an action over a field, the value of a functor equalizer at an object inherits a linearization whenever the two component maps intertwine the given linearizations. -/
theorem dmLinearizedFunctorEqualizer
    {K : Type} [Field K] {T : Over (Spec (CommRingCat.of K))} [GrpObj T]
    {Y : StackInGroupoids.{0}} {r : StackInGroupoids.Hom Y (schemeStack (Spec (CommRingCat.of K)))} (hM : IsDeligneMumford Y)
    (act : DmStackGroupAction (G := T) Y r)
    (hP : IsDeligneMumford (groupSchemeActionProduct T ⟨Y,r⟩).X)
    (hD : IsDeligneMumford (tripDom (G := T) r))
    {C : Type*} [Category C] {F H : C ⥤ SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))}
    (f g : F ⟶ H) (V : C) :
    let L := DmStackModuleLinearization (Spec (CommRingCat.of K)) T hM act hP hD
    let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor T ⟨Y,r⟩) hM hP
    let A := dmModulePullback act.smul hM hP
    ∀ (b : L (F.obj V)) (y : L (H.obj V)),
      P.map (f.app V) ≫ y.lin.hom = b.lin.hom ≫ A.map (f.app V) →
      P.map (g.app V) ≫ y.lin.hom = b.lin.hom ≫ A.map (g.app V) →
      Nonempty (L ((equalizer f g).obj V)) := by
  intro L P A b y hf hg
  have : AlgebraicGeometry.Flat T.hom := Stacks.KunnethLowDegree.flat_of_spec_field T.hom
  obtain ⟨hp',ha,hd⟩ := frameActionPreservesEqualizers hM act hP hD
  let ev := (evaluation C (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))).obj V
  let q := (equalizer.ι f g).app V
  have w : q ≫ f.app V = q ≫ g.app V := congr_app (equalizer.condition f g) V
  let k : IsLimit (Fork.ofι q w) :=
    isLimitForkMapOfIsLimit ev (equalizer.condition f g) (equalizerIsEqualizer f g)
  have : Mono q := mono_of_isLimit_fork k
  let D := dmModulePullback (act.faceDrop.vcomp (groupSchemeActionProjectionPseudofunctor T ⟨Y,r⟩)) hM hD
  have : Mono (D.map q) := mono_of_isLimit_fork (isLimitForkMapOfIsLimit D w k)
  exact dmLinearizedEqualizer hM act hP hD q (f.app V) (g.app V) w k b y
    (by infer_instance) (by infer_instance) hf hg

end HodgeAtoms
