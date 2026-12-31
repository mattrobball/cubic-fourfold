module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_augmentation_lift_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cech_augmentation_slice_functor_of_lift

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- Quasi-coherence descends along the smooth relative Čech augmentation: a module on the small
étale site of `X` whose pullback to the total small étale site is quasi-coherent is itself
quasi-coherent. -/
@[blueprint "relative_cech_quasicoherent_of_pullback"]
theorem relativeCechIsQuasicoherentOfPullback
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (F : StackInGroupoids.Hom X S) (hF : IsRepresentableWith (fun _ _ _ => True) F)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : ((Sheaf.modulePullback.{u + 1} _ _
      (relativeCotangentAugmentation hS F hF a hX)).obj M).IsQuasicoherent) :
    M.IsQuasicoherent := by
  obtain ⟨⟨q⟩⟩ := hM
  obtain ⟨I, U, hU, j, s, hs⟩ :=
    relativeCechAugmentation_liftCover hS F hF a hX q.I q.X q.coversTop
  have h := fun i =>
    relativeCechAugmentation_sliceFunctor_of_lift hS F hF a hX M (q.X (j i)) (U i) (s i) (hs i)
  choose T hTcol hTunit hTN using h
  have hpres : ∀ i, Nonempty (M.over (U i)).Presentation := by
    intro i
    have := hTcol i
    obtain ⟨η⟩ := hTunit i
    obtain ⟨e⟩ := hTN i
    exact ⟨((q.presentation (j i)).map (T i) η).ofIsIso e.hom⟩
  let Q : M.QuasicoherentData :=
    { I := I, X := U, coversTop := hU, presentation := fun i => (hpres i).some }
  exact Q.isQuasicoherent

end HodgeAtoms.Stack
