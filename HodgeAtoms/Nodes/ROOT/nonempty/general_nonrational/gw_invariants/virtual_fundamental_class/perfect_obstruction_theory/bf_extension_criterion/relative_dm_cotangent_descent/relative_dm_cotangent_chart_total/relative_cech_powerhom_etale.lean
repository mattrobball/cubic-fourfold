module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.Tactic.Choose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.finite_wide_pullback_smooth_presentations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.space_rep_for_indexed_power

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The indexed power of a morphism of stacks in groupoids that is representable by
algebraic spaces with étale projections is again representable by algebraic spaces with
étale projections, for any finite indexing type. -/
@[blueprint "relative_cech_powerhom_etale"]
theorem relativeCechPowerHom_etale
    {F G : SchPseudofunctor.{u}} (f : F.StrongTrans G)
    (hf : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale) f)
    {I : Type} [Finite I] :
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale)
      (relativeCechPowerHom I f) := by
  have pow (H : SchPseudofunctor.{u}) (h : IsGroupoidValued H) :
      IsGroupoidValued (H.comp (catPower I)) := by
    intro T
    refine ⟨fun {x y} g => ?_⟩
    have : ∀ i, IsIso (g i) := fun i => (h T).all_isIso _
    refine ⟨fun i => inv (g i), ?_, ?_⟩
    · funext i
      exact IsIso.hom_inv_id (g i)
    · funext i
      exact IsIso.inv_hom_id (g i)
  refine ⟨pow F hf.1, pow G hf.2.1, ?_⟩
  intro T t
  obtain ⟨tests, _, assemble⟩ := spaceRepForIndexedPower f (I := I) T t
  choose R hR using fun i => hf.2.2 T (tests i)
  let : MorphismProperty.IsStableUnderComposition (@AlgebraicGeometry.Etale.{u}) :=
    (inferInstance : MorphismProperty.IsMultiplicative (@AlgebraicGeometry.Etale.{u})).toIsStableUnderComposition
  obtain ⟨hP, hsm⟩ := finiteWidePullbackPresentations (P := @AlgebraicGeometry.Etale)
    (T := T) (by infer_instance)
    (fun i => (R i).space) (fun i => (R i).toBase) (fun i => (R i).isAlgebraicSpace) hR
  obtain ⟨W, he⟩ := assemble R hP
  refine ⟨W, ?_⟩
  exact (congrArg (fun m : Over (yoneda.obj T) =>
    HoldsViaSome @AlgebraicGeometry.Etale m.hom) he).mpr hsm

end HodgeAtoms.Stack
