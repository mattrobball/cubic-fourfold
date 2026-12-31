module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A flat morphism of schemes induces a morphism of scheme stacks representable by algebraic
spaces whose projections are flat. -/
@[blueprint "flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat"]
theorem schemeStackMap_representableFlat {Y X : Scheme.{u}} (r : Y ⟶ X) [Flat r] :
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) (schemeStackMap r) := by
  have hgpd : ∀ W : Scheme.{u}, IsGroupoidValued (schemeStack W).toSchPseudofunctor :=
    fun W T => isGroupoid (yoneda.obj W) T
  refine ⟨hgpd Y, hgpd X, fun T t => ?_⟩
  let g : T ⟶ X := yoneda.preimage (homOfStrongTrans t)
  have hg : yoneda.map g = homOfStrongTrans t := yoneda.map_preimage _
  have hr_hom : homOfStrongTrans (schemeStackMap r) = yoneda.map r := by
    ext b x
    rfl
  have hp : IsPullback (yoneda.map (Limits.pullback.fst r g))
      (yoneda.map (Limits.pullback.snd r g))
      (homOfStrongTrans (schemeStackMap r)) (homOfStrongTrans t) := by
    rw [hr_hom, ← hg]
    exact (IsPullback.of_hasPullback r g).map yoneda
  obtain ⟨R, he, htoBase⟩ := exists_spaceRep_toBase_eq
    (X := AlgSpace.ofScheme.obj Y) (Y := AlgSpace.ofScheme.obj X)
    (m := schemeStackMap r) (t := t)
    (IsAlgebraicSpace.yoneda_obj (Limits.pullback r g)) hp
  let e : yoneda.obj (Limits.pullback r g) ≅ R.space := (eqToIso he).symm
  let π : EtalePresentation R.space :=
    ⟨Limits.pullback r g, e.hom, (EtaleAtlas.of_isIso (𝟙 _)).comp_iso e⟩
  refine ⟨R, π, ?_⟩
  have hcomp : π.a ≫ R.toBase = yoneda.map (Limits.pullback.snd r g) := by
    rw [htoBase]
    simp [π, e]
  change Flat (yoneda.preimage (π.a ≫ R.toBase))
  rw [hcomp, yoneda.preimage_map]
  infer_instance

end HodgeAtoms.Stack
