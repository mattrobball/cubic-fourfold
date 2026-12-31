module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.projective_objects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_faithful
import HodgeAtoms.Nodes.«def».stack_layer.smooth_from_lifts.objects
import HodgeAtoms.Nodes.«def».stack_layer.smooth_from_lifts.finite_type
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.smooth_of_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.faithful_representable

/-! # Forgetting the map to projective space is smooth -/

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CategoryTheory.uliftCategory

/-- **Genus-zero stable maps to projective space are unobstructed over their curves.** For a variety
`Y` isomorphic to a projective space, the map from the stable maps to `Y` to the stack of prestable
curves is representable and smooth. -/
theorem PrestableTheory.CurveModel.p_smooth {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {T : PrestableTheory Y n β} (m : T.CurveModel) (r : ℕ)
    (hY : Nonempty (Y.over ≅
      Over.mk (ProjectiveSpace.toBase (Fin (r + 1)) (Spec (CommRingCat.of ℂ))))) :
    IsRepresentableWith (HoldsViaSome @Smooth) T.p := by
  let B : StackOver (Spec (CommRingCat.of ℂ)) := ⟨T.B, T.theory.b⟩
  obtain ⟨V, hV⟩ := T.theory.hB_dim.2.1
  have hVs : LocallyOfFiniteType (B.atlasStr V) := by
    have := hV
    infer_instance
  have : IsLocallyNoetherian V.U := LocallyOfFiniteType.isLocallyNoetherian (B.atlasStr V)
  obtain ⟨-, U, -, hU⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff _).mp T.theory.hFT
  obtain ⟨c⟩ := T.theory.valid.2.2.1
  have hstr : ∀ (S : Scheme.{0}) (x : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op S⟩),
      B.str ((T.p.app ⟨op S⟩).toFunctor.obj x) = (stableMapDMRealization Y n β).str x := by
    intro S x
    have : CategoryTheory.IsDiscrete ↑((schemeStack (Spec (CommRingCat.of ℂ))).toSchPseudofunctor.obj ⟨op S⟩) :=
      inferInstanceAs (CategoryTheory.IsDiscrete (ULift.{1} (Discrete (S ⟶ Spec (CommRingCat.of ℂ)))))
    have h1 := CategoryTheory.IsDiscrete.eq_of_hom ((c.hom.as.app ⟨op S⟩).toNatTrans.app x)
    exact congrArg (fun w : ULift.{1} (Discrete (S ⟶ Spec (CommRingCat.of ℂ))) => w.down.as) h1
  refine isRepresentableWith_smooth_of_object_lifts T.p
    (isRepresentableWith_of_faithful T.p T.theory.hM T.theory.hB fun b => PrestableTheory.p_faithful m b.unop) V
    (fun R => spaceRep_locallyOfFiniteType_of_smoothAtlas (M := stableMapDMRealization Y n β)
      (B := B) T.p hstr U hU V R) ?_
  intro A' A φ hφ β' hβ d _ x h
  exact m.exists_stableMap_lift_on_curve r hY φ hφ
    (fun {_} => isAlgClosed_residueField_of_locallyOfFiniteType ℂ (β' ≫ B.atlasStr V) inferInstance)
    d x h

end HodgeAtoms.Stack
