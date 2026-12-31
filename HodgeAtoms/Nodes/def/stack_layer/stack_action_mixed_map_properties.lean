module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_localization_stratification_flat_pure_base_change
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom_descent
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_descent
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_regular_immersion
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The mixed map is a representable open immersion if the underlying map is. -/
private theorem representableOpenImmersion_stackActionMixedQuotientMap {S : Scheme.{u}}
    (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action)
    (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (hj : representableOpenImmersion _ _ (coherentActionUnderlyingMap G X A Y D f).left) :
    representableOpenImmersion _ _ (stackActionMixedQuotientMap G X A B P Y D f).left := by
  obtain ⟨k, t, sq, hlift⟩ := stackActionQuotientMap_unit_isTwoCartesian G X Y A D f
  have hq := representableOpenImmersion_of_isTwoCartesian_of_locallyLiftable sq hlift hj
  rw [stackActionMixedQuotientMap_eq]
  exact representableOpenImmersion_of_twoCartesian
    (stackActionMixedQuotientMapAlong_isTwoCartesian G X A _ Y D f) hq

/-- The mixed map is proper if the underlying map is. -/
private theorem isProperStack_stackActionMixedQuotientMap {S : Scheme.{u}}
    (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action)
    (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (hj : IsProperStack (coherentActionUnderlyingMap G X A Y D f).left) :
    IsProperStack (stackActionMixedQuotientMap G X A B P Y D f).left := by
  obtain ⟨k, t, sq, hlift⟩ := stackActionQuotientMap_unit_isTwoCartesian G X Y A D f
  have hq := isProperStack_of_isTwoCartesian_of_locallyLiftable sq hlift hj
  rw [stackActionMixedQuotientMap_eq]
  exact (IsProperStack.iff_representable _).2
    (isRepresentableWith_fst_of_isTwoCartesian
      (stackActionMixedQuotientMapAlong_isTwoCartesian G X A _ Y D f)
      ((IsProperStack.iff_representable _).1 hq))

/-- Geometric properties preserved by the mixed map for a fixed torsor. -/
@[blueprint "stack_action_mixed_map_properties"]
theorem stackActionMixedQuotientMap_properties {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action)
    (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B) :
    let Y₀ := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let j := coherentActionUnderlyingMap G X A Y D f
    let m := stackActionMixedQuotientMap G X A B P Y D f
    let p := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} Y₀.toBase (schemeStackMap P.E.hom)
    (IsProperStack j.left → IsProperStack m.left) ∧
    (∀ d, IsFlatMorphismDMStacks j.left → IsPureRelativeDimensionDMStacks j.left d →
      IsFlatMorphismDMStacks m.left ∧ IsPureRelativeDimensionDMStacks m.left d) ∧
    (representableOpenImmersion _ _ j.left → representableOpenImmersion _ _ m.left) ∧
    (IsRepresentableWith (HoldsViaSome @Flat) p →
      (∀ a : SmoothAtlas (stackActionMixedQuotient G Y D B P).X.toSchPseudofunctor,
        IsLocallyNoetherian a.U) →
      ∀ d, IsStackRegularClosedImmersionOfCodimension d j.left →
        IsStackRegularClosedImmersionOfCodimension d m.left) := by
  intro Y₀ j m p
  refine ⟨isProperStack_stackActionMixedQuotientMap G X Y A D f B P, ?_,
    representableOpenImmersion_stackActionMixedQuotientMap G X Y A D f B P, ?_⟩
  · intro d hflat hpure
    obtain ⟨k, t, sq, hlift⟩ := stackActionQuotientMap_unit_isTwoCartesian G X Y A D f
    have hqflat := isFlatMorphismDMStacks_of_isTwoCartesian_of_locallyLiftable sq hlift hflat
    have hqpure : IsPureRelativeDimensionDMStacks
        (stackActionQuotientMap G X Y A D f).left d := fun T t' =>
      ⟨exists_etale_atlas_of_isTwoCartesian_of_locallyLiftable sq hlift
          (fun W y => (hpure W y).1) T t', fun U p hE hS =>
        pureRelativeDimension_atlas_of_isTwoCartesian_of_locallyLiftable sq hlift d hpure
          T t' U p hE hS⟩
    have key : ∀ {C : StackOver S} (c : StackOver.Hom C (quotientStackOver G.X (Over.mk (𝟙 S)))),
        IsFlatMorphismDMStacks (stackActionMixedQuotientMapAlong G X A c Y D f).left ∧
          IsPureRelativeDimensionDMStacks
            (stackActionMixedQuotientMapAlong G X A c Y D f).left d := by
      intro C c
      obtain ⟨Q, hapex, -, hsnd⟩ := isTwoCartesian_swap
        (stackActionMixedQuotientMapAlong_isTwoCartesian G X A c Y D f)
      have h := twoCartesianSquare_snd_flat_pure Q hqflat hqpure
      obtain ⟨_, _, _, apex, fst, snd, comm, hQ⟩ := Q
      change apex = _ at hapex
      subst hapex
      cases eq_of_heq hsnd
      exact h
    simp only [m, stackActionMixedQuotientMap_eq]
    exact key _
  · exact isStackRegularClosedImmersion_stackActionMixedQuotientMap G X Y A D f B P

end HodgeAtoms.Stack
