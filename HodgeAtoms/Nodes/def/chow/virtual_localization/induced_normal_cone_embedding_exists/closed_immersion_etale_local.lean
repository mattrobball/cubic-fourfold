module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_etale_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_poset_descend_closed_immersion_etale_descent
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty

/-!
# Closed immersions of stacks are étale-local on test schemes
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A morphism of stacks is a closed immersion if every test scheme of the target has an étale
cover on whose members the pullback is represented by a closed immersion. -/
@[blueprint "closed_immersion_etale_local"]
theorem isClosedImmersion_of_etaleLocal {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    (h : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y),
      ∃ (W : T → Scheme.{u}) (hW : ∀ x : T, W x ⟶ T), (∀ x, Etale (hW x)) ∧
        (∀ x : T, ∃ w : W x, hW x w = x) ∧
        ∀ x : T, ∃ R : SpaceRep f ((schemeStackMap (hW x)).vcomp t),
          MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R.toBase) :
    Stack.IsClosedImmersion f := by
  refine ⟨X.isGroupoid, Y.isGroupoid, fun T t => ?_⟩
  obtain ⟨W, hW, hEt, hsurj, hrep⟩ := h T t
  have hq_etale : ∀ x : T, IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap (hW x)) :=
    fun x => by
      have := hEt x
      exact schemeStackMap_representableEtale (hW x)
  have hq_joint : ∀ z : T, ∃ (x : T)
      (R : SpaceRep (schemeStackMap (hW x)) (Pseudofunctor.StrongTrans.id _))
      (y : Points R.space), Points.map R.toBase y = schemePoint T z := by
    intro z
    obtain ⟨w, hw⟩ := hsurj z
    have hhom : homOfStrongTrans (schemeStackMap (hW z)) = yoneda.map (hW z) := by
      ext b x
      rfl
    have hid : homOfStrongTrans
        (Pseudofunctor.StrongTrans.id (Pseudofunctor.ofPresheaf (yoneda.obj T))) =
        𝟙 (yoneda.obj T) := by
      ext b y
      rfl
    have hp : IsPullback (𝟙 (yoneda.obj (W z))) (yoneda.map (hW z))
        (homOfStrongTrans (schemeStackMap (hW z)))
        (homOfStrongTrans (Pseudofunctor.StrongTrans.id _)) := by
      rw [hhom, hid]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    obtain ⟨R, e, htoBase⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj (W z)) (Y := AlgSpace.ofScheme.obj T)
      (m := schemeStackMap (hW z))
      (t := Pseudofunctor.StrongTrans.id _)
      (IsAlgebraicSpace.yoneda_obj (W z)) hp
    refine ⟨z, R, Points.map (eqToHom e.symm) (schemePoint (W z) w), ?_⟩
    have hcomp : (eqToHom e.symm ≫ R.toBase : yoneda.obj (W z) ⟶ yoneda.obj T) =
        yoneda.map (hW z) := by
      rw [htoBase, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact (pointsMap_comp _ _ _).symm.trans
      ((congrArg (fun q : yoneda.obj (W z) ⟶ yoneda.obj T => Points.map q (schemePoint (W z) w))
        hcomp).trans ((schemePoint_map (hW z) w).trans (congrArg (schemePoint T) hw)))
  obtain ⟨R⟩ := spaceRep_descends_etale_local (F := X) (G := Y) f t W
    (fun x => schemeStackMap (hW x)) hq_etale hq_joint
    (fun x => (hrep x).elim fun R₃ _ => ⟨R₃⟩)
  have hCI : ∀ x : T, MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
      (pullback.snd R.toBase (yoneda.map (hW x))) := by
    intro x
    have hx := hrep x
    rw [schemeStackMap_def] at hx
    obtain ⟨R₃, hP₃⟩ := hx
    obtain ⟨e, he⟩ := qcqs_representation_base_change_iso
      X.isGroupoid Y.isGroupoid f t (hW x) R R₃
    have : MorphismProperty.RespectsIso
        (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion) :=
      MorphismProperty.relative_respectsIso _
    rw [← he]
    exact MorphismProperty.RespectsIso.precomp _ e.hom _ hP₃
  refine ⟨R, IntrinsicConeDescent.closedImmersion_of_etaleLocal_presheaf R.isAlgebraicSpace
    (Scheme.Cover.mkOfCovers (P := @Etale) T W hW
      (fun z => ⟨z, (hsurj z).choose, (hsurj z).choose_spec⟩) hEt) ?_⟩
  intro x
  exact hCI x

end HodgeAtoms.Stack
