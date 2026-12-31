module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped TensorProduct Classical Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The point map of a vertical composite is the composite of the point maps. -/
theorem stackPointsMap_vcomp_apply {X Y Z : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (ψ : StackInGroupoids.Hom Y Z)
    (y : dmFiniteTypeProperStacks.points X) :
    stackPointsMap (φ.vcomp ψ) y = stackPointsMap ψ (stackPointsMap φ y) := by
  have h := stackPointsMap_comp_of_iso φ ψ (φ.vcomp ψ) (Iso.refl _)
  exact (congrFun h y).symm

/-- A stack morphism with a two-sided inverse up to vertical composition has
surjective point map. -/
theorem stackPointsMap_surjective_of_vcomp_id {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (ψ : StackInGroupoids.Hom Y X)
    (h : ψ.vcomp φ =
      Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor) :
    Function.Surjective (stackPointsMap φ) := by
  intro y
  refine ⟨stackPointsMap ψ y, ?_⟩
  calc stackPointsMap φ (stackPointsMap ψ y)
      = stackPointsMap (ψ.vcomp φ) y := (stackPointsMap_vcomp_apply ψ φ y).symm
    _ = y := by
        rw [h]
        exact congrFun (stackPointsMap_id Y) y

/-- The identity morphism of schemes induces the identity strong transformation of its stack. -/
theorem schemeStackMap_id_eq {X : Scheme.{u}} :
    schemeStackMap (𝟙 X) =
      Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor := by
  rw [schemeStackMap_def, yoneda.map_id]
  apply strongTrans_eq_of_pt
  intro Y x
  rfl

/-- The scheme point of a scheme morphism is the identity-chart point of its image. -/
theorem schemeStackMap_ofScheme_id {X Y : Scheme.{u}} (φS : X ⟶ Y) (s : X) :
    StackPoints.ofScheme (schemeStackMap φS) s =
      StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack Y).toSchPseudofunctor)
        (φS s) := by
  have h1 : schemeStackMap φS =
      (Pseudofunctor.ofPresheafMap (yoneda.map φS)).vcomp
        (𝟙 (schemeStack Y).toSchPseudofunctor) := by
    rw [schemeStackMap_def]
    apply strongTrans_eq_of_pt
    intro Y' x
    rfl
  rw [h1]
  exact StackPoints.ofScheme_precomp _ _ _

/-- The range of the point map of a morphism of schemes is the image of its range. -/
theorem range_stackPointsMap_schemeStackMap {X Yₛ : Scheme.{u}} (f : X ⟶ Yₛ) :
    Set.range (stackPointsMap (schemeStackMap f)) =
      StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack Yₛ).toSchPseudofunctor) ''
        Set.range f := by
  have hid : Pseudofunctor.ofPresheafMap (yoneda.map (𝟙 X)) =
      Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor :=
    (schemeStackMap_def (𝟙 X)).symm.trans schemeStackMap_id_eq
  have hkey : ∀ x0 : X, stackPointsMap (schemeStackMap f)
        (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor) x0) =
      StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack Yₛ).toSchPseudofunctor) (f x0) := by
    intro x0
    have step1 : stackPointsMap (schemeStackMap f)
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor) x0) =
        StackPoints.ofScheme
          ((Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor).vcomp
            (schemeStackMap f)) x0 :=
      stackPointsMap_ofScheme_comp _ _ _
    have step2 : StackPoints.ofScheme
          ((Pseudofunctor.ofPresheafMap (yoneda.map (𝟙 X))).vcomp
            (schemeStackMap f)) x0 =
        StackPoints.ofScheme (schemeStackMap f) ((𝟙 X) x0) :=
      StackPoints.ofScheme_precomp (schemeStackMap f) (𝟙 X) x0
    rw [hid] at step2
    exact step1.trans (step2.trans (schemeStackMap_ofScheme_id f ((𝟙 X) x0)))
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨x0, rfl⟩ := (isHomeomorph_stackPointsOfScheme_id X).bijective.surjective x
    exact ⟨f x0, ⟨x0, rfl⟩, (hkey x0).symm⟩
  · rintro ⟨zx, ⟨x0, rfl⟩, rfl⟩
    exact ⟨StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor) x0, hkey x0⟩

/-- The chosen continuous point map of a stack morphism equals its point map. -/
theorem choose_exists_continuous_points_map_mk_eq {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (y : dmFiniteTypeProperStacks.points X) :
    Classical.choose (exists_continuous_points_map_mk φ) y = stackPointsMap φ y := by
  induction y using Quot.ind with
  | _ a =>
    exact ((Classical.choose_spec (exists_continuous_points_map_mk φ)).2 a).trans
      (stackPointsMap_mk φ a.S a.isSpecOfField a.x).symm

end HodgeAtoms.Stack
