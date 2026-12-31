module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.stack_points_equivalence_homeomorph
public import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.quasi_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack TauCeti.AlgebraicGeometry.Spaces

set_option backward.isDefEq.respectTransparency false

/-- A scheme projection in a two-cartesian test square is closed when the corresponding projection of stack point spaces is closed. -/
theorem qrrProperTestPoints {Z A : StackInGroupoids.{0}} {X Yₛ : Scheme.{0}}
    (p : StackInGroupoids.Hom Z A) (t : StackInGroupoids.Hom (schemeStack Yₛ) A)
    (a : StackInGroupoids.Hom (schemeStack X) Z) (f : X ⟶ Yₛ)
    (hc : IsTwoCartesian a (schemeStackMap f) p t)
    (h : @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack p t))
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack Yₛ))
      (stackPointsMap (X := twoFibreProductStack p t) (Y := schemeStack Yₛ)
        (TauCeti.Stack.twoFiberProduct.snd.{1,0} p t))) : IsClosedMap f := by
  obtain ⟨cell, he⟩ := hc.exists_lift_isEquivalence
  let L := TauCeti.Stack.twoFiberProduct.lift.{1,0} p t a (schemeStackMap f) cell
  have : ∀ b, (L.app b).toFunctor.IsEquivalence := fun b => he b.as
  obtain ⟨j, η, ε⟩ := existsStrongTransQuasiInverse_of_app_isEquivalence L
  obtain ⟨H,hH⟩ := closedStackPointsEquivalenceHomeomorph (X := schemeStack X)
    (Y := twoFibreProductStack p t) L j η ε
  let π := TauCeti.Stack.twoFiberProduct.snd.{1,0} p t
  have hπ := stackPointsMap_comp_of_iso (X := schemeStack X) (Y := twoFibreProductStack p t)
    (Z := schemeStack Yₛ) L π (schemeStackMap f)
    (TauCeti.Stack.twoFiberProduct.liftCompSnd p t a (schemeStackMap f) cell)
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
  let u := IsHomeomorph.homeomorph _ (isHomeomorph_stackPointsOfScheme_id X)
  let v := IsHomeomorph.homeomorph _ (isHomeomorph_stackPointsOfScheme_id Yₛ)
  let P := stackPointsMap (X := twoFibreProductStack p t) (Y := schemeStack Yₛ) π
  have eq : ⇑f = v.symm ∘ P ∘ H ∘ u := by
    funext x
    apply v.injective
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
    rw [hH]
    exact ((congrFun hπ (u x)).trans (hkey x)).symm
  rw [eq]
  let _ : ∀ D : StackInGroupoids.{0}, TopologicalSpace (dmFiniteTypeProperStacks.points D) :=
    dmFiniteTypeProperStacks.pointsTopology
  exact v.symm.isClosedMap.comp (h.comp (H.isClosedMap.comp u.isClosedMap))

/-- A scheme representing the base change of a proper DM morphism to a noetherian affine test maps properly to the test. -/
theorem qrrProperTestScheme {X Z : StackOver (Spec (CommRingCat.of ℂ))}
    (hX : IsSeparatedDMFiniteType X) (hZ : IsSeparatedDMFiniteType Z)
    (i : StackOver.Hom Z X) (hi : IsProperMorphismDMStacks hZ hX i)
    (U : Scheme.{0}) [IsAffine U] [IsLocallyNoetherian U]
    (t : StackInGroupoids.Hom (schemeStack U) X.X) (R : SpaceRep i.left t)
    (V : Scheme.{0}) (e : yoneda.obj V ≅ R.space) [Mono R.toBase] :
    IsProper (yoneda.preimage (e.hom ≫ R.toBase)) := by
  let g := yoneda.preimage (e.hom ≫ R.toBase)
  have hg : yoneda.map g = e.hom ≫ R.toBase := yoneda.map_preimage _
  have : Mono (yoneda.map g) := by rw [hg]; infer_instance
  have : Mono g := yoneda.mono_of_mono_map inferInstance
  have hp := (IsProperMorphismDMStacks.iff_stackPointsMap hZ hX i).mp hi
  have hl : LocallyOfFiniteType g := spaceRep_locallyOfFiniteType i.left t R e (hp.2.1 U t)
  have hc := spaceRep_isTwoCartesian i.left t R e
  have hu : UniversallyClosed g := by
    constructor
    intro W T b s k sq
    have hs := schemePullbackIsTwoCartesian sq.flip
    have ht := isTwoCartesian_paste_left hc hs rfl rfl
    exact qrrProperTestPoints i.left ((schemeStackMap s).vcomp t) _ k ht
      (hp.2.2.2 T ((schemeStackMap s).vcomp t))
  exact { toIsSeparated := inferInstance, toUniversallyClosed := hu, toLocallyOfFiniteType := hl }

end HodgeAtoms
