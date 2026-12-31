module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.dm_stack_specialization_chart_witness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.dm_stack_base_change_atlas_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_point_of_scheme_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Flat morphisms of separated finite-type Deligne-Mumford stacks over a
scheme induce generalizing maps on point spaces. Scheme-level going-down
(`AlgebraicGeometry.Flat.generalizingMap`) applied to an étale scheme atlas of
a base change through a scheme chart witnessing the generization. Step of
`cartesian_generic_fibre_lift_generization`.
The separated and finite-type hypotheses are needed: for absolute
Deligne-Mumford stacks the claim is false, e.g. the étale atlas
`A^1 ⟶ [A^1 / ℤ]` (with `ℤ` acting by translations) is flat in the native
sense but its point map is not generalizing. -/
@[blueprint "flat_morphism_dm_stacks_generalizingMap"]
theorem flat_morphism_dm_stacks_generalizingMap {B : Scheme.{u}} (X Y : StackOver B)
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackInGroupoids.Hom X.X Y.X) (hf : IsFlatMorphismDMStacks f) :
    @GeneralizingMap _ _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (dmFiniteTypeProperStacks.pointsTopology Y.X) (stackPointsMap f) := by
  intro x y hy
  obtain ⟨T, t, η, ξ, hηξ, htη, htξ⟩ := dmStack_specialization_chart_witness Y hY hy
  obtain ⟨U, p, u, hpE, hpS, hgu, hpx⟩ :=
    dmStack_baseChange_atlas_point hX.1 hY.1 f t ξ x htξ.symm
  -- The scheme morphism underlying `p` followed by the second projection.
  set g : U ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U)
    (Y := yoneda.obj T)
    (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))) with hg
  have hflat : Flat g := hf T t U p hpE hpS
  have hgen : GeneralizingMap (⇑g) := @Flat.generalizingMap _ _ g hflat
  obtain ⟨u', hu', hgu'⟩ := hgen (show η ⤳ g u by rw [hgu]; exact hηξ)
  refine ⟨dmFiniteTypeProperStacks.pointOfScheme X.X U
    (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t)) u', ?_, ?_⟩
  · -- The lifted point specializes to the point over `u`, which is `x`.
    have h1 := stackPoint_ofScheme_specializes
      (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t)) hu'
    rw [dmFiniteTypeProperStacks_pointOfScheme] at hpx
    rw [hpx] at h1
    rw [dmFiniteTypeProperStacks_pointOfScheme]
    exact h1
  · -- Its image in `Y` is the point of the chart `t` at `g u' = η`, hence `y`.
    have ofScheme_eq_of_iso : ∀ {Z : StackInGroupoids.{u}}
        {a b : StackInGroupoids.Hom (schemeStack U) Z}
        (e : @Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory a b) (s : U),
        StackPoints.ofScheme a s = StackPoints.ofScheme b s := by
      intro Z a b e s
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj,
        StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
      refine Quot.sound ⟨Spec (U.residueField s),
        ⟨U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId
          (.mk (op (Spec (U.residueField s)))))).app _ ≪≫
        (Z.toSchPseudofunctor.map (U.fromSpecResidueField s).op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (CategoryTheory.Pseudofunctor.StrongTrans.isoApp e
            (.mk (op U)))).app _) ≪≫
        (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId
          (.mk (op (Spec (U.residueField s)))))).symm.app _
    have step1 : stackPointsMap f (StackPoints.ofScheme
        (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t)) u') =
        StackPoints.ofScheme
          ((p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t)).vcomp f) u' :=
      stackPointsMap_ofScheme_comp _ _ _
    have step2 : StackPoints.ofScheme
          ((p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t)).vcomp f) u' =
        StackPoints.ofScheme
          ((p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)).vcomp t) u' := by
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj,
        StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
      refine Quot.sound ⟨Spec (U.residueField u'),
        ⟨U.residueField u', Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId
          (.mk (op (Spec (U.residueField u')))))).app _ ≪≫
        (Y.X.toSchPseudofunctor.map (U.fromSpecResidueField u').op.toLoc).toFunctor.mapIso
          (((p.app (.mk (op U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)).iso) ≪≫
        (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId
          (.mk (op (Spec (U.residueField u')))))).symm.app _
    have step3 : StackPoints.ofScheme
          ((p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)).vcomp t) u' =
        StackPoints.ofScheme t (g u') := by
      have hq : (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)) =
          CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map g) := by
        obtain ⟨α, hα⟩ := CategoryTheory.Pseudofunctor.exists_eq_ofPresheafMap
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))
        have h1 : homOfStrongTrans
            (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)) = α := by
          rw [hα]
          ext c x
          exact CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj.{u + 1, u, u, u + 1}
            α ⟨⟨x⟩⟩
        have h2 : yoneda.map g = homOfStrongTrans
            (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)) :=
          yoneda.map_preimage _
        have hαeq : α = yoneda.map g := by rw [← h1, ← h2]
        exact hα.trans (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap hαeq)
      rw [hq]
      exact StackPoints.ofScheme_precomp t g u'
    rw [dmFiniteTypeProperStacks_pointOfScheme]
    rw [step1, step2, step3, hgu']
    rw [← dmFiniteTypeProperStacks_pointOfScheme]
    exact htη

end HodgeAtoms.Stack
