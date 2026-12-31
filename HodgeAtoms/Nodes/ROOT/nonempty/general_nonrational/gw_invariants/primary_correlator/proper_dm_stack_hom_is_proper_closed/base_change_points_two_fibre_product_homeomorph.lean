module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Homeomorph.Defs
public import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.child1
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle.dmFiniteTypeProperStacks_baseChangePointsProjection_mk
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.points_map_continuous_exists_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Base-changed points of a stack over `B` are the points of its 2-fibre product with a scheme over `B`. -/
@[blueprint "base_change_points_two_fibre_product_homeomorph"]
theorem baseChangePoints_homeomorph_twoFibreProduct
    {B : Scheme.{u}} (X : StackOver B) (T : Scheme.{u}) (f : T ⟶ B) :
    let j := Classical.choose (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj T))
    let jT := (isHomeomorph_stackPointsOfScheme_id T).homeomorph
    let pi₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase (HodgeAtoms.schemeStackMap f)
    let pi₂_points := stackPointsMap pi₂
    let pi₂_continuousMap := Classical.choose (points_map_continuous pi₂)
    ∃ e : @Homeomorph
        (dmFiniteTypeProperStacks.baseChangePoints X (Over.mk f))
        (dmFiniteTypeProperStacks.points
          (twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f)))
        (dmFiniteTypeProperStacks.baseChangePointsTopology X (Over.mk f))
        (dmFiniteTypeProperStacks.pointsTopology
          (twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f))),
      pi₂_continuousMap = pi₂_points ∧
      (jT.symm ∘ (pi₂_continuousMap ∘ e)) =
        (jT.symm ∘ j) ∘ dmFiniteTypeProperStacks.baseChangePointsProjection X (Over.mk f) := by
  have key : ∀ {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y),
      Classical.choose (points_map_continuous φ) = stackPointsMap φ := by
    intro X Y φ
    obtain ⟨g, hgCont, hgMk⟩ := stackPoints_map_continuous φ
    have hgEq : g = stackPointsMap φ := by
      funext q
      induction q using Quot.ind with
      | mk a =>
        obtain ⟨S, hS, x⟩ := a
        rw [stackPointsMap_mk]
        exact hgMk ⟨S, hS, x⟩
    have hcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
        (dmFiniteTypeProperStacks.pointsTopology Y) (stackPointsMap φ) := by
      rw [← hgEq]
      exact hgCont
    have hformula : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
        stackPointsMap φ (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
          dmFiniteTypeProperStacks.pointOfScheme Y T (t.vcomp φ) s := by
      intro T t s
      simp only [dmFiniteTypeProperStacks_pointOfScheme]
      exact stackPointsMap_ofScheme_comp t φ s
    exact (points_map_continuous_existsUnique φ).unique
      (Classical.choose_spec (points_map_continuous φ)) ⟨hcont, hformula⟩
  refine ⟨@Homeomorph.mk _ _
      (dmFiniteTypeProperStacks.baseChangePointsTopology X (Over.mk f))
      (dmFiniteTypeProperStacks.pointsTopology
        (twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f)))
      (Equiv.refl _)
      (@continuous_id _ (dmFiniteTypeProperStacks.baseChangePointsTopology X (Over.mk f)))
      (@continuous_id _ (dmFiniteTypeProperStacks.pointsTopology
        (twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f)))), key _, ?_⟩
  funext q
  induction q using Quot.ind with
  | mk a =>
    obtain ⟨S, hS, x⟩ := a
    have hproj := dmFiniteTypeProperStacks_baseChangePointsProjection_mk X (Over.mk f)
      (show StackFieldPoint
        (twoFibreProductStack X.toBase
          (HodgeAtoms.schemeStackMap (Over.mk f).hom)).toSchPseudofunctor
        from ⟨S, hS, x⟩)
    have hj := Classical.choose_spec
      (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj T))
      ⟨S, hS, pt (yoneda.obj T)
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase
            (HodgeAtoms.schemeStackMap (Over.mk f).hom)).app (.mk (op S))).toFunctor.obj
          (show (TauCeti.Stack.twoFiberProduct.{u + 1, u} X.toBase
              (HodgeAtoms.schemeStackMap (Over.mk f).hom)).obj (.mk (op S)) from x))⟩
    have hproj' : dmFiniteTypeProperStacks.baseChangePointsProjection X (Over.mk f)
        (Quot.mk _ ⟨S, hS, x⟩ : dmFiniteTypeProperStacks.baseChangePoints X (Over.mk f)) =
      (Points.mk ⟨S, hS, pt (yoneda.obj T)
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase
            (HodgeAtoms.schemeStackMap f)).app (.mk (op S))).toFunctor.obj
          (show (twoFibreProductStack X.toBase
              (HodgeAtoms.schemeStackMap f)).toSchPseudofunctor.obj (.mk (op S)) from x))⟩ :
        Points (yoneda.obj T)) := hproj
    have hj' : ⇑(Classical.choose (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj T)))
        (Points.mk ⟨S, hS, pt (yoneda.obj T)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase
              (HodgeAtoms.schemeStackMap f)).app (.mk (op S))).toFunctor.obj
            (show (twoFibreProductStack X.toBase
                (HodgeAtoms.schemeStackMap f)).toSchPseudofunctor.obj (.mk (op S)) from x))⟩ :
          Points (yoneda.obj T)) =
      (Quot.mk _ ⟨S, hS, (show ULift.{u + 1} (Discrete ((yoneda.obj T).obj (op S)))
          from ⟨⟨pt (yoneda.obj T)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase
              (HodgeAtoms.schemeStackMap f)).app (.mk (op S))).toFunctor.obj
            (show (twoFibreProductStack X.toBase
                (HodgeAtoms.schemeStackMap f)).toSchPseudofunctor.obj (.mk (op S)) from x))⟩⟩)⟩ :
        StackPoints (schemeStack T)) := hj
    have hR : ⇑(Classical.choose (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj T)))
        (dmFiniteTypeProperStacks.baseChangePointsProjection X (Over.mk f)
          (Quot.mk _ ⟨S, hS, x⟩ : dmFiniteTypeProperStacks.baseChangePoints X (Over.mk f))) =
      (Quot.mk _ ⟨S, hS, (show ULift.{u + 1} (Discrete ((yoneda.obj T).obj (op S)))
          from ⟨⟨pt (yoneda.obj T)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase
              (HodgeAtoms.schemeStackMap f)).app (.mk (op S))).toFunctor.obj
            (show (twoFibreProductStack X.toBase
                (HodgeAtoms.schemeStackMap f)).toSchPseudofunctor.obj (.mk (op S)) from x))⟩⟩)⟩ :
        StackPoints (schemeStack T)) := by
      rw [hproj', hj']
    have hL : stackPointsMap
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase (HodgeAtoms.schemeStackMap f))
        (Quot.mk _ ⟨S, hS, x⟩ : dmFiniteTypeProperStacks.points
          (twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f))) =
      (Quot.mk _ ⟨S, hS,
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase
              (HodgeAtoms.schemeStackMap f)).app (.mk (op S))).toFunctor.obj
            (show (twoFibreProductStack X.toBase
                (HodgeAtoms.schemeStackMap f)).toSchPseudofunctor.obj (.mk (op S)) from x)⟩ :
        dmFiniteTypeProperStacks.points (schemeStack T)) :=
      stackPointsMap_mk _ _ _ _
    have hobj : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase
          (HodgeAtoms.schemeStackMap f)).app (.mk (op S))).toFunctor.obj
        (show (twoFibreProductStack X.toBase
            (HodgeAtoms.schemeStackMap f)).toSchPseudofunctor.obj (.mk (op S)) from x) =
      (show ULift.{u + 1} (Discrete ((yoneda.obj T).obj (op S)))
        from ⟨⟨pt (yoneda.obj T)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase
              (HodgeAtoms.schemeStackMap f)).app (.mk (op S))).toFunctor.obj
            (show (twoFibreProductStack X.toBase
                (HodgeAtoms.schemeStackMap f)).toSchPseudofunctor.obj (.mk (op S)) from x))⟩⟩) :=
      rfl
    have hInner : stackPointsMap
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase (HodgeAtoms.schemeStackMap f))
        (Quot.mk _ ⟨S, hS, x⟩ : dmFiniteTypeProperStacks.points
          (twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f))) =
      ⇑(Classical.choose (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj T)))
        (dmFiniteTypeProperStacks.baseChangePointsProjection X (Over.mk f)
          (Quot.mk _ ⟨S, hS, x⟩ : dmFiniteTypeProperStacks.baseChangePoints X (Over.mk f))) := by
      rw [hL, hR, hobj]
      rfl
    have hcomp : Classical.choose (points_map_continuous
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase
            (HodgeAtoms.schemeStackMap f))) ∘
        ⇑(@Homeomorph.mk _ _
          (dmFiniteTypeProperStacks.baseChangePointsTopology X (Over.mk f))
          (dmFiniteTypeProperStacks.pointsTopology
            (twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f)))
          (Equiv.refl _)
          (@continuous_id _ (dmFiniteTypeProperStacks.baseChangePointsTopology X (Over.mk f)))
          (@continuous_id _ (dmFiniteTypeProperStacks.pointsTopology
            (twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f))))) =
      stackPointsMap
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase (HodgeAtoms.schemeStackMap f)) :=
      congrArg (· ∘ ⇑(@Homeomorph.mk _ _
          (dmFiniteTypeProperStacks.baseChangePointsTopology X (Over.mk f))
          (dmFiniteTypeProperStacks.pointsTopology
            (twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f)))
          (Equiv.refl _)
          (@continuous_id _ (dmFiniteTypeProperStacks.baseChangePointsTopology X (Over.mk f)))
          (@continuous_id _ (dmFiniteTypeProperStacks.pointsTopology
            (twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f)))))) (key _)
    have hLHS : (⇑(isHomeomorph_stackPointsOfScheme_id T).homeomorph.symm ∘
        (Classical.choose (points_map_continuous
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase
            (HodgeAtoms.schemeStackMap f))) ∘
          ⇑(@Homeomorph.mk _ _
            (dmFiniteTypeProperStacks.baseChangePointsTopology X (Over.mk f))
            (dmFiniteTypeProperStacks.pointsTopology
              (twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f)))
            (Equiv.refl _)
            (@continuous_id _ (dmFiniteTypeProperStacks.baseChangePointsTopology X (Over.mk f)))
            (@continuous_id _ (dmFiniteTypeProperStacks.pointsTopology
              (twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f)))))))
        (Quot.mk _ ⟨S, hS, x⟩ : dmFiniteTypeProperStacks.baseChangePoints X (Over.mk f)) =
      ⇑(isHomeomorph_stackPointsOfScheme_id T).homeomorph.symm
        (stackPointsMap
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase (HodgeAtoms.schemeStackMap f))
          (Quot.mk _ ⟨S, hS, x⟩ : dmFiniteTypeProperStacks.points
            (twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f)))) :=
      congrFun (congrArg (⇑(isHomeomorph_stackPointsOfScheme_id T).homeomorph.symm ∘ ·) hcomp) _
    have hRHS : ((⇑(isHomeomorph_stackPointsOfScheme_id T).homeomorph.symm ∘
          ⇑(Classical.choose (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj T)))) ∘
        dmFiniteTypeProperStacks.baseChangePointsProjection X (Over.mk f))
        (Quot.mk _ ⟨S, hS, x⟩ : dmFiniteTypeProperStacks.baseChangePoints X (Over.mk f)) =
      ⇑(isHomeomorph_stackPointsOfScheme_id T).homeomorph.symm
        (⇑(Classical.choose (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj T)))
          (dmFiniteTypeProperStacks.baseChangePointsProjection X (Over.mk f)
            (Quot.mk _ ⟨S, hS, x⟩ :
              dmFiniteTypeProperStacks.baseChangePoints X (Over.mk f)))) :=
      rfl
    calc (⇑(isHomeomorph_stackPointsOfScheme_id T).homeomorph.symm ∘
          (Classical.choose (points_map_continuous
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase
              (HodgeAtoms.schemeStackMap f))) ∘
            ⇑(@Homeomorph.mk _ _
              (dmFiniteTypeProperStacks.baseChangePointsTopology X (Over.mk f))
              (dmFiniteTypeProperStacks.pointsTopology
                (twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f)))
              (Equiv.refl _)
              (@continuous_id _ (dmFiniteTypeProperStacks.baseChangePointsTopology X (Over.mk f)))
              (@continuous_id _ (dmFiniteTypeProperStacks.pointsTopology
                (twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f)))))))
          (Quot.mk _ ⟨S, hS, x⟩ : dmFiniteTypeProperStacks.baseChangePoints X (Over.mk f))
        = ⇑(isHomeomorph_stackPointsOfScheme_id T).homeomorph.symm
            (stackPointsMap
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase
                (HodgeAtoms.schemeStackMap f))
              (Quot.mk _ ⟨S, hS, x⟩ : dmFiniteTypeProperStacks.points
                (twoFibreProductStack X.toBase (HodgeAtoms.schemeStackMap f)))) := hLHS
      _ = ⇑(isHomeomorph_stackPointsOfScheme_id T).homeomorph.symm
            (⇑(Classical.choose (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj T)))
              (dmFiniteTypeProperStacks.baseChangePointsProjection X (Over.mk f)
                (Quot.mk _ ⟨S, hS, x⟩ :
                  dmFiniteTypeProperStacks.baseChangePoints X (Over.mk f)))) :=
        congrArg _ hInner
      _ = ((⇑(isHomeomorph_stackPointsOfScheme_id T).homeomorph.symm ∘
            ⇑(Classical.choose (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj T)))) ∘
          dmFiniteTypeProperStacks.baseChangePointsProjection X (Over.mk f))
          (Quot.mk _ ⟨S, hS, x⟩ : dmFiniteTypeProperStacks.baseChangePoints X (Over.mk f)) :=
        hRHS.symm

end HodgeAtoms.Stack
