module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through.point_lift.point_map_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through.point_lift.fibre_point_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through.point_lift.fibre_point_lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- A point of a scheme chart lifts through a scheme morphism 2-isomorphic to the projection from
the pullback when its image is in the image of the stack morphism. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through.point_lift"]
theorem chartRegularRep_openRestriction_factorThrough_pointLift
    {Y Z : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom Y Z)
    (f : dmFiniteTypeProperStacks.points Y → dmFiniteTypeProperStacks.points Z)
    (hf : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y) (s : T),
      f (dmFiniteTypeProperStacks.pointOfScheme Y T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Z T (t.vcomp φ) s)
    (U V : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) Z)
    (ι : V ⟶ U)
    (η : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack φ p))
    (hη : η.IsFiberwiseEquiv)
    (hηι : Nonempty
      ((show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor from
          η.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} φ p)) ≅
        (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor from
          HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)))) :
    ∀ x : U, (∃ v, f v = dmFiniteTypeProperStacks.pointOfScheme Z U p x) →
      ∃ y : V, ι y = x := by
  intro x hx
  obtain ⟨v, hv⟩ := hx
  -- `f` is the point map of `φ`, so the hypothesis compares `v` and `x` through `φ`
  have hφv : stackPointsMap φ v = dmFiniteTypeProperStacks.pointOfScheme Z U p x := by
    rw [← chartRegularRep_openRestriction_factorThrough_pointLift_pointMapEq φ f hf v]
    exact hv
  -- a point of the 2-fibre product over `x`, then lifted through `η`
  have hp : stackPointsMap p
        (dmFiniteTypeProperStacks.pointOfScheme (schemeStack U) U
          (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x) =
      dmFiniteTypeProperStacks.pointOfScheme Z U p x := by
    obtain ⟨f, _, hf⟩ := HodgeAtoms.Stack.points_map_continuous p
    have hf1 := hf U (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x
    have h_eq := chartRegularRep_openRestriction_factorThrough_pointLift_pointMapEq
      p f hf (dmFiniteTypeProperStacks.pointOfScheme (schemeStack U) U
        (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x)
    calc
      stackPointsMap p (dmFiniteTypeProperStacks.pointOfScheme (schemeStack U) U
          (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x) =
          f (dmFiniteTypeProperStacks.pointOfScheme (schemeStack U) U
            (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x) :=
        h_eq.symm
      _ = dmFiniteTypeProperStacks.pointOfScheme Z U
          ((Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor).vcomp p) x :=
        hf1
      _ = dmFiniteTypeProperStacks.pointOfScheme Z U p x := rfl
  have hgen : stackPointsMap φ v =
      stackPointsMap p
        (dmFiniteTypeProperStacks.pointOfScheme (schemeStack U) U
          (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x) :=
    hφv.trans hp.symm
  obtain ⟨w, hw⟩ :=
    chartRegularRep_openRestriction_factorThrough_pointLift_fibrePoint φ p v
      (dmFiniteTypeProperStacks.pointOfScheme (schemeStack U) U
        (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x) hgen
  exact chartRegularRep_openRestriction_factorThrough_pointLift_fibrePointLift
    U V (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} φ p) ι η
    (fun S _ => ((StackInGroupoids.Hom.isFiberwiseEquiv_iff η).mp hη S).essSurj) hηι x w hw

end HodgeAtoms.Stack.IntegralSubstack
