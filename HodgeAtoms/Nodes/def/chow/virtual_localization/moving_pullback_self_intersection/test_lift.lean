module

public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An object lifts to an étale atlas after a surjective étale base change,
and the lift can be evaluated after any further base change. -/
theorem exists_etale_test_lift {X : StackInGroupoids.{u}} {A S : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack A) X)
    (he : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (x : X.toSchPseudofunctor.obj ⟨op S⟩) :
    ∃ (U : Scheme.{u}) (p : U ⟶ S), Etale p ∧ Surjective p ∧
      ∀ {V : Scheme.{u}} (r : V ⟶ U), ∃ v : V ⟶ A, Nonempty
        ((a.app ⟨op V⟩).toFunctor.obj (schemePt v) ≅
          (X.toSchPseudofunctor.map (r ≫ p).op.toLoc).toFunctor.obj x) := by
  let b : StackInGroupoids.Hom (schemeStack S) X :=
    Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor S x
  obtain ⟨R, π, hπ⟩ := he.2.2 S b
  obtain ⟨R', π', hπ'⟩ := hs.2.2 S b
  let p := yoneda.preimage (π.a ≫ R.toBase)
  refine ⟨π.U, p, hπ, etalePresentation_surjective_of_spaceRep R R' π π' hπ', ?_⟩
  intro V r
  let y := π.a.app (op V) r
  have hh : R.toBase.app (op V) y = r ≫ p := by
    have h := Functor.map_preimage yoneda (π.a ≫ R.toBase)
    exact (congrArg (fun f : yoneda.obj π.U ⟶ yoneda.obj S => f.app (op V) r) h).symm
  refine ⟨R.toSource.app (op V) y, ⟨?_⟩⟩
  have ht : (b.app ⟨op V⟩).toFunctor.obj (schemePt (r ≫ p)) =
      (X.toSchPseudofunctor.map (r ≫ p).op.toLoc).toFunctor.obj x := by
    have h := Pseudofunctor.yonedaPullbackApp_toFunctor_obj X.toSchPseudofunctor S x
      ⟨op V⟩ (schemePt (r ≫ p))
    simpa only [b, Pseudofunctor.yonedaPullbackObj_app, objEquiv_schemePt] using h
  rw [← ht, ← hh, ← SpaceRep.objOf_fst R y, ← SpaceRep.objOf_snd R y]
  exact (R.objOf y).iso

end HodgeAtoms.Stack
