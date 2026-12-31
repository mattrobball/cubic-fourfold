module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition

/-!
# Local lifts through the quotient atlas

Step of `finite_inertia_slice_quotient_map_descent`: since `a0` is representable by
algebraic spaces, flat and locally of finite presentation and surjective on some etale
presentation, every object of `W0` over a scheme `T` lifts to `U'` after a flat,
locally finitely presented surjective base change `V ⟶ T`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Local lifts through the quotient atlas: if `a0 : h_U' ⟶ W0` is representable by
algebraic spaces flat and locally of finite presentation on some etale presentation
and surjective on some etale presentation, then every object `w` of `W0` over a scheme
`T` admits a flat, locally finitely presented surjective morphism `e : V ⟶ T` and a
morphism `s : V ⟶ U'` such that the image of `s` under `a0` is isomorphic in the fibre
of `W0` over `V` to the pullback of `w` along `e`. -/
@[blueprint "finite_inertia_slice_quotient_map_descent_lift"]
theorem finiteInertia_sliceQuotientMapDescentLift (U' : Scheme.{u})
    (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (ha0 : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0) :
    ∀ {T : Scheme.{u}} (w : W0.toSchPseudofunctor.obj (.mk (op T))),
      ∃ (V : Scheme.{u}) (e : V ⟶ T) (s : V ⟶ U'),
        Flat e ∧ LocallyOfFinitePresentation e ∧ Surjective e ∧
        Nonempty ((a0.app (.mk (op V))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V ⟶ U')) from ⟨⟨s⟩⟩) ≅
          (W0.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj w) := by
  intro T w
  let tι : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor :=
    pointTrans W0.toSchPseudofunctor T w
  obtain ⟨R₁, π₁, hπ₁⟩ := ha0.2.2 T tι
  obtain ⟨R₂, π₂, hπ₂⟩ := ha0surj.2.2 T tι
  set p : π₁.U ⟶ T := yoneda.preimage (π₁.a ≫ R₁.toBase) with hpdef
  have hpSurj : Surjective p :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl))
      R₁.isAlgebraicSpace R₁.toBase).mp
        ((representation_invariance (P := HoldsViaSome @Surjective)
          (Or.inr (Or.inl rfl)) R₂ R₁).mp ⟨π₂, hπ₂⟩) π₁
  have hpMap : yoneda.map p = π₁.a ≫ R₁.toBase :=
    Functor.map_preimage yoneda _
  set ξ : R₁.space.obj (op π₁.U) := π₁.a.app (op π₁.U) (𝟙 π₁.U) with hξdef
  set cZ := R₁.objOf ξ with hcZdef
  have hsndpt : pt (yoneda.obj T) cZ.snd = p := by
    have h1 : R₁.toBase.app (op π₁.U) ξ = p := by
      have h2 := congrArg
        (fun k : yoneda.obj π₁.U ⟶ yoneda.obj T => k.app (op π₁.U) (𝟙 π₁.U)) hpMap
      simpa [hξdef] using h2.symm
    rw [SpaceRep.toBase_app] at h1
    exact h1
  have hyZ : (tι.app ⟨op π₁.U⟩).toFunctor.obj cZ.snd =
      (W0.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj w := by
    have h1 : (tι.app ⟨op π₁.U⟩).toFunctor.obj cZ.snd =
        (W0.toSchPseudofunctor.map (pt (yoneda.obj T) cZ.snd).op.toLoc).toFunctor.obj w := rfl
    rw [hsndpt] at h1
    exact h1
  exact ⟨π₁.U, p, pt (yoneda.obj U') cZ.fst, hπ₁.1, hπ₁.2, hpSurj,
    ⟨cZ.iso ≪≫ eqToIso hyZ⟩⟩

end HodgeAtoms.Stack
