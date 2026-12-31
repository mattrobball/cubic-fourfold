module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf

/-! # Lifting points over an algebraically closed field to a smooth atlas -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Every object over an algebraically closed field lifts, up to isomorphism, through a
representable smooth surjective map from a scheme. -/
theorem exists_point_lift_of_smooth_surjective {F : SchPseudofunctor.{u}} {U : Scheme.{u}}
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans F)
    (hsm : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (K : Type u) [Field K] [IsAlgClosed K] (c : F.obj ⟨op (Spec (CommRingCat.of K))⟩) :
    ∃ u : Spec (CommRingCat.of K) ⟶ U,
      Nonempty ((p.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K) ⟶ U)) from ⟨⟨u⟩⟩) ≅ c) := by
  classical
  obtain ⟨R, π, hπ⟩ := hsurj.2.2 _ (pointTrans F (Spec (CommRingCat.of K)) c)
  obtain ⟨R', hR'⟩ := hsm.2.2 _ (pointTrans F (Spec (CommRingCat.of K)) c)
  let r : π.U ⟶ Spec (CommRingCat.of K) := yoneda.preimage (π.a ≫ R.toBase)
  have hr : Surjective r := hπ
  have hrs : Smooth r :=
    (holdsViaSome_iff_holdsViaEvery (P := @Smooth) (Or.inl rfl) R.isAlgebraicSpace R.toBase).mp
      ((representation_invariance (Or.inl rfl) R' R).mp hR') π
  have : LocallyOfFiniteType r := inferInstance
  have : JacobsonSpace π.U := LocallyOfFiniteType.jacobsonSpace r
  obtain ⟨v, -⟩ := hr.surj (IsLocalRing.closedPoint K)
  obtain ⟨v, -, hv⟩ := nonempty_inter_closedPoints (X := π.U) (Z := Set.univ)
    ⟨v, trivial⟩ isClosed_univ.isLocallyClosed
  let k : Spec (CommRingCat.of K) ⟶ π.U := pointOfClosedPoint r v hv
  have hk : k ≫ r = 𝟙 _ := pointOfClosedPoint_comp r v hv
  let x : R.space.obj (op (Spec (CommRingCat.of K))) :=
    π.a.app (op (Spec (CommRingCat.of K))) k
  have hx : R.toBase.app (op (Spec (CommRingCat.of K))) x = 𝟙 _ := by
    have h1 : yoneda.map r = π.a ≫ R.toBase := yoneda.map_preimage _
    have h2 := congrArg (fun φ : yoneda.obj π.U ⟶ yoneda.obj (Spec (CommRingCat.of K)) =>
      φ.app (op (Spec (CommRingCat.of K))) k) h1
    exact h2.symm.trans hk
  obtain ⟨c', hc'⟩ : ∃ c', R.objOf x = c' := ⟨_, rfl⟩
  have hsnd := R.toBase_app (op (Spec (CommRingCat.of K))) x
  rw [hx] at hsnd
  change 𝟙 _ = pt (yoneda.obj (Spec (CommRingCat.of K))) (R.objOf x).snd at hsnd
  rw [hc'] at hsnd
  obtain ⟨⟨⟨u⟩⟩, ⟨⟨s⟩⟩, e⟩ := c'
  have hs : 𝟙 _ = s := hsnd
  subst hs
  exact ⟨u, ⟨e ≪≫ (Cat.Hom.toNatIso (F.mapId ⟨op (Spec (CommRingCat.of K))⟩)).app c⟩⟩

end HodgeAtoms.Stack
