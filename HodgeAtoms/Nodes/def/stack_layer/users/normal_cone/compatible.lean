module

public import Mathlib.CategoryTheory.CommSq
public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.equivariant
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.restriction_pushforward_carrier_forward
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api

/-!
# The forward restriction comparison commutes with the maps to `B'`

For a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'`, a morphism `g : V ⟶ U` of the
site and an object `x` of `[B/A](U)`, the forward comparison
`QuotientObject.carrierRestrictionComparison_forward` from the torsor of `h(φ)_V (g^* x)` to the
torsor of `g^* (h(φ)_U x)` commutes with the maps of these two objects of `[B'/A'](V)` to `B'_V`.

This restates, on TauCeti's torsors, the project's old
`restriction_comparison_component_laws_compatible`.
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}} {U V : C}

/-- The forward comparison `h(φ)_V (g^* x) → g^* (h(φ)_U x)` commutes with the maps to `B'_V`. -/
@[blueprint "def.stack_layer.users.normal_cone.compatible"]
theorem QuotientObject.restrictionComparison_component_laws_compatible {d : A ⟶ B}
    {d' : A' ⟶ B'} (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (g : V ⟶ U)
    (x : sliceQuotientObjects J A B d U) :
    let s := ((let restrict := J.overPullback AddCommGrpCat V; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over V) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).obj
      ((QuotientObject.pullbackFunctor J A B d g).obj x)
    let t := (QuotientObject.pullbackFunctor J A' B' d' g).obj
      (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).obj x)
    ∀ (W : Over V) (p : s.torsor.sheaf.obj.obj (op W)),
      t.toB W ((QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x).hom.app
        (op W) p) = s.toB W p := by
  intro s t W p
  let x' := (QuotientObject.pullbackFunctor J A B d g).obj x
  let fwd := QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x
  let tV := x'.torsor.toMap ((abelianSheafToGrpSheaf (J.over V)).map
    ((J.overPullback AddCommGrpCat V).map φ₀))
  let tU := x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
    ((J.overPullback AddCommGrpCat U).map φ₀))
  -- the forward comparison sends `[p, 0]` to `[p, 0]`
  have hfw : ∀ (Y : Over V) (p' : x'.torsor.sheaf.obj.obj (op Y)),
      fwd.hom.app (op Y) (tV.hom.app (op Y) p') = tU.hom.app (op ((Over.map g).obj Y)) p' :=
    fun Y p' => congrArg (fun k => k.hom.app (op Y) p')
      (Sheaf.Torsor.toMap_mapLift _ _ : tV ≫ fwd = _)
  -- the map to `B'` of `h(φ)_U x` at `[p, 0]`
  have hb : ∀ (Y : Over V) (p' : x'.torsor.sheaf.obj.obj (op Y)),
      t.toB Y (tU.hom.app (op ((Over.map g).obj Y)) p') =
        ((J.overPullback AddCommGrpCat V).map φ₁).hom.app (op Y) (x'.toB Y p') := by
    intro Y p'
    have h1 := (Classical.choose_spec (x.exists_unique_pushforward_toB
      ((J.overPullback AddCommGrpCat U).map φ₀) ((J.overPullback AddCommGrpCat U).map φ₁)
      (by rw [← Functor.map_comp, ← Functor.map_comp, comm]) ((Over.map g).obj Y)
      (tU.hom.app (op ((Over.map g).obj Y)) p'))).1 (𝟙 _) p' 0 (by simp; rfl)
    simp only [op_id, CategoryTheory.Functor.map_id, map_zero, add_zero] at h1
    change Classical.choose (x.exists_unique_pushforward_toB ((J.overPullback AddCommGrpCat U).map φ₀)
      ((J.overPullback AddCommGrpCat U).map φ₁)
      (by rw [← Functor.map_comp, ← Functor.map_comp, comm]) ((Over.map g).obj Y)
      (tU.hom.app (op ((Over.map g).obj Y)) p')) = _ at h1
    have hdef : t.toB Y (tU.hom.app (op ((Over.map g).obj Y)) p') =
        Classical.choose (x.exists_unique_pushforward_toB ((J.overPullback AddCommGrpCat U).map φ₀)
          ((J.overPullback AddCommGrpCat U).map φ₁)
          (by rw [← Functor.map_comp, ← Functor.map_comp, comm]) ((Over.map g).obj Y)
          (tU.hom.app (op ((Over.map g).obj Y)) p')) :=
      QuotientObject.pushforwardToB_def _ _ _ _ _ _
    rw [hdef]
    exact h1
  have hdef_s : s.toB W p = Classical.choose (x'.exists_unique_pushforward_toB ((J.overPullback AddCommGrpCat V).map φ₀)
      ((J.overPullback AddCommGrpCat V).map φ₁)
      (by rw [← Functor.map_comp, ← Functor.map_comp, comm]) W p) := by
    change x'.pushforwardToB ((J.overPullback AddCommGrpCat V).map φ₀) ((J.overPullback AddCommGrpCat V).map φ₁)
      (by rw [← Functor.map_comp, ← Functor.map_comp, comm]) W p = _
    exact QuotientObject.pushforwardToB_def _ _ _ _ _ _
  rw [hdef_s]
  refine (Classical.choose_spec (x'.exists_unique_pushforward_toB
    ((J.overPullback AddCommGrpCat V).map φ₀) ((J.overPullback AddCommGrpCat V).map φ₁)
    (by rw [← Functor.map_comp, ← Functor.map_comp, comm]) W p)).2 _ ?_
  intro Y h p' ν hq
  rw [t.toB_natural h (fwd.hom.app (op W) p)]
  have hn := NatTrans.naturality_apply fwd.hom h.op p
  erw [← hn, hq,
    QuotientObject.restrictionComparison_component_laws_equivariant φ₀ φ₁ comm g x Y ν,
    t.equivariant Y ν, hfw, hb, add_comm]

end HodgeAtoms.Stack
