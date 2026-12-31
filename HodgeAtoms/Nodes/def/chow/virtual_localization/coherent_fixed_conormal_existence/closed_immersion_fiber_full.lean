module

public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_presheaf_mono
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false

/-- A closed immersion of stacks in groupoids is fully faithful on every scheme fibre:
for any y₁ y₂ over a scheme V, every morphism i(y₁) ⟶ i(y₂) lifts uniquely to y₁ ⟶ y₂. -/
theorem isClosedImmersion_fiber_existsUnique_lift
    {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
    (hi : Stack.IsClosedImmersion i) (V : Scheme.{u})
    {y₁ y₂ : F.toSchPseudofunctor.obj ⟨op V⟩}
    (φ : (i.app ⟨op V⟩).toFunctor.obj y₁ ⟶ (i.app ⟨op V⟩).toFunctor.obj y₂) :
    ∃! h : y₁ ⟶ y₂, (i.app ⟨op V⟩).toFunctor.map h = φ := by
  let iV := (i.app ⟨op V⟩).toFunctor
  let t : StackInGroupoids.Hom (schemeStack V) X :=
    (Pseudofunctor.yonedaEquiv.{u + 1} X.toSchPseudofunctor V).inverse.obj (iV.obj y₁)
  let tV := (t.app ⟨op V⟩).toFunctor
  let idPt : (schemeStack V).toSchPseudofunctor.obj ⟨op V⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) (op V)).symm (𝟙 V)
  let eId : iV.obj y₁ ≅ tV.obj idPt :=
    ((Pseudofunctor.yonedaEquiv.{u + 1} X.toSchPseudofunctor V).counitIso.app (iV.obj y₁)).symm
  letI : IsGroupoid (X.toSchPseudofunctor.obj ⟨op V⟩) := X.isGroupoid V
  let q₁ : Limits.CategoricalPullback iV tV :=
    { fst := y₁, snd := idPt, iso := eId }
  let q₂ : Limits.CategoricalPullback iV tV :=
    { fst := y₂, snd := idPt, iso := (asIso φ).symm ≪≫ eId }
  obtain ⟨R, hRclosed⟩ := hi.2.2 V t
  haveI hMono : Mono R.toBase := closedImmersionPresheaf_mono R.toBase hRclosed
  haveI hMonoApp : Mono (R.toBase.app (op V)) := inferInstance
  have hInj : Function.Injective (R.toBase.app (op V)) :=
    (mono_iff_injective (R.toBase.app (op V))).mp hMonoApp
  haveI : (R.equiv (op V)).IsEquivalence := R.isEquivalence (op V)
  let E := (R.equiv (op V)).asEquivalence
  let u₁ := E.inverse.obj q₁
  let u₂ := E.inverse.obj q₂
  have hEqBase : R.toBase.app (op V) u₁.down.as = R.toBase.app (op V) u₂.down.as := by
    have hobj : ∀ c : Limits.CategoricalPullback iV tV,
        (R.equiv (op V)).obj (E.inverse.obj c) =
          R.objOf (E.inverse.obj c).down.as := by
      intro c
      rw [SpaceRep.objOf_eq]
      exact congrArg (R.equiv (op V)).obj (ULift.ext (Discrete.ext rfl))
    have h₁ : (R.objOf u₁.down.as).snd = idPt :=
      (congrArg (fun c : Limits.CategoricalPullback iV tV => c.snd) (hobj q₁).symm).trans
        (eq_of_hom_schemeFibre (E.counitIso.hom.app q₁).snd)
    have h₂ : (R.objOf u₂.down.as).snd = idPt :=
      (congrArg (fun c : Limits.CategoricalPullback iV tV => c.snd) (hobj q₂).symm).trans
        (eq_of_hom_schemeFibre (E.counitIso.hom.app q₂).snd)
    have hsnd : (R.objOf u₁.down.as).snd = (R.objOf u₂.down.as).snd := h₁.trans h₂.symm
    rw [R.objOf_snd u₁.down.as, R.objOf_snd u₂.down.as] at hsnd
    exact schemePt_inj hsnd
  have hu : u₁ = u₂ := by
    have hx : u₁.down.as = u₂.down.as := hInj hEqBase
    exact ULift.ext (Discrete.ext hx)
  let α : q₁ ≅ q₂ := (E.counitIso.app q₁).symm ≪≫ E.functor.mapIso (eqToIso hu) ≪≫ E.counitIso.app q₂
  have hα_snd : α.hom.snd = 𝟙 idPt := by
    rcases α.hom.snd with ⟨p⟩; exact congrArg _ (Subsingleton.elim p _)
  have hα_w : iV.map α.hom.fst = φ := by
    have hw := α.hom.w
    rw [hα_snd, tV.map_id, Category.comp_id] at hw
    have hw' : iV.map α.hom.fst ≫ (asIso φ).inv = 𝟙 (iV.obj y₁) := by
      rw [← cancel_mono eId.hom, Category.assoc, Category.id_comp]
      exact hw
    calc iV.map α.hom.fst
        = (iV.map α.hom.fst ≫ (asIso φ).inv) ≫ φ := by simp [Category.assoc]
      _ = φ := by rw [hw', Category.id_comp]
  refine ⟨α.hom.fst, hα_w, fun h hh => ?_⟩
  let β : q₁ ⟶ q₂ :=
    { fst := h
      snd := 𝟙 idPt
      w := by
        rw [tV.map_id, Category.comp_id, hh]
        simp [q₁, q₂, Category.assoc] }
  have hβα : β = α.hom := by
    have hInv : E.inverse.map β = E.inverse.map α.hom :=
      Subsingleton.elim _ _
    exact E.inverse.map_injective hInv
  exact congrArg Limits.CategoricalPullback.Hom.fst hβα

end HodgeAtoms
