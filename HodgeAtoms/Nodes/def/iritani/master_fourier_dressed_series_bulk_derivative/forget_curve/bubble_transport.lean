module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.along.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The representing property transports along an isomorphism of carriers. -/
theorem Stack.isMarkedCotangentRepresentationAlong_of_carrier_iso {n : ℕ} (i : Fin n)
    {X : StackInGroupoids.{0}} (b : X.toSchPseudofunctor ⟶ markedCurveStack n)
    {L₁ L₂ : StackFiniteLocallyFreeModule X}
    (h : IsMarkedCotangentRepresentationAlong i b L₁) (e : L₁.carrier ≅ L₂.carrier) :
    IsMarkedCotangentRepresentationAlong i b L₂ := by
  rw [isMarkedCotangentRepresentationAlong_iff] at h ⊢
  obtain ⟨eq, hnat⟩ := h
  let siso {R : CommRingCat.{0}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
          (L₁.carrier.val.obj (op (⟨Spec R, x⟩ : X.toSchPseudofunctor.CoGrothendieck))) ≅
        (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
          (L₂.carrier.val.obj (op (⟨Spec R, x⟩ : X.toSchPseudofunctor.CoGrothendieck))) :=
    { hom := (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).map
        (e.hom.val.app (op (⟨Spec R, x⟩ : X.toSchPseudofunctor.CoGrothendieck)))
      inv := (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).map
        (e.inv.val.app (op (⟨Spec R, x⟩ : X.toSchPseudofunctor.CoGrothendieck)))
      hom_inv_id := by
        rw [← Functor.map_comp]
        have h : e.hom.val.app
            (op (⟨Spec R, x⟩ : X.toSchPseudofunctor.CoGrothendieck)) ≫
            e.inv.val.app (op (⟨Spec R, x⟩ : X.toSchPseudofunctor.CoGrothendieck)) = 𝟙 _ :=
          congrArg (fun f => f.val.app
            (op (⟨Spec R, x⟩ : X.toSchPseudofunctor.CoGrothendieck))) e.hom_inv_id
        rw [h]
        exact (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).map_id _
      inv_hom_id := by
        rw [← Functor.map_comp]
        have h : e.inv.val.app
            (op (⟨Spec R, x⟩ : X.toSchPseudofunctor.CoGrothendieck)) ≫
            e.hom.val.app (op (⟨Spec R, x⟩ : X.toSchPseudofunctor.CoGrothendieck)) = 𝟙 _ :=
          congrArg (fun f => f.val.app
            (op (⟨Spec R, x⟩ : X.toSchPseudofunctor.CoGrothendieck))) e.inv_hom_id
        rw [h]
        exact (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).map_id _ }
  let preEquiv {R : CommRingCat.{0}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (N : ModuleCat.{0} R) :
      ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
          (L₂.carrier.val.obj (op (⟨Spec R, x⟩ : X.toSchPseudofunctor.CoGrothendieck))) ⟶ N) ≃
        ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
          (L₁.carrier.val.obj (op (⟨Spec R, x⟩ : X.toSchPseudofunctor.CoGrothendieck))) ⟶ N) :=
    { toFun := fun ω => (siso x).hom ≫ ω
      invFun := fun ω => (siso x).inv ≫ ω
      left_inv := fun ω => by
        show (siso x).inv ≫ ((siso x).hom ≫ ω) = ω
        rw [← CategoryTheory.Category.assoc, (siso x).inv_hom_id,
          CategoryTheory.Category.id_comp]
      right_inv := fun ω => by
        show (siso x).hom ≫ ((siso x).inv ≫ ω) = ω
        rw [← CategoryTheory.Category.assoc, (siso x).hom_inv_id,
          CategoryTheory.Category.id_comp] }
  refine ⟨fun R x N => (preEquiv x N).trans (eq R x N), ?_⟩
  intro R A f x y t ht N P g hl hr ω₂ ω₂' hω₂
  have hnat' := hnat f x y t ht N P g hl hr ((siso y).hom ≫ ω₂) ((siso x).hom ≫ ω₂') (by
    intro a
    have hcomp : (siso x).hom (L₁.carrier.val.map t.op a) =
        L₂.carrier.val.map t.op ((siso y).hom a) := by
      have hn := congrArg (fun m => m.hom a) (e.hom.val.naturality t.op)
      simp only [ModuleCat.comp_apply] at hn
      exact hn
    calc ((siso x).hom ≫ ω₂') (L₁.carrier.val.map t.op a)
        = ω₂' (L₂.carrier.val.map t.op ((siso y).hom a)) := by
          rw [ModuleCat.comp_apply, hcomp]
      _ = (g (TrivSqZeroExt.inr (((siso y).hom ≫ ω₂) a))).snd := by
          simpa [ModuleCat.comp_apply] using hω₂ ((siso y).hom a))
  exact hnat'

end HodgeAtoms
