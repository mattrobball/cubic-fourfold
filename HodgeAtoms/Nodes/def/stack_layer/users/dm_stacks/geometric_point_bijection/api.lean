module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Unfolding equation for `IsGeometricPointBijection`. -/
theorem isGeometricPointBijection_def (X : StackInGroupoids.{u}) (M : AlgSpace.{u})
    (π : StackInGroupoids.Hom X (ofAlgSpace M)) :
    IsGeometricPointBijection X M π ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K],
        let Pts := StackInGroupoids.Hom (StackInGroupoids.ofScheme (Spec (.of K))) X
        letI : Category Pts := Pseudofunctor.StrongTrans.homCategory
        letI : Setoid Pts := CategoryTheory.isIsomorphicSetoid Pts
        let pointMap : Pts → M.obj.obj (op (Spec (.of K))) := fun p =>
          pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj
            ((StackInGroupoids.yonedaEquiv (Spec (.of K)) X).functor.obj p))
        have pointMap_respects : ∀ p q : Pts, p ≈ q → pointMap p = pointMap q := by
          intro p q h
          rcases h with ⟨e⟩
          exact hom_eq M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.map
            ((StackInGroupoids.yonedaEquiv (Spec (.of K)) X).functor.map e.hom))
        Function.Bijective (Quotient.lift pointMap pointMap_respects) := by
  rfl

/-- Surjectivity on geometric fibre objects from `IsGeometricPointBijection`. -/
theorem IsGeometricPointBijection.exists_obj {X : StackInGroupoids.{u}} {M : AlgSpace.{u}}
    {π : StackInGroupoids.Hom X (ofAlgSpace M)}
    (h : IsGeometricPointBijection X M π)
    (K : Type u) [Field K] [IsAlgClosed K]
    (m : M.obj.obj (op (Spec (.of K)))) :
    ∃ x : X.toSchPseudofunctor.obj (.mk (op (Spec (.of K)))),
      pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) = m := by
  obtain ⟨q, hq⟩ := (h K).2 m
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  exact ⟨(StackInGroupoids.yonedaEquiv (Spec (.of K)) X).functor.obj p, hq⟩

/-- Injectivity up to isomorphism on geometric fibre objects from `IsGeometricPointBijection`. -/
theorem IsGeometricPointBijection.nonempty_iso_obj {X : StackInGroupoids.{u}} {M : AlgSpace.{u}}
    {π : StackInGroupoids.Hom X (ofAlgSpace M)}
    (h : IsGeometricPointBijection X M π)
    (K : Type u) [Field K] [IsAlgClosed K]
    {x₁ x₂ : X.toSchPseudofunctor.obj (.mk (op (Spec (.of K))))}
    (heq : pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₁) =
      pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₂)) :
    Nonempty (x₁ ≅ x₂) := by
  let E := StackInGroupoids.yonedaEquiv (Spec (.of K)) X
  let p₁ := E.inverse.obj x₁
  let p₂ := E.inverse.obj x₂
  have h₁ : pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj (E.functor.obj p₁)) =
      pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₁) :=
    hom_eq M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.map (E.counitIso.hom.app x₁))
  have h₂ : pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj (E.functor.obj p₂)) =
      pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₂) :=
    hom_eq M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.map (E.counitIso.hom.app x₂))
  let _ : Category (StackInGroupoids.Hom (StackInGroupoids.ofScheme (Spec (.of K))) X) :=
    Pseudofunctor.StrongTrans.homCategory
  let _ : Setoid (StackInGroupoids.Hom (StackInGroupoids.ofScheme (Spec (.of K))) X) :=
    CategoryTheory.isIsomorphicSetoid _
  have hq : Quotient.mk (CategoryTheory.isIsomorphicSetoid _) p₁ =
      Quotient.mk (CategoryTheory.isIsomorphicSetoid _) p₂ :=
    (h K).1 (h₁.trans (heq.trans h₂.symm))
  obtain ⟨e⟩ := Quotient.exact hq
  exact ⟨(E.counitIso.app x₁).symm ≪≫ E.functor.mapIso e ≪≫ E.counitIso.app x₂⟩

/-- Construct `IsGeometricPointBijection` from surjectivity and injectivity up to isomorphism on
geometric fibre objects `X(Spec K)`. -/
theorem IsGeometricPointBijection.of_obj {X : StackInGroupoids.{u}} {M : AlgSpace.{u}}
    {π : StackInGroupoids.Hom X (ofAlgSpace M)}
    (hSurj : ∀ (K : Type u) [Field K] [IsAlgClosed K] (m : M.obj.obj (op (Spec (.of K)))),
      ∃ x : X.toSchPseudofunctor.obj (.mk (op (Spec (.of K)))),
        pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) = m)
    (hInj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      {x₁ x₂ : X.toSchPseudofunctor.obj (.mk (op (Spec (.of K))))},
      pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₁) =
        pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₂) →
      Nonempty (x₁ ≅ x₂)) :
    IsGeometricPointBijection X M π := by
  intro K _ _
  let E := StackInGroupoids.yonedaEquiv (Spec (.of K)) X
  let _ : Category (StackInGroupoids.Hom (StackInGroupoids.ofScheme (Spec (.of K))) X) :=
    Pseudofunctor.StrongTrans.homCategory
  let _ : Setoid (StackInGroupoids.Hom (StackInGroupoids.ofScheme (Spec (.of K))) X) :=
    CategoryTheory.isIsomorphicSetoid _
  refine ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun p₁ p₂ hp => ?_) hq
    obtain ⟨e⟩ := hInj K hp
    exact Quotient.sound ⟨E.unitIso.app p₁ ≪≫ E.inverse.mapIso e ≪≫ (E.unitIso.app p₂).symm⟩
  · intro m
    obtain ⟨x, hx⟩ := hSurj K m
    refine ⟨Quotient.mk (CategoryTheory.isIsomorphicSetoid _) (E.inverse.obj x), ?_⟩
    exact (hom_eq M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.map (E.counitIso.hom.app x))).trans hx

/-- Construct `IsGeometricPointBijection` from the old inline form: bijectivity on isomorphism
classes of morphisms `schemeStack (Spec K) ⟶ X` with the evaluation map `p ↦ π (p (𝟙 K))`. -/
theorem IsGeometricPointBijection.of_quotient {X : StackInGroupoids.{u}} {M : AlgSpace.{u}}
    {π : StackInGroupoids.Hom X (ofAlgSpace M)}
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K],
      let Pts := StackInGroupoids.Hom (schemeStack (Spec (.of K))) X
      letI : Category Pts := Pseudofunctor.StrongTrans.homCategory
      letI : Setoid Pts := CategoryTheory.isIsomorphicSetoid Pts
      let pointMap : Pts → M.obj.obj (op (Spec (.of K))) := fun p =>
        pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj
          ((p.app ⟨op (Spec (.of K))⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ Spec (.of K))) from
              ULift.up (Discrete.mk (𝟙 (Spec (.of K)))))))
      have pointMap_respects : ∀ p q : Pts, p ≈ q → pointMap p = pointMap q := by
        intro p q h
        rcases h with ⟨e⟩
        exact hom_eq M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.map
          ((e.hom.as.app ⟨op (Spec (.of K))⟩).toNatTrans.app
            (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ Spec (.of K))) from
              ULift.up (Discrete.mk (𝟙 (Spec (.of K)))))))
      Function.Bijective (Quotient.lift pointMap pointMap_respects)) :
    IsGeometricPointBijection X M π := by
  apply IsGeometricPointBijection.of_obj
  · intro K _ _ m
    obtain ⟨q, hq⟩ := (h K).2 m
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    exact ⟨(p.app ⟨op (Spec (.of K))⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ Spec (.of K))) from
        ULift.up (Discrete.mk (𝟙 (Spec (.of K))))), hq⟩
  · intro K _ _ x₁ x₂ heq
    let E := StackInGroupoids.yonedaEquiv (Spec (.of K)) X
    let p₁ := E.inverse.obj x₁
    let p₂ := E.inverse.obj x₂
    have h₁ : pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj (E.functor.obj p₁)) =
        pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₁) :=
      hom_eq M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.map (E.counitIso.hom.app x₁))
    have h₂ : pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj (E.functor.obj p₂)) =
        pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₂) :=
      hom_eq M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.map (E.counitIso.hom.app x₂))
    have hq : Quotient.mk (CategoryTheory.isIsomorphicSetoid _) p₁ =
        Quotient.mk (CategoryTheory.isIsomorphicSetoid _) p₂ :=
      (h K).1 (h₁.trans (heq.trans h₂.symm))
    obtain ⟨e⟩ := Quotient.exact hq
    exact ⟨(E.counitIso.app x₁).symm ≪≫ E.functor.mapIso e ≪≫ E.counitIso.app x₂⟩

end HodgeAtoms.Stack
