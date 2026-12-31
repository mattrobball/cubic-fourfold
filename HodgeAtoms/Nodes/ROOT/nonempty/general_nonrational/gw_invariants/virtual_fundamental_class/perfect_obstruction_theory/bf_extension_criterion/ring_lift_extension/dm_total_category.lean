module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.InheritedTopology.Stack
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import StacksFrontier.CategoryTheory.Sites.Descent.CoGrothendieckIsStack
import StacksFrontier.CategoryTheory.Sites.Stack.SquareCocone
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_stack_automorphism_thickening

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.CategoryTheory
open CategoryTheory.Pseudofunctor CategoryTheory.Functor

namespace HodgeAtoms.Stack

universe w u

/-- The total category of a stack in groupoids over schemes is fibred in groupoids. -/
theorem totalCategory_isFiberedInGroupoids (X : StackInGroupoids.{u}) :
    Stacks.CategoryTheory.Functor.IsFiberedInGroupoids
      (CoGrothendieck.forget X.toSchPseudofunctor) := by
  refine Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.mk' fun S => ⟨fun {a b} f => ?_⟩
  let E := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor.{u, u + 1, u, u + 1}
    X.toSchPseudofunctor S
  have hE : E.IsEquivalence :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isEquivalence_fiberFunctor.{u, u + 1, u, u + 1}
      X.toSchPseudofunctor S
  have : IsIso (E.inv.map f) := (X.isGroupoid S).all_isIso _
  exact isIso_of_reflects_iso f E.inv

/-- The total category of a stack in groupoids over schemes is a stack in groupoids for the fppf
topology, in the covering-family form. -/
theorem totalCategory_isStackInGroupoids (X : StackInGroupoids.{u}) :
    Stacks.CategoryTheory.Functor.IsStackInGroupoids.{w}
      (CoGrothendieck.forget X.toSchPseudofunctor) Scheme.fppfTopology :=
  Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isStackInGroupoids_forget.{w, u, u + 1, u, u + 1}
    X.toSchPseudofunctor X.isStack
    (totalCategory_isFiberedInGroupoids X)

/-- An isomorphism can be cancelled on the right of an equality of morphisms. -/
private theorem eq_of_comp_isIso {C : Type*} [Category* C] {a b c : C} {f g : a ⟶ b}
    {k : b ⟶ c} (hk : IsIso k) (h : f ≫ k = g ≫ k) : f = g :=
  (cancel_mono k).1 h

/-- An endomorphism over the identity in the total category of a Deligne-Mumford stack is the
identity if it becomes so after a surjective morphism of schemes. -/
private theorem totalCategory_vertical_eq_id {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {r₀ r : CoGrothendieck X.toSchPseudofunctor} (n : r₀ ⟶ r) [Surjective n.base]
    (γ : r.fiber ⟶ r.fiber)
    (h : n ≫ (CoGrothendieck.ι X.toSchPseudofunctor r.base).map γ =
      n ≫ (CoGrothendieck.ι X.toSchPseudofunctor r.base).map (𝟙 r.fiber)) : γ = 𝟙 _ := by
  let F := X.toSchPseudofunctor
  have h1 := (CoGrothendieck.Hom.congr h).trans
    ((congrArg (_ ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _))
  have hiso : IsIso n.fiber := (X.isGroupoid r₀.base).all_isIso _
  have h2 : (F.map n.base.op.toLoc).toFunctor.map (γ ≫ (F.mapId ⟨op r.base⟩).inv.toNatTrans.app r.fiber) ≫
        (F.mapComp (𝟙 r.base).op.toLoc n.base.op.toLoc).inv.toNatTrans.app r.fiber =
      (F.map n.base.op.toLoc).toFunctor.map
          (𝟙 r.fiber ≫ (F.mapId ⟨op r.base⟩).inv.toNatTrans.app r.fiber) ≫
        (F.mapComp (𝟙 r.base).op.toLoc n.base.op.toLoc).inv.toNatTrans.app r.fiber :=
    (cancel_epi n.fiber).1 h1
  have hiso2 : IsIso ((F.mapComp (𝟙 r.base).op.toLoc n.base.op.toLoc).inv.toNatTrans.app r.fiber) :=
    (X.isGroupoid r₀.base).all_isIso _
  have h3 := eq_of_comp_isIso hiso2 h2
  have h3' := ((F.map n.base.op.toLoc).toFunctor.map_comp γ
      ((F.mapId ⟨op r.base⟩).inv.toNatTrans.app r.fiber)).symm.trans
    (h3.trans ((F.map n.base.op.toLoc).toFunctor.map_comp (𝟙 r.fiber)
      ((F.mapId ⟨op r.base⟩).inv.toNatTrans.app r.fiber)))
  have hiso3 : IsIso ((F.map n.base.op.toLoc).toFunctor.map
      ((F.mapId ⟨op r.base⟩).inv.toNatTrans.app r.fiber)) := (X.isGroupoid r₀.base).all_isIso _
  have h4 := eq_of_comp_isIso hiso3 h3'
  have : IsIso γ := (X.isGroupoid r.base).all_isIso _
  exact dmStackAut_eq_id_of_surjective hX n.base (asIso γ)
    (h4.trans ((F.map n.base.op.toLoc).toFunctor.map_id r.fiber))

/-- Two morphisms of the total category of a Deligne-Mumford stack over the same morphism of
schemes agree if they agree after a surjective morphism of schemes. -/
theorem totalCategory_hom_eq_of_surjective {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {W₀ W Z : Scheme.{u}} (j : W₀ ⟶ W) [Surjective j] (f : W ⟶ Z)
    {r₀ r x : CoGrothendieck X.toSchPseudofunctor} (n : r₀ ⟶ r) (m₁ m₂ : r ⟶ x)
    (hn : (CoGrothendieck.forget X.toSchPseudofunctor).IsHomLift j n)
    (h₁ : (CoGrothendieck.forget X.toSchPseudofunctor).IsHomLift f m₁)
    (h₂ : (CoGrothendieck.forget X.toSchPseudofunctor).IsHomLift f m₂)
    (h : n ≫ m₁ = n ≫ m₂) : m₁ = m₂ := by
  let p := CoGrothendieck.forget X.toSchPseudofunctor
  have hg := totalCategory_isFiberedInGroupoids X
  obtain rfl : r.base = W := IsHomLift.domain_eq p f m₁
  let ε : r ⟶ r := hg.fill (f := f) (g := 𝟙 _) (f' := f) (Category.id_comp f).symm m₂ m₁
  have hε : p.IsHomLift (𝟙 r.base) ε := hg.fill_isHomLift _ _ _
  have eε : ε ≫ m₂ = m₁ := hg.fill_fac _ _ _
  have hnε : n ≫ ε = n := by
    have h1 : p.IsHomLift (j ≫ 𝟙 _) (n ≫ ε) := inferInstance
    rw [Category.comp_id] at h1
    exact hg.hom_ext (f := f) j m₂ (by rw [Category.assoc, eε, h])
  obtain ⟨γ, hγ⟩ : ∃ γ : r.fiber ⟶ r.fiber,
      (CoGrothendieck.ι X.toSchPseudofunctor r.base).map γ = ε := by
    let E := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor.{u, u + 1, u, u + 1}
      X.toSchPseudofunctor r.base
    have hE : E.IsEquivalence :=
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isEquivalence_fiberFunctor.{u, u + 1, u, u + 1}
        X.toSchPseudofunctor r.base
    let ε' : E.obj r.fiber ⟶ E.obj r.fiber := ⟨ε, hε⟩
    obtain ⟨γ, hγ⟩ := E.map_surjective ε'
    exact ⟨γ, congrArg Fiber.fiberInclusion.map hγ⟩
  have hsurj : Surjective n.base := by
    have h1 : p.map n = _ := IsHomLift.fac' p j n
    have h2 : Surjective (p.map n) := by
      rw [h1]
      infer_instance
    exact h2
  let ιr := CoGrothendieck.ι X.toSchPseudofunctor r.base
  have e1 : n ≫ ιr.map γ = n := (congrArg (fun t : r ⟶ r => n ≫ t) hγ).trans hnε
  have e2 : n ≫ ιr.map (𝟙 r.fiber) = n :=
    (congrArg (fun t : r ⟶ r => n ≫ t) (ιr.map_id r.fiber)).trans (Category.comp_id n)
  have hγ1 : γ = 𝟙 _ := totalCategory_vertical_eq_id hX n γ (e1.trans e2.symm)
  have hε1 : ε = 𝟙 r := hγ.symm.trans ((congrArg ιr.map hγ1).trans (ιr.map_id r.fiber))
  exact eε.symm.trans ((congrArg (· ≫ m₂) hε1).trans (Category.id_comp m₂))

end HodgeAtoms.Stack
