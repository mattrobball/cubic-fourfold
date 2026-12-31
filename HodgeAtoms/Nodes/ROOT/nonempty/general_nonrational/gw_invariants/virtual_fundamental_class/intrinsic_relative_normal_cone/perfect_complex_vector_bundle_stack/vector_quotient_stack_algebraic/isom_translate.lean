module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import Mathlib.AlgebraicGeometry.EffectiveEpi
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Translating isomorphisms of `G`-torsors by sections of a commutative group
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- To show that `E → B` satisfies the torsor isomorphism condition it suffices that two points of
`E` over the same point of `B` differ by exactly one element of the group. -/
@[blueprint "fppf_torsor_map_isIso_of_existsUnique"]
theorem isIso_fppfTorsorMap_of_existsUnique {G B E : Over S} [GrpObj G] [ModObj G E] (π : E ⟶ B)
    (hπ : γ[G, E] ≫ π = snd G E ≫ π)
    (H : ∀ (W : Over S) (e e' : W ⟶ E), e ≫ π = e' ≫ π →
      ∃! g : W ⟶ G, CartesianMonoidalCategory.lift g e ≫ γ[G, E] = e') :
    IsIso (fppfTorsorMap π hπ) := by
  let W₀ : Over S := Over.mk (pullback.snd π.left π.left ≫ E.hom)
  let e : W₀ ⟶ E := Over.homMk (pullback.snd π.left π.left) rfl
  let e' : W₀ ⟶ E := Over.homMk (pullback.fst π.left π.left) (by
    change pullback.fst π.left π.left ≫ E.hom = pullback.snd π.left π.left ≫ E.hom
    rw [← Over.w π, ← Category.assoc, pullback.condition, Category.assoc])
  have he : e ≫ π = e' ≫ π := Over.OverMorphism.ext pullback.condition.symm
  obtain ⟨g, hg, -⟩ := H W₀ e e' he
  refine ⟨(CartesianMonoidalCategory.lift g e).left, ?_, ?_⟩
  · have hT : (G ⊗ E).hom = fppfTorsorMap π hπ ≫ W₀.hom := by
      change (G ⊗ E).hom = fppfTorsorMap π hπ ≫ pullback.snd π.left π.left ≫ E.hom
      rw [← Category.assoc, fppfTorsorMap_snd]
      exact (Over.w (snd G E)).symm
    let w : G ⊗ E ⟶ W₀ := Over.homMk (fppfTorsorMap π hπ) hT.symm
    have hwe : w ≫ e = snd G E := Over.OverMorphism.ext (fppfTorsorMap_snd π hπ)
    have hwe' : w ≫ e' = γ[G, E] := Over.OverMorphism.ext (fppfTorsorMap_fst π hπ)
    have h₁ : CartesianMonoidalCategory.lift (w ≫ g) (snd G E) ≫ γ[G, E] = γ[G, E] := by
      rw [← hwe, ← comp_lift, Category.assoc, hg, hwe']
    have h₂ : CartesianMonoidalCategory.lift (fst G E) (snd G E) ≫ γ[G, E] = γ[G, E] := by
      rw [lift_fst_snd, Category.id_comp]
    have h₃ : w ≫ g = fst G E := by
      refine (H (G ⊗ E) (snd G E) γ[G, E] ?_).unique h₁ h₂
      exact hπ.symm
    have h₄ : w ≫ CartesianMonoidalCategory.lift g e = 𝟙 (G ⊗ E) := by
      rw [comp_lift, h₃, hwe, lift_fst_snd]
    exact congrArg CommaMorphism.left h₄
  · apply pullback.hom_ext
    · rw [Category.assoc, fppfTorsorMap_fst, Category.id_comp, ← Over.comp_left, hg]
      rfl
    · rw [Category.assoc, fppfTorsorMap_snd, Category.id_comp, ← Over.comp_left, lift_snd]
      rfl

/-- A morphism out of the total space of an fppf torsor which takes the same value on points over
the same point of the base factors through the base. -/
@[blueprint "fppf_torsor_factor_invariant"]
theorem fppfTorsor_exists_factor {G B E Y : Over S} [GrpObj G] [ModObj G E] (π : E ⟶ B)
    [IsFppfGTorsor (G := G) π] (k : E ⟶ Y)
    (H : ∀ (T : Over S) (l₁ l₂ : T ⟶ E), l₁ ≫ π = l₂ ≫ π → l₁ ≫ k = l₂ ≫ k) :
    ∃ g : B ⟶ Y, π ≫ g = k := by
  have := IsFppfGTorsor.isFlat (G := G) (π := π)
  have := IsFppfGTorsor.isSurjective (G := G) (π := π)
  have := IsFppfGTorsor.locallyOfFinitePresentation (G := G) (π := π)
  have hk : ∀ {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ E.left), g₁ ≫ π.left = g₂ ≫ π.left →
      g₁ ≫ k.left = g₂ ≫ k.left := by
    intro Z g₁ g₂ h
    let T : Over S := Over.mk (g₁ ≫ E.hom)
    let l₁ : T ⟶ E := Over.homMk g₁ rfl
    let l₂ : T ⟶ E := Over.homMk g₂ (by
      change g₂ ≫ E.hom = g₁ ≫ E.hom
      rw [← Over.w π, ← Category.assoc, ← h, Category.assoc])
    exact congrArg CommaMorphism.left (H T l₁ l₂ (Over.OverMorphism.ext h))
  let d : B.left ⟶ Y.left := EffectiveEpi.desc π.left k.left hk
  have hd : π.left ≫ d = k.left := EffectiveEpi.fac _ _ _
  have : d ≫ Y.hom = B.hom := by
    rw [← cancel_epi π.left, ← Category.assoc, hd, Over.w k, Over.w π]
  exact ⟨Over.homMk d this, Over.OverMorphism.ext hd⟩

end HodgeAtoms.Stack
