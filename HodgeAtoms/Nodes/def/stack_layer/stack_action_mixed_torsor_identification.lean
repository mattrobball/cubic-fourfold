module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.object
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.Data.Fintype.Order
public import TauCeti.CategoryTheory.EquivalenceRelation
import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_translator
import StacksFrontier.CategoryTheory.Sites.InheritedTopology.StackOverMap
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

/-- An equivariant map to the torsor identifies the given torsor with its pullback
along the underlying morphism of bases. -/
@[blueprint "stack_action_mixed_torsor_identification"]
theorem stackActionMixedTorsor_isoPullback {S : Scheme.{u}} (G : Grp (Over S))
    {B U : Over S} (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (Q : QuotientStackObj G.X P.E U) (b : U ⟶ B)
    (h : Q.eps ≫ P.π = Q.π ≫ b) :
    ∃ e : Q.E ≅ pullback P.π b, e.hom = pullback.lift Q.eps Q.π h := by
  have : IsModHom G.X Q.eps := Q.isEquivariant
  let φ : Q.E ⟶ pullback P.π b := pullback.lift Q.eps Q.π h
  have hφ₁ : φ ≫ pullback.fst P.π b = Q.eps := pullback.lift_fst _ _ _
  have hφ₂ : φ ≫ pullback.snd P.π b = Q.π := pullback.lift_snd _ _ _
  -- the action on `Q` is over `U`
  have hactQ : ∀ {V : Over S} (g : V ⟶ G.X) (a : V ⟶ Q.E), (g • a) ≫ Q.π = a ≫ Q.π := by
    intro V g a
    rw [CategoryTheory.Hom.smul_def, Category.assoc, Q.isTorsor.actOver, ← Category.assoc,
      CartesianMonoidalCategory.lift_snd]
  -- `φ` is a monomorphism: the translator of two lifts with the same image fixes a point of `P`
  have hmono : Mono φ := by
    constructor
    intro V a a' hφa
    have he : a ≫ Q.eps = a' ≫ Q.eps := by
      have := congrArg (· ≫ pullback.fst P.π b) hφa
      simpa only [Category.assoc, hφ₁] using this
    have hp : a ≫ Q.π = a' ≫ Q.π := by
      have := congrArg (· ≫ pullback.snd P.π b) hφa
      simpa only [Category.assoc, hφ₂] using this
    obtain ⟨g, hg, -⟩ := fppfTorsorSectionTranslator (G := G.X) Q.π a a' hp
    have hfix : g • (a ≫ Q.eps) = a ≫ Q.eps := by
      rw [← IsModHom.map_smul, hg, he]
    obtain ⟨g₀, -, huniq⟩ :=
      fppfTorsorSectionTranslator (G := G.X) P.π (a ≫ Q.eps) (a ≫ Q.eps) rfl
    have hg1 : g = 1 := (huniq g hfix).trans (huniq 1 (one_smul _ _)).symm
    rw [← hg, hg1, one_smul]
  -- the fppf cover of the pullback by the base change of `Q.π`
  let x₁ : pullback P.π b ⟶ P.E := pullback.fst P.π b
  let x₂ : pullback P.π b ⟶ U := pullback.snd P.π b
  have c1 : x₁ ≫ P.π = x₂ ≫ b := pullback.condition
  let f : pullback x₂ Q.π ⟶ pullback P.π b := pullback.fst x₂ Q.π
  let y : pullback x₂ Q.π ⟶ Q.E := pullback.snd x₂ Q.π
  have c2 : f ≫ x₂ = y ≫ Q.π := pullback.condition
  have hsame : (y ≫ Q.eps) ≫ P.π = (f ≫ x₁) ≫ P.π := by
    calc (y ≫ Q.eps) ≫ P.π = y ≫ Q.π ≫ b := by rw [Category.assoc, h]
      _ = (f ≫ x₂) ≫ b := by rw [c2, Category.assoc]
      _ = (f ≫ x₁) ≫ P.π := by rw [Category.assoc, Category.assoc, c1]
  obtain ⟨g, hg, -⟩ := fppfTorsorSectionTranslator (G := G.X) P.π (y ≫ Q.eps) (f ≫ x₁) hsame
  let θ : pullback x₂ Q.π ⟶ Q.E := g • y
  have hθφ : θ ≫ φ = f := by
    apply pullback.hom_ext
    · rw [Category.assoc, hφ₁]
      exact (IsModHom.map_smul Q.eps g y).trans hg
    · rw [Category.assoc, hφ₂]
      exact (hactQ g y).trans c2.symm
  have hpb : IsPullback f.left y.left x₂.left Q.π.left :=
    (Stacks.CategoryTheory.Over.isPullback_iff_left f y x₂ Q.π pullback.condition).1
      (IsPullback.of_hasPullback x₂ Q.π)
  have : Flat f.left :=
    MorphismProperty.of_isPullback (P := @Flat) hpb.flip Q.isTorsor.isFlat
  have : Surjective f.left :=
    MorphismProperty.of_isPullback (P := @Surjective) hpb.flip Q.isTorsor.isSurjective
  have : LocallyOfFinitePresentation f.left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hpb.flip
      Q.isTorsor.locallyOfFinitePresentation
  have : EffectiveEpi f.left := inferInstance
  -- descend `θ` along the effective epimorphism `f`
  have hcompat : ∀ {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ (pullback x₂ Q.π).left),
      g₁ ≫ f.left = g₂ ≫ f.left → g₁ ≫ θ.left = g₂ ≫ θ.left := by
    intro Z g₁ g₂ hg₁₂
    let Z' : Over S := Over.mk (g₁ ≫ (pullback x₂ Q.π).hom)
    let k₁ : Z' ⟶ pullback x₂ Q.π := Over.homMk g₁ rfl
    let k₂ : Z' ⟶ pullback x₂ Q.π := Over.homMk g₂ (by
      have hw : f.left ≫ (pullback P.π b).hom = (pullback x₂ Q.π).hom := Over.w f
      change g₂ ≫ (pullback x₂ Q.π).hom = g₁ ≫ (pullback x₂ Q.π).hom
      rw [← hw, ← Category.assoc, ← hg₁₂, Category.assoc])
    have hk : k₁ ≫ f = k₂ ≫ f := Over.OverMorphism.ext hg₁₂
    have hkθ : k₁ ≫ θ = k₂ ≫ θ := by
      rw [← cancel_mono φ, Category.assoc, Category.assoc, hθφ, hk]
    exact congrArg CommaMorphism.left hkθ
  let ψl : (pullback P.π b).left ⟶ Q.E.left := EffectiveEpi.desc f.left θ.left hcompat
  have hψl : f.left ≫ ψl = θ.left := EffectiveEpi.fac f.left θ.left hcompat
  let ψ : pullback P.π b ⟶ Q.E := Over.homMk ψl (by
    rw [← cancel_epi f.left, ← Category.assoc, hψl, Over.w θ, Over.w f])
  have hψφ : ψ ≫ φ = 𝟙 (pullback P.π b) := by
    apply Over.OverMorphism.ext
    rw [← cancel_epi f.left, Over.comp_left, Over.id_left, Category.comp_id, ← Category.assoc]
    change (f.left ≫ ψl) ≫ φ.left = f.left
    rw [hψl]
    exact congrArg CommaMorphism.left hθφ
  have hφψ : φ ≫ ψ = 𝟙 Q.E := by
    rw [← cancel_mono φ, Category.assoc, hψφ, Category.comp_id, Category.id_comp]
  exact ⟨⟨φ, ψ, hφψ, hψφ⟩, rfl⟩

end HodgeAtoms.Stack
