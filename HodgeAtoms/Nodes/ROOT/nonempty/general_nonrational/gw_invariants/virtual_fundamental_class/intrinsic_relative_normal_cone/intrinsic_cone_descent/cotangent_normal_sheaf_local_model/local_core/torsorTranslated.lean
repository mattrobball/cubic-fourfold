module

public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_object
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.isom_translate
import Mathlib.AlgebraicGeometry.EffectiveEpi
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms.Stack.CotangentLocal

universe u
variable {S : Scheme.{u}} {G P T : Over S} [GrpObj G] [ModObj G P]


theorem flatCover_factor {B E Y : Over S} (π : E ⟶ B)
    [Flat π.left] [Surjective π.left] [LocallyOfFinitePresentation π.left] (k : E ⟶ Y)
    (H : ∀ (T : Over S) (l₁ l₂ : T ⟶ E), l₁ ≫ π = l₂ ≫ π → l₁ ≫ k = l₂ ≫ k) :
    ∃ g : B ⟶ Y, π ≫ g = k := by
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

variable {E : Over S} (p : E ⟶ T) [Flat p.left] [Surjective p.left]
  [LocallyOfFinitePresentation p.left] (Y Z : QuotientStackObj G P T)

theorem coverTranslated_test {W B : Over S} (t : W ⟶ T) (a b : W ⟶ B)
    (h : ∀ (V : Over S) (k : V ⟶ W) (x : V ⟶ E), x ≫ p = k ≫ t →
      k ≫ a = k ≫ b) : a = b := by
  let q := pullback.snd p t
  have sq := (IsPullback.of_hasPullback p t).map (Over.forget S)
  have : Flat q.left := MorphismProperty.of_isPullback (P := @Flat) sq (inferInstanceAs (Flat p.left))
  have : Surjective q.left := MorphismProperty.of_isPullback (P := @Surjective) sq (inferInstanceAs (Surjective p.left))
  have : LocallyOfFinitePresentation q.left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sq (inferInstanceAs (LocallyOfFinitePresentation p.left))
  have e : q ≫ a = q ≫ b := h _ q (pullback.fst p t) pullback.condition
  apply Over.OverMorphism.ext
  apply (cancel_epi q.left).mp
  exact congrArg CommaMorphism.left e

theorem coverTranslated_descend (u : E ⟶ Y.E) (v : E ⟶ Z.E)
    (hu : u ≫ Y.π = p)
    (hc : ∀ (W : Over S) (x x' : W ⟶ E), x ≫ p = x' ≫ p →
      ∃ c : W ⟶ G, c • (x ≫ u) = x' ≫ u ∧ c • (x ≫ v) = x' ≫ v) :
    ∃ f : Y.E ⟶ Z.E, ∀ (W : Over S) (x : W ⟶ E) (g : W ⟶ G),
      (g • (x ≫ u)) ≫ f = g • (x ≫ v) := by
  let q := pullback.snd p Y.π
  have sq := (IsPullback.of_hasPullback p Y.π).map (Over.forget S)
  have : Flat q.left := MorphismProperty.of_isPullback (P := @Flat) sq (inferInstanceAs (Flat p.left))
  have : Surjective q.left := MorphismProperty.of_isPullback (P := @Surjective) sq (inferInstanceAs (Surjective p.left))
  have : LocallyOfFinitePresentation q.left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sq (inferInstanceAs (LocallyOfFinitePresentation p.left))

  let l : (pullback p Y.π) ⟶ E := pullback.fst p Y.π
  have hl : l ≫ p = q ≫ Y.π := pullback.condition
  obtain ⟨a, ha, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) Y.π
    (l ≫ u) q (by rw [Category.assoc, hu, hl])
  let w := a • (l ≫ v)
  have hw (W : Over S) (k : W ⟶ (pullback p Y.π)) (x : W ⟶ E) (g : W ⟶ G)
      (h : k ≫ q = g • (x ≫ u)) : k ≫ w = g • (x ≫ v) := by
    have hp : (k ≫ l) ≫ p = x ≫ p := by
      rw [Category.assoc, hl, ← Category.assoc, h, Hom.smul_def, Category.assoc,
        Y.isTorsor.actOver, lift_snd_assoc, Category.assoc, hu]
    obtain ⟨c, hcu, hcv⟩ := hc W (k ≫ l) x hp
    have he : k ≫ a = g * c := by
      have hk : (k ≫ a) • ((k ≫ l) ≫ u) = k ≫ q := by
        rw [Category.assoc, ← ModObj.comp_smul, ha]
      have hg : (g * c) • ((k ≫ l) ≫ u) = k ≫ q := by rw [mul_smul, hcu, h]
      exact (IsFppfGTorsor.existsUnique_smul_eq (G := G) Y.π ((k ≫ l) ≫ u)
        (k ≫ q) (by rw [Category.assoc, hu, hp, h, Hom.smul_def, Category.assoc,
          Y.isTorsor.actOver, lift_snd_assoc, Category.assoc, hu])).unique hk hg
    dsimp only [w]
    rw [ModObj.comp_smul, he, mul_smul, ← Category.assoc k l, hcv]
  obtain ⟨f, hf⟩ := flatCover_factor q w (by
    intro W j k hjk
    have hk : k ≫ q = (k ≫ a) • ((k ≫ l) ≫ u) := by
      rw [Category.assoc, ← ModObj.comp_smul, ha]
    exact (hw W j _ _ (hjk.trans hk)).trans (hw W k _ _ hk).symm)
  refine ⟨f, fun W x g => ?_⟩
  have hp : x ≫ p = (g • (x ≫ u)) ≫ Y.π := by
    rw [Hom.smul_def, Category.assoc, Y.isTorsor.actOver, lift_snd_assoc, Category.assoc, hu]
  let k : W ⟶ (pullback p Y.π) := pullback.lift x _ hp
  have hk : k ≫ q = g • (x ≫ u) := pullback.lift_snd _ _ _
  exact (congrArg (· ≫ f) hk.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (k ≫ ·) hf).trans (hw W k x g hk)))

theorem coverTranslated_hom (u : E ⟶ Y.E) (v : E ⟶ Z.E)
    (hu : u ≫ Y.π = p) (hv : v ≫ Z.π = p) (he : u ≫ Y.eps = v ≫ Z.eps)
    (hc : ∀ (W : Over S) (x x' : W ⟶ E), x ≫ p = x' ≫ p →
      ∃ c : W ⟶ G, c • (x ≫ u) = x' ≫ u ∧ c • (x ≫ v) = x' ≫ v) :
    ∃! F : Y ⟶ Z, u ≫ F.u = v := by
  obtain ⟨f, hf⟩ := coverTranslated_descend p Y Z u v hu hc
  obtain ⟨r, hr⟩ := coverTranslated_descend p Z Y v u hv (by
    intro W x x' h
    obtain ⟨c, a, b⟩ := hc W x x' h
    exact ⟨c, b, a⟩)
  have test {B : Over S} (a b : Y.E ⟶ B)
      (h : ∀ (W : Over S) (x : W ⟶ E) (g : W ⟶ G),
        (g • (x ≫ u)) ≫ a = (g • (x ≫ u)) ≫ b) : a = b := by
    apply coverTranslated_test p Y.π
    intro W k x hk
    obtain ⟨g, hg, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) Y.π
      (x ≫ u) k (by rw [Category.assoc, hu, hk])
    rw [← hg]
    exact h W x g
  have hi : IsIso f := by
    refine ⟨r, test _ _ ?_, coverTranslated_test p Z.π _ _ ?_⟩
    · intro W x g
      rw [← Category.assoc, hf, hr, Category.comp_id]
    · intro W k x hk
      obtain ⟨g, hg, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) Z.π
        (x ≫ v) k (by rw [Category.assoc, hv, hk])
      rw [← hg, ← Category.assoc, hr, hf, Category.comp_id]
  have ht : f ≫ Z.π = Y.π := by
    apply test
    intro W x g
    rw [← Category.assoc, hf, Hom.smul_def, Category.assoc, Z.isTorsor.actOver,
      lift_snd_assoc, Category.assoc, hv, Hom.smul_def, Category.assoc,
      Y.isTorsor.actOver, lift_snd_assoc, Category.assoc, hu]
  have hp : f ≫ Z.eps = Y.eps := by
    apply test
    intro W x g
    rw [← Category.assoc, hf, IsModHom.map_smul, IsModHom.map_smul,
      Category.assoc, Category.assoc, he]
  have hm : IsModHom G f := by
    refine { smul_hom := ?_ }
    apply coverTranslated_test p (snd G Y.E ≫ Y.π)
    intro W k x hk
    obtain ⟨g, hg, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) Y.π
      (x ≫ u) (k ≫ snd G Y.E) (by rw [Category.assoc, hu, hk, Category.assoc])
    have a : k ≫ γ[G, Y.E] = (k ≫ fst G Y.E) • (k ≫ snd G Y.E) := by
      rw [Hom.smul_def, ← comp_lift, lift_fst_snd, Category.comp_id]
    have b : k ≫ (G ◁ f) ≫ γ[G, Z.E] = (k ≫ fst G Y.E) • ((k ≫ snd G Y.E) ≫ f) := by
      rw [Hom.smul_def, ← lift_whiskerLeft_assoc, ← comp_lift, lift_fst_snd, Category.comp_id]
    change k ≫ γ[G, Y.E] ≫ f = k ≫ (G ◁ f) ≫ γ[G, Z.E]
    rw [b, ← Category.assoc, a, ← hg, ← mul_smul, hf, hf, mul_smul]
  refine ⟨⟨f, ht, hi, hm, hp⟩, ?_, ?_⟩
  · simpa using hf E (𝟙 E) 1
  · intro F hF
    apply QuotientStackHom.ext
    change F.u = f
    apply test
    intro W x g
    rw [IsModHom.map_smul, Category.assoc, hF, hf]

variable (X₀ Y₀ Z₀ : QuotientStackObj G P T)

theorem torsorTranslated_test {W B : Over S} (t : W ⟶ T) (a b : W ⟶ B)
    (h : ∀ (V : Over S) (k : V ⟶ W) (x : V ⟶ X₀.E), x ≫ X₀.π = k ≫ t →
      k ≫ a = k ≫ b) : a = b := by
  have := X₀.isTorsor.isFlat
  have := X₀.isTorsor.isSurjective
  have := X₀.isTorsor.locallyOfFinitePresentation
  exact coverTranslated_test X₀.π t a b h

theorem torsorTranslated_descend (u : X₀.E ⟶ Y₀.E) (v : X₀.E ⟶ Z₀.E)
    (hu : u ≫ Y₀.π = X₀.π)
    (hc : ∀ (W : Over S) (x x' : W ⟶ X₀.E), x ≫ X₀.π = x' ≫ X₀.π →
      ∃ c : W ⟶ G, c • (x ≫ u) = x' ≫ u ∧ c • (x ≫ v) = x' ≫ v) :
    ∃ f : Y₀.E ⟶ Z₀.E, ∀ (W : Over S) (x : W ⟶ X₀.E) (g : W ⟶ G),
      (g • (x ≫ u)) ≫ f = g • (x ≫ v) := by
  have := X₀.isTorsor.isFlat
  have := X₀.isTorsor.isSurjective
  have := X₀.isTorsor.locallyOfFinitePresentation
  exact coverTranslated_descend X₀.π Y₀ Z₀ u v hu hc

theorem torsorTranslated_hom (u : X₀.E ⟶ Y₀.E) (v : X₀.E ⟶ Z₀.E)
    (hu : u ≫ Y₀.π = X₀.π) (hv : v ≫ Z₀.π = X₀.π) (he : u ≫ Y₀.eps = v ≫ Z₀.eps)
    (hc : ∀ (W : Over S) (x x' : W ⟶ X₀.E), x ≫ X₀.π = x' ≫ X₀.π →
      ∃ c : W ⟶ G, c • (x ≫ u) = x' ≫ u ∧ c • (x ≫ v) = x' ≫ v) :
    ∃! F : Y₀ ⟶ Z₀, u ≫ F.u = v := by
  have := X₀.isTorsor.isFlat
  have := X₀.isTorsor.isSurjective
  have := X₀.isTorsor.locallyOfFinitePresentation
  exact coverTranslated_hom X₀.π Y₀ Z₀ u v hu hv he hc

end HodgeAtoms.Stack.CotangentLocal
