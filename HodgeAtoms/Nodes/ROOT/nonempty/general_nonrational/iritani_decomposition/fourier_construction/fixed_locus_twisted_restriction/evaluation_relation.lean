module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_unramified
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.CategoryTheory.Comma.Over

public section
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry (dualNumberToBase)
open TauCeti.AlgebraicGeometry (IsFirstOrderThickening)
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "D" => Spec (CommRingCat.of (DualNumber ℂ))

variable {U R Y : Scheme.{0}} (p : U ⟶ S) (q : Y ⟶ S)
    (f : U ⟶ Y) (hf : f ≫ q = p) [LocallyOfFiniteType p] [LocallyOfFiniteType f]
    (t s : R ⟶ U) [Etale t]
    (d : U ⟶ R) (dt : d ≫ t = 𝟙 U) (ds : d ≫ s = 𝟙 U)
    (hu : ∀ u v : S ⟶ R, (u ≫ t) ≫ p = 𝟙 S →
      u ≫ t = v ≫ t → u ≫ s = v ≫ s → u = v)
    (hd : ∀ a b : D ⟶ U, a ≫ p = dualNumberToBase ℂ → a ≫ f = b ≫ f →
      ∃ w : D ⟶ R, w ≫ t = a ∧ w ≫ s = b)

include hf dt ds hu hd in
theorem seidelRelationDual : FormallyUnramified f := by
  apply seidelUnramifiedDual f p q hf
  intro a b ha hred hab
  let i : S ⟶ D := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)
  obtain ⟨w,ht,hs⟩ := hd a b ha hab
  have h₀ : i ≫ dualNumberToBase ℂ = 𝟙 _ := by
    unfold i dualNumberToBase
    rw [← Spec.map_comp, ← Spec.map_id]
    rfl
  have hi : IsFirstOrderThickening i := IsFirstOrderThickening.SpecMap_fstHom (R := ℂ) (M := ℂ)
  have h : w = a ≫ d := by
    apply FormallyUnramified.hom_ext i (IsFirstOrderThickening.isNilpotent_ker i) t
    · apply hu
      · rw [Category.assoc i w t, ht, Category.assoc, ha, h₀]
      · simp only [Category.assoc, ht, dt, Category.comp_id]
      · simp only [Category.assoc, hs, ds, Category.comp_id]
        exact hred.symm
    · rw [ht, Category.assoc, dt, Category.comp_id]
  rw [h, Category.assoc, ds, Category.comp_id] at hs
  exact hs

include hf dt ds hu hd in
theorem seidelRelationIso (c : t ≫ f = s ≫ f)
    (hp : ∀ a b : S ⟶ U, a ≫ p = 𝟙 _ → a ≫ f = b ≫ f →
      ∃ w : S ⟶ R, w ≫ t = a ∧ w ≫ s = b) :
    IsIso (pullback.lift t s c) := by
  have hu' : FormallyUnramified f := seidelRelationDual p q f hf t s d dt ds hu hd
  let l := pullback.lift t s c
  let a := pullback.fst f f
  let b := pullback.snd f f
  have ht : l ≫ a = t := pullback.lift_fst _ _ _
  have hs : l ≫ b = s := pullback.lift_snd _ _ _
  have hlt : Etale (l ≫ a) := ht.symm ▸ ‹Etale t›
  have ha : FormallyUnramified a := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @FormallyUnramified) (IsPullback.of_hasPullback f f).flip hu'
  have hl : Etale l := Etale.of_comp l a
  let B : Over S := Over.mk (a ≫ p)
  let A : Over S := Over.mk (t ≫ p)
  let m : A ⟶ B := Over.homMk l (by
    change l ≫ a ≫ p = t ≫ p
    rw [← Category.assoc, ht])
  have hb : LocallyOfFiniteType B.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst f f ≫ p))
  have hm : Etale m.left := hl
  apply seidelEtaleIso m
  constructor
  · intro u v h
    have e : u.left ≫ l = v.left ≫ l := congrArg (fun x : ComplexPoint B => x.left) h
    apply Over.OverMorphism.ext
    apply hu
    · rw [Category.assoc]
      exact u.w
    · simpa only [Category.assoc,ht] using congrArg (· ≫ a) e
    · simpa only [Category.assoc,hs] using congrArg (· ≫ b) e
  · intro z
    obtain ⟨w,hw,hw'⟩ := hp (z.left ≫ a) (z.left ≫ b)
      ((Category.assoc _ _ _).trans z.w) (by rw [Category.assoc,Category.assoc,pullback.condition])
    have hw₀ : w ≫ t ≫ p = 𝟙 _ := by rw [← Category.assoc,hw,Category.assoc]; exact z.w
    refine ⟨Over.homMk w hw₀, Over.OverMorphism.ext ?_⟩
    change w ≫ l = z.left
    apply pullback.hom_ext
    · rw [Category.assoc, ht, hw]
    · rw [Category.assoc, hs, hw']
end HodgeAtoms
