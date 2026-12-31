module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.shrink_generators
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.ChartNerveClosed

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Two systems of equations spanning the respective conormals cut out
both closed schemes after any affine base change inverting a common
element that restricts to one on the inner scheme. -/
theorem coneSpecialization_shrinkFrames {P U Z : Scheme.{0}} [IsAffine P] [IsAffine U] [IsAffine Z]
    [IsNoetherianRing Γ(P, ⊤)] (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    (j : Z ⟶ U) [AlgebraicGeometry.IsClosedImmersion j] {σ τ : Type}
    (α : σ → Γ(P, ⊤)) (β : τ → Γ(P, ⊤)) :
    let I := i.ker.ideal ⟨⊤, isAffineOpen_top P⟩
    let J := (j ≫ i).ker.ideal ⟨⊤, isAffineOpen_top P⟩
    I = Ideal.span (Set.range α) ⊔ I ^ 2 →
    J = Ideal.span (Set.range β) ⊔ J ^ 2 →
    ∃ r : Γ(P, ⊤), (j ≫ i).appTop r = 1 ∧
      ∀ {P' U' Z' : Scheme.{0}} [IsAffine P'] (f : P' ⟶ P) (i' : U' ⟶ P') (j' : Z' ⟶ U')
        [AlgebraicGeometry.IsClosedImmersion i'] [AlgebraicGeometry.IsClosedImmersion j'] (g : U' ⟶ U) (h : Z' ⟶ Z), IsPullback i' g f i → IsPullback (j' ≫ i') h f (j ≫ i) →
        IsUnit (f.appTop r) →
        i'.ker.ideal ⟨⊤, isAffineOpen_top P'⟩ = Ideal.span (Set.range (f.appTop ∘ α)) ∧
        (j' ≫ i').ker.ideal ⟨⊤, isAffineOpen_top P'⟩ = Ideal.span (Set.range (f.appTop ∘ β)) := by
  intro I J ha hb
  have aux (L : Ideal Γ(P, ⊤)) {κ : Type} (a : κ → Γ(P, ⊤))
      (e : L = Ideal.span (Set.range a) ⊔ L ^ 2) :
      ∃ r : Γ(P, ⊤), r - 1 ∈ L ∧ ∀ {S : Type} [CommRing S] (f : Γ(P, ⊤) →+* S),
        IsUnit (f r) → L.map f = Ideal.span (Set.range (f ∘ a)) := by
    rw [pow_two] at e
    obtain ⟨r,hr,h⟩ := coneSpecialization_shrinkGenerators L L a a e
      (sup_le (sup_le le_rfl (le_sup_left.trans e.ge)) (Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0)) |>.antisymm' (le_sup_left.trans le_sup_left))
    exact ⟨r,hr,fun f hu => (h f hu).1⟩
  obtain ⟨r,hr,h₁⟩ := aux I α ha
  obtain ⟨s,hs,h₂⟩ := aux J β hb
  have one (Y : Scheme.{0}) (k : Y ⟶ P) [QuasiCompact k] (x : Γ(P, ⊤))
      (hx : x - 1 ∈ k.ker.ideal ⟨⊤, isAffineOpen_top P⟩) : k.appTop x = 1 := by
    rw [Scheme.Hom.ker_apply] at hx
    change k.appTop.hom (x - 1) = 0 at hx
    rw [map_sub,map_one,sub_eq_zero] at hx
    exact hx
  refine ⟨r*s, ?_, ?_⟩
  · rw [map_mul, one Z _ s hs, mul_one, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, one U _ r hr, map_one]
  · intro P' U' Z' _ f i' j' _ _ g h p q hu
    rw [map_mul] at hu
    rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
    unfold I at h₁
    unfold J at h₂
    rw [Scheme.Hom.ker_apply] at h₁ h₂
    exact ⟨(Stacks.AlgebraicGeometry.surjective_and_ker_appTop_of_isPullback p).2.trans
      (h₁ f.appTop.hom (isUnit_of_mul_isUnit_left hu)),
      (Stacks.AlgebraicGeometry.surjective_and_ker_appTop_of_isPullback q).2.trans
      (h₂ f.appTop.hom (isUnit_of_mul_isUnit_right hu))⟩
end HodgeAtoms.Stack
