module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Topology.LocallyFinite
import TauCeti.AlgebraicGeometry.Limits.Coproduct

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

/-- A finite graph whose coboundary map is surjective over every field admits a proper
two-colouring of its vertices. -/
theorem twoColourPushout_C0 {W : Type u} {m : ℕ} (src tgt : W → Fin m)
    (htree : ∀ (κ : Type u) [Field κ] (b : W → κ),
      ∃ a : Fin m → κ, ∀ w, a (src w) - a (tgt w) = b w) :
    ∃ c : Fin m → Bool, ∀ w, c (tgt w) = !c (src w) := by
  classical
  have hz2 : ∀ x y : ZMod 2, x - y = 1 → decide (y = 0) = !decide (x = 0) := by
    decide
  obtain ⟨a, ha⟩ := htree (ULift.{u} (ZMod 2)) (fun _ => ULift.up (1 : ZMod 2))
  refine ⟨fun k => decide ((a k).down = 0), fun w => ?_⟩
  exact hz2 (a (src w)).down (a (tgt w)).down (congrArg ULift.down (ha w))

/-- Given a two-colouring of the components such that each gluing pair joins opposite colours
and the gluing sections are pairwise disjoint at each component, a scheme `Q` satisfying the
gluing universal property is the pushout of the two-coloured coproducts along two closed
immersions from the coproduct of copies of the base `S`. -/
theorem twoColourPushout_C1 {S : Scheme.{u}} {m : ℕ} (X : Fin m → Scheme.{u})
    {W : Type u} [Finite W]
    (src tgt : W → Fin m) (s : ∀ w, S ⟶ X (src w)) (t : ∀ w, S ⟶ X (tgt w))
    [∀ w, IsClosedImmersion (s w)] [∀ w, IsClosedImmersion (t w)]
    (c : Fin m → Bool) (hc : ∀ w, c (tgt w) = !c (src w))
    (hss : ∀ w w' (p p' : S), (⟨src w, s w p⟩ : Σ i, X i) = ⟨src w', s w' p'⟩ → w = w')
    (htt : ∀ w w' (p p' : S), (⟨tgt w, t w p⟩ : Σ i, X i) = ⟨tgt w', t w' p'⟩ → w = w')
    (hst : ∀ w w' (p p' : S), (⟨src w, s w p⟩ : Σ i, X i) ≠ ⟨tgt w', t w' p'⟩)
    (Q : Scheme.{u}) (ι : ∀ i, X i ⟶ Q)
    (hident : ∀ w, s w ≫ ι (src w) = t w ≫ ι (tgt w))
    (hdesc : ∀ (Z : Scheme.{u}) (f : ∀ i, X i ⟶ Z),
      (∀ w, s w ≫ f (src w) = t w ≫ f (tgt w)) → ∃ φ : Q ⟶ Z, ∀ i, ι i ≫ φ = f i)
    (hunique : ∀ (Z : Scheme.{u}) (φ ψ : Q ⟶ Z), (∀ i, ι i ≫ φ = ι i ≫ ψ) → φ = ψ) :
    ∃ σ : ∀ b : Bool, (∐ fun _ : W => S) ⟶ ∐ fun k : {k : Fin m // c k = b} => X k.1,
      (∀ b, IsClosedImmersion (σ b)) ∧
      IsPushout (σ true) (σ false) (Sigma.desc fun k => ι k.1) (Sigma.desc fun k => ι k.1) ∧
      (∀ b w (h : c (src w) = b), Sigma.ι (fun _ : W => S) w ≫ σ b =
        s w ≫ Sigma.ι (fun k : {k : Fin m // c k = b} => X k.1) ⟨src w, h⟩) ∧
      (∀ b w (h : c (tgt w) = b), Sigma.ι (fun _ : W => S) w ≫ σ b =
        t w ≫ Sigma.ι (fun k : {k : Fin m // c k = b} => X k.1) ⟨tgt w, h⟩) := by
  classical
  have hother : ∀ {b : Bool} {w : W}, c (src w) ≠ b → c (tgt w) = b := by
    intro b w h
    rw [hc w]
    revert h
    cases c (src w) <;> cases b <;> decide
  have hnot_src : ∀ {b : Bool} {w : W}, c (tgt w) = b → c (src w) ≠ b := by
    intro b w h hsrc
    have h' : b = !b := h.symm.trans ((hc w).trans (congrArg (!·) hsrc))
    cases b <;> cases h'
  let E : Bool → Scheme.{u} := fun b => ∐ fun k : {k : Fin m // c k = b} => X k.1
  let σ₀ : ∀ (b : Bool) (w : W), S ⟶ E b := fun b w =>
    if h : c (src w) = b then
      s w ≫ Sigma.ι (fun k : {k : Fin m // c k = b} => X k.1) ⟨src w, h⟩
    else
      t w ≫ Sigma.ι (fun k : {k : Fin m // c k = b} => X k.1) ⟨tgt w, hother h⟩
  let σ : ∀ b : Bool, (∐ fun _ : W => S) ⟶ E b := fun b => Sigma.desc (σ₀ b)
  have hσ₀_src : ∀ b w (h : c (src w) = b), σ₀ b w =
      s w ≫ Sigma.ι (fun k : {k : Fin m // c k = b} => X k.1) ⟨src w, h⟩ := by
    intro b w h
    dsimp only [σ₀]
    simp only [h, ↓reduceDIte]
  have hσ₀_tgt : ∀ b w (h : c (tgt w) = b), σ₀ b w =
      t w ≫ Sigma.ι (fun k : {k : Fin m // c k = b} => X k.1) ⟨tgt w, h⟩ := by
    intro b w h
    have hnot : c (src w) ≠ b := hnot_src h
    dsimp only [σ₀]
    simp only [hnot, ↓reduceDIte]
  have hσ_src : ∀ b w (h : c (src w) = b), Sigma.ι (fun _ : W => S) w ≫ σ b =
      s w ≫ Sigma.ι (fun k : {k : Fin m // c k = b} => X k.1) ⟨src w, h⟩ := by
    intro b w h
    dsimp only [σ]
    rw [Sigma.ι_comp_desc, hσ₀_src b w h]
  have hσ_tgt : ∀ b w (h : c (tgt w) = b), Sigma.ι (fun _ : W => S) w ≫ σ b =
      t w ≫ Sigma.ι (fun k : {k : Fin m // c k = b} => X k.1) ⟨tgt w, h⟩ := by
    intro b w h
    dsimp only [σ]
    rw [Sigma.ι_comp_desc, hσ₀_tgt b w h]
  have hlift : ∀ {b : Bool} {k₁ k₂ : {k : Fin m // c k = b}} {x₁ : X k₁.1} {x₂ : X k₂.1},
      (⟨k₁, x₁⟩ : Σ k : {k : Fin m // c k = b}, X k.1) = ⟨k₂, x₂⟩ →
      (⟨k₁.1, x₁⟩ : Σ i : Fin m, X i) = ⟨k₂.1, x₂⟩ := by
    rintro b ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ x₁ x₂ h
    cases h
    rfl
  have hclosed : ∀ b, IsClosedImmersion (σ b) := by
    intro b
    have hcomp : ∀ w, IsClosedImmersion (σ₀ b w) := by
      intro w
      by_cases h : c (src w) = b
      · rw [hσ₀_src b w h]; infer_instance
      · rw [hσ₀_tgt b w (hother h)]; infer_instance
    have hpair : Pairwise (Function.onFun Disjoint (fun w => Set.range (σ₀ b w))) := by
      intro w w' hne
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨p', hp⟩
      by_cases h1 : c (src w) = b <;> by_cases h2 : c (src w') = b
      · rw [hσ₀_src b w h1, hσ₀_src b w' h2, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hp
        have hEq := (AlgebraicGeometry.sigmaι_eq_iff
          (fun k : {k : Fin m // c k = b} => X k.1) ⟨src w, h1⟩ ⟨src w', h2⟩
          (s w p) (s w' p')).mp hp.symm
        exact hne (hss w w' p p' (hlift hEq))
      · have h2' : c (tgt w') = b := hother h2
        rw [hσ₀_src b w h1, hσ₀_tgt b w' h2', Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hp
        have hEq := (AlgebraicGeometry.sigmaι_eq_iff
          (fun k : {k : Fin m // c k = b} => X k.1) ⟨src w, h1⟩ ⟨tgt w', h2'⟩
          (s w p) (t w' p')).mp hp.symm
        exact hst w w' p p' (hlift hEq)
      · have h1' : c (tgt w) = b := hother h1
        rw [hσ₀_tgt b w h1', hσ₀_src b w' h2, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hp
        have hEq := (AlgebraicGeometry.sigmaι_eq_iff
          (fun k : {k : Fin m // c k = b} => X k.1) ⟨src w', h2⟩ ⟨tgt w, h1'⟩
          (s w' p') (t w p)).mp hp
        exact hst w' w p' p (hlift hEq)
      · have h1' : c (tgt w) = b := hother h1
        have h2' : c (tgt w') = b := hother h2
        rw [hσ₀_tgt b w h1', hσ₀_tgt b w' h2', Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hp
        have hEq := (AlgebraicGeometry.sigmaι_eq_iff
          (fun k : {k : Fin m // c k = b} => X k.1) ⟨tgt w, h1'⟩ ⟨tgt w', h2'⟩
          (t w p) (t w' p')).mp hp.symm
        exact hne (htt w w' p p' (hlift hEq))
    exact AlgebraicGeometry.isClosedImmersion_sigmaDesc (σ₀ b) hpair (locallyFinite_of_finite _)
  have hpo : IsPushout (σ true) (σ false)
      (Sigma.desc fun k : {k : Fin m // c k = true} => ι k.1)
      (Sigma.desc fun k : {k : Fin m // c k = false} => ι k.1) := by
    let a : E true ⟶ Q := Sigma.desc fun k => ι k.1
    let b' : E false ⟶ Q := Sigma.desc fun k => ι k.1
    have hw : σ true ≫ a = σ false ≫ b' := by
      apply Sigma.hom_ext
      intro w
      rw [← Category.assoc, ← Category.assoc]
      cases hb : c (src w)
      · have ht : c (tgt w) = true := by rw [hc w, hb]; rfl
        rw [hσ_tgt true w ht, hσ_src false w hb, Category.assoc, Category.assoc]
        dsimp only [a, b']
        rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc]
        exact (hident w).symm
      · have ht : c (tgt w) = false := by rw [hc w, hb]; rfl
        rw [hσ_src true w hb, hσ_tgt false w ht, Category.assoc, Category.assoc]
        dsimp only [a, b']
        rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc]
        exact hident w
    have hcoc_data : ∀ coc : PushoutCocone (σ true) (σ false),
        ∃ φ : Q ⟶ coc.pt, a ≫ φ = coc.inl ∧ b' ≫ φ = coc.inr := by
      intro coc
      let g : ∀ b : Bool, E b ⟶ coc.pt := fun b => match b with
        | true => coc.inl
        | false => coc.inr
      have hg : ∀ b₁ b₂ : Bool, σ b₁ ≫ g b₁ = σ b₂ ≫ g b₂ := by
        intro b₁ b₂
        cases b₁ <;> cases b₂
        · rfl
        · exact coc.condition.symm
        · exact coc.condition
        · rfl
      let f : ∀ i : Fin m, X i ⟶ coc.pt := fun i =>
        Sigma.ι (fun k : {k : Fin m // c k = c i} => X k.1) ⟨i, rfl⟩ ≫ g (c i)
      have hf : ∀ w, s w ≫ f (src w) = t w ≫ f (tgt w) := by
        intro w
        dsimp only [f]
        rw [← Category.assoc, ← Category.assoc, ← hσ_src (c (src w)) w rfl,
          ← hσ_tgt (c (tgt w)) w rfl, Category.assoc, Category.assoc]
        rw [hg (c (src w)) (c (tgt w))]
      have hf_eq : ∀ {b : Bool} (i : Fin m) (hi : c i = b),
          f i = Sigma.ι (fun k : {k : Fin m // c k = b} => X k.1) ⟨i, hi⟩ ≫ g b := by
        intro b i hi
        subst hi
        rfl
      obtain ⟨φ, hφ⟩ := hdesc coc.pt f hf
      refine ⟨φ, ?_, ?_⟩
      · apply Sigma.hom_ext
        rintro ⟨i, hi⟩
        dsimp only [a]
        rw [← Category.assoc, Sigma.ι_comp_desc, hφ i, hf_eq i hi]
      · apply Sigma.hom_ext
        rintro ⟨i, hi⟩
        dsimp only [b']
        rw [← Category.assoc, Sigma.ι_comp_desc, hφ i, hf_eq i hi]
    refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw
      (fun coc => (hcoc_data coc).choose)
      (fun coc => (hcoc_data coc).choose_spec.1)
      (fun coc => (hcoc_data coc).choose_spec.2)
      (fun coc φ hm1 hm2 => ?_))
    apply hunique coc.pt φ (hcoc_data coc).choose
    intro i
    cases hi : c i
    · have h2 : b' ≫ φ = b' ≫ (hcoc_data coc).choose := by
        rw [hm2, (hcoc_data coc).choose_spec.2]
      have h3 := congrArg (Sigma.ι (fun k : {k : Fin m // c k = false} => X k.1) ⟨i, hi⟩ ≫ ·) h2
      dsimp only [b'] at h3
      rwa [← Category.assoc, ← Category.assoc, Sigma.ι_comp_desc] at h3
    · have h1 : a ≫ φ = a ≫ (hcoc_data coc).choose := by
        rw [hm1, (hcoc_data coc).choose_spec.1]
      have h3 := congrArg (Sigma.ι (fun k : {k : Fin m // c k = true} => X k.1) ⟨i, hi⟩ ≫ ·) h1
      dsimp only [a] at h3
      rwa [← Category.assoc, ← Category.assoc, Sigma.ι_comp_desc] at h3
  exact ⟨σ, hclosed, hpo, hσ_src, hσ_tgt⟩

end HodgeAtoms.Stack
