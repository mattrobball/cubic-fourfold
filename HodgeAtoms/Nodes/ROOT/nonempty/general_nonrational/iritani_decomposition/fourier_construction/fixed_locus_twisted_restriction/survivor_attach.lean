module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_step
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections


local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X


open CategoryTheory.Bicategory
local notation "cm(" x ")" => CoGrothendieck.map x


/-- Retain both characters before gluing at the last node, and on the glued
curve give the lines and characters at every surviving marked point. -/
theorem bigJFixed_survivor_attach {Q D B₁ B₂ B : StackInGroupoids.{0}}
    {n k h : ℕ} (m : Fin (n+2) → ℕ)
    (u : Fin (n+1) ↪ Fin (m 0)) (v : ∀ w : Fin (n+1), Fin (m w.succ))
    (c : Fin k → Fin (n+2)) (a : ∀ j, Fin (m (c j)))
    (C : Fin h → Fin (n+1)) (A : ∀ j, Fin (m (C j).castSucc))
    (l : Fin h) (e : OneNodeMarks l (v (Fin.last n)) ≃ Fin k)
    (hl : (⟨(C l).castSucc,A l⟩ : Σ i, Fin (m i)) = ⟨0,u (Fin.last n)⟩)
    (hinl : ∀ t : {t // t ≠ l},
      (⟨(C t.val).castSucc,A t.val⟩ : Σ i, Fin (m i)) = ⟨c (e (.inl t)),a (e (.inl t))⟩)
    (hinr : ∀ t : {t // t ≠ v (Fin.last n)},
      (⟨Fin.last (n+1),t.val⟩ : Σ i, Fin (m i)) = ⟨c (e (.inr t)),a (e (.inr t))⟩)
    {x₁ : St[Q] ⟶ St[B₁]} {x₂ : St[Q] ⟶ St[B₂]} {x : St[Q] ⟶ St[B]}
    {p : St[Q] ⟶ St[D]} {g₁ : St[D] ⟶ St[B₁]} {g₂ : St[D] ⟶ St[B₂]} {g : St[D] ⟶ St[B]}
    {b₁ : St[B₁] ⟶ markedCurveStack h}
    {b₂ : St[B₂] ⟶ markedCurveStack (m (Fin.last (n+1)))}
    {b : St[B] ⟶ markedCurveStack k}
    (H : OneNodeCurveCutGluing l (v (Fin.last n)) e (g₁ ≫ b₁) (g₂ ≫ b₂) (g ≫ b))
    (d₁ : x₁ ≅ p ≫ g₁) (d₂ : x₂ ≅ p ≫ g₂) (d : x ≅ p ≫ g)
    (η : p ≅ p) (v₁ : x₁ ≅ x₁) (v₂ : x₂ ≅ x₂) (v₀ : x ≅ x)
    (hd₁ : d₁ ≪≫ whiskerRightIso η g₁ = v₁ ≪≫ d₁)
    (hd₂ : d₂ ≪≫ whiskerRightIso η g₂ = v₂ ≪≫ d₂)
    (hd : d ≪≫ whiskerRightIso η g = v₀ ≪≫ d)
    (E : ∀ i, Fin (m i) → StackFiniteLocallyFreeModule Q)
    (r : ∀ i, Fin (m i) → ∀ R : CommRingCat.{0}, St[Q].obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤))
    (left : ∀ j, BigJFixedSurvivor x₁ v₁ b₁ j (E (C j).castSucc (A j)) (r (C j).castSucc (A j)))
    (right : ∀ j, BigJFixedSurvivor x₂ v₂ b₂ j (E (Fin.last (n+1)) j) (r (Fin.last (n+1)) j)) :
    BigJFixedSurvivor x₁ v₁ b₁ l (E 0 (u (Fin.last n))) (r 0 (u (Fin.last n))) ∧
    BigJFixedSurvivor x₂ v₂ b₂ (v (Fin.last n)) (E (Fin.last (n+1)) (v (Fin.last n)))
      (r (Fin.last (n+1)) (v (Fin.last n))) ∧
    ∀ j, BigJFixedSurvivor x v₀ b j (E (c j) (a j)) (r (c j) (a j)) := by
  refine ⟨Eq.subst (motive := fun q : Σ i, Fin (m i) =>
    BigJFixedSurvivor x₁ v₁ b₁ l (E q.1 q.2) (r q.1 q.2)) hl (left l),right _,?_⟩
  intro j
  obtain ⟨o,rfl⟩ := e.surjective j
  rcases o with t | t
  · exact Eq.subst (motive := fun q : Σ i, Fin (m i) =>
      BigJFixedSurvivor x v₀ b (e (.inl t)) (E q.1 q.2) (r q.1 q.2)) (hinl t)
      (bigJFixed_survivor_left H d₁ d η v₁ v₀ hd₁ hd t (left t.val))
  · exact Eq.subst (motive := fun q : Σ i, Fin (m i) =>
      BigJFixedSurvivor x v₀ b (e (.inr t)) (E q.1 q.2) (r q.1 q.2)) (hinr t)
      (bigJFixed_survivor_right H d₂ d η v₂ v₀ hd₂ hd t (right t.val))

end HodgeAtoms.Stack
