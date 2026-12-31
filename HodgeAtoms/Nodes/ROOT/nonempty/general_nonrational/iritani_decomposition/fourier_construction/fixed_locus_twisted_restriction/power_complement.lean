module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms
set_option quotPrecheck false
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i

/-- Restriction to an embedded family of coordinates and to its complement
exhibits the full fibre power as the product of the restricted powers. -/
theorem bigJFixed_power_complement {S : Scheme} (Y : Over S) {m n : ℕ} (u : Fin n ↪ Fin m) :
    ∃ (v : Fin (m-n) ↪ Fin m) (b : schemePower Y m ⟶ schemePower Y n)
      (s : schemePower Y m ⟶ schemePower Y (m-n)),
      IsPullback b.left s.left (schemePower Y n).hom (schemePower Y (m-n)).hom ∧
      (∀ j, b.left ≫ pr(Y,n,j) = pr(Y,m,u j)) ∧
      (∀ j, s.left ≫ pr(Y,m-n,j) = pr(Y,m,v j)) := by
  classical
  let a := Equiv.ofInjective u u.injective
  have hc : Fintype.card (↥(Set.range u)ᶜ : Type) = m - n := by
    rw [Fintype.card_compl_set, ← Fintype.card_congr a, Fintype.card_fin, Fintype.card_fin]
  let c := (Fintype.equivFinOfCardEq hc).symm
  let e := (Equiv.sumCongr a c).trans (Equiv.Set.sumCompl (Set.range u))
  let v : Fin (m-n) ↪ Fin m := ⟨fun i => e (.inr i), fun _ _ h => Sum.inr.inj (e.injective h)⟩
  have proj {k : ℕ} (w : Fin k ↪ Fin m) : ∃ p : schemePower Y m ⟶ schemePower Y k,
      ∀ i, p.left ≫ pr(Y,k,i) = pr(Y,m,w i) := by
    refine ⟨schemePowerLift Y k (T := schemePower Y m) (fun i =>
      Over.homMk pr(Y,m,w i) (WidePullback.π_arrow _ _)), fun i => ?_⟩
    exact WidePullback.lift_π (fun _ : Fin k => Y.hom) _ (fun i => pr(Y,m,w i))
      (fun i => WidePullback.π_arrow _ _) i
  obtain ⟨b,hb⟩ := proj u
  obtain ⟨s,hs⟩ := proj v
  refine ⟨v,b,s,?_,hb,hs⟩
  have eq := (Over.w b).trans (Over.w s).symm
  let f (t : PullbackCone (schemePower Y n).hom (schemePower Y (m-n)).hom) (i : Fin m) :=
    Sum.elim (fun j => t.fst ≫ pr(Y,n,j)) (fun j => t.snd ≫ pr(Y,m-n,j)) (e.symm i)
  have fl (t) (j) : f t (u j) = t.fst ≫ pr(Y,n,j) := by
    change f t (e (.inl j)) = _
    unfold f
    rw [e.symm_apply_apply]
    rfl
  have fr (t) (j) : f t (v j) = t.snd ≫ pr(Y,m-n,j) := by
    change f t (e (.inr j)) = _
    unfold f
    rw [e.symm_apply_apply]
    rfl
  have w (t) (i) : f t i ≫ Y.hom = t.fst ≫ (schemePower Y n).hom := by
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl j =>
      change f t (u j) ≫ _ = _
      erw [fl,Category.assoc,WidePullback.π_arrow]
      rfl
    | inr j =>
      change f t (v j) ≫ _ = _
      erw [fr,Category.assoc,WidePullback.π_arrow,t.condition]
      rfl
  let l (t) := WidePullback.lift (arrows := fun _ : Fin m => Y.hom) _ (f t) (w t)
  have hl (t) (i) : l t ≫ pr(Y,m,i) = f t i := WidePullback.lift_π _ _ _ _ _
  have hlb (t) : l t ≫ (schemePower Y m).hom = t.fst ≫ (schemePower Y n).hom :=
    WidePullback.lift_base _ _ _ _
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk eq l ?_ ?_ ?_)
  · intro t
    apply WidePullback.hom_ext (arrows := fun _ : Fin n => Y.hom)
    · intro i
      erw [Category.assoc,hb,hl,fl]
      rfl
    · change (l t ≫ b.left) ≫ (schemePower Y n).hom = _
      erw [Category.assoc,Over.w]
      exact hlb t
  · intro t
    apply WidePullback.hom_ext (arrows := fun _ : Fin (m-n) => Y.hom)
    · intro i
      erw [Category.assoc,hs,hl,fr]
      rfl
    · change (l t ≫ s.left) ≫ (schemePower Y (m-n)).hom = _
      erw [Category.assoc,Over.w]
      exact (hlb t).trans t.condition
  · intro t r h₁ h₂
    apply WidePullback.hom_ext (arrows := fun _ : Fin m => Y.hom)
    · intro i
      erw [hl]
      obtain ⟨j,rfl⟩ := e.surjective i
      cases j with
      | inl j =>
        change r ≫ pr(Y,m,u j) = f t (u j)
        erw [fl,← hb,← Category.assoc,h₁]
      | inr j =>
        change r ≫ pr(Y,m,v j) = f t (v j)
        erw [fr,← hs,← Category.assoc,h₂]
    · change r ≫ (schemePower Y m).hom = l t ≫ (schemePower Y m).hom
      erw [hlb,← Over.w b,← Category.assoc,h₁]
end HodgeAtoms
