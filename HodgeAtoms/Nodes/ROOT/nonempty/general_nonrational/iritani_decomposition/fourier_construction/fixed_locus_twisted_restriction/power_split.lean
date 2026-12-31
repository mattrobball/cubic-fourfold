module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i

/-- The projections off the first coordinate and onto the first coordinate
exhibit a nonempty scheme power as the product of its tail with its head. -/
theorem bigJFixed_power_split {S : Scheme.{0}} (Y : Over S) (n : ℕ) :
    ∃ (p : schemePower Y (n+1) ⟶ schemePower Y n),
      IsPullback p.left pr(Y,n+1,0) (schemePower Y n).hom Y.hom ∧
      ∀ i : Fin n, p.left ≫ pr(Y,n,i) = pr(Y,n+1,i.succ) := by
  let p := schemePowerLift Y n (T := schemePower Y (n+1)) fun i =>
    Over.homMk pr(Y,n+1,i.succ) (WidePullback.π_arrow _ _)
  have hp (i : Fin n) : p.left ≫ pr(Y,n,i) = pr(Y,n+1,i.succ) :=
    WidePullback.lift_π (fun _ : Fin n => Y.hom) _ (fun i => pr(Y,n+1,i.succ))
      (fun i => WidePullback.π_arrow _ _) i
  refine ⟨p,?_,hp⟩
  have eq : p.left ≫ (schemePower Y n).hom = pr(Y,n+1,0) ≫ Y.hom :=
    (Over.w p).trans (WidePullback.π_arrow _ _).symm
  let f (s : PullbackCone (schemePower Y n).hom Y.hom) : Fin (n+1) → (s.pt ⟶ Y.left) :=
    Fin.cons s.snd (fun i => s.fst ≫ pr(Y,n,i))
  have w (s : PullbackCone (schemePower Y n).hom Y.hom) (i) :
      f s i ≫ Y.hom = s.fst ≫ (schemePower Y n).hom := by
    cases i using Fin.cases with
    | zero => exact s.condition.symm
    | succ i =>
      change (s.fst ≫ pr(Y,n,i)) ≫ Y.hom = _
      rw [Category.assoc, WidePullback.π_arrow]
      rfl
  let l (s : PullbackCone (schemePower Y n).hom Y.hom) :=
    WidePullback.lift (arrows := fun _ : Fin (n+1) => Y.hom) _ (f s) (w s)
  have hl (s) (i) : l s ≫ pr(Y,n+1,i) = f s i := WidePullback.lift_π _ _ _ _ _
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk eq l ?_ (fun s => hl s 0) ?_)
  · intro s
    apply WidePullback.hom_ext (arrows := fun _ : Fin n => Y.hom)
    · intro i
      rw [Category.assoc,hp]
      exact hl s i.succ
    · change (l s ≫ p.left) ≫ (schemePower Y n).hom = _
      rw [Category.assoc,Over.w]
      exact WidePullback.lift_base _ _ _ _
  · intro s m h₁ h₂
    apply WidePullback.hom_ext (arrows := fun _ : Fin (n+1) => Y.hom)
    · intro i
      rw [hl]
      cases i using Fin.cases with
      | zero => exact h₂
      | succ i => rw [← hp,← Category.assoc,h₁]; rfl
    · change m ≫ (schemePower Y (n+1)).hom = l s ≫ (schemePower Y (n+1)).hom
      rw [← Over.w p,← Category.assoc,h₁,Over.w]
      exact (WidePullback.lift_base _ _ _ _).symm
end HodgeAtoms
