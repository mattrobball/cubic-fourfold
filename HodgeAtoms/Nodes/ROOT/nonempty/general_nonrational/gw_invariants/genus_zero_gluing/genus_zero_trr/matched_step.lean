module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.match_fold
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.psi_push
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.gysin_cap

public section

open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- A single marked operation on the proper image of a matched cycle,
when its marked line comes from the test stack. -/
@[blueprint "HodgeAtoms.trrMatched_step"]
theorem trrMatched_step (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {W T P : StackOver (Spec (.of ℂ))}
    (hW : IsSeparatedDMFiniteType W) (hT : IsSeparatedDMFiniteType T)
    (hP : IsSeparatedDMFiniteType P) (i : StackOver.Hom W T) (g : StackOver.Hom P T)
    (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hQ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (p : StackOver.Hom (StackOver.twoFibreProduct g i) (stableMapDMRealization Y n β))
    (hp : IsProperMorphismDMStacks hQ hM p) (j : Fin n)
    (L : SheafOfModules.{1} (structureSheaf P.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L]
    (e : Nonempty (rationalSectionPullbackTarget p.left hQ.1 hM.1
      (stableMapPsiPowerCotangentModule Y n β hM.1
        (chosenStableMapMarkedCotangentPresentation Y n β hM.1) j) ≅
      rationalSectionPullbackTarget (StackOver.twoFibreProductFst g i).left hQ.1 hP.1 L))
    {a b : ℤ} (ha : a - 1 = b) (z : rationalChowGroup P.X a) :
    stableMapPsiPowerStep Y n β j
      (Pi.single (a - (d : ℤ)) (chowProperPushforward ℂ _ hQ hM p hp
        (refinedGysin hW hT hP i g d hi a z))) =
    Pi.single (b - (d : ℤ)) (chowProperPushforward ℂ _ hQ hM p hp
      (refinedGysin hW hT hP i g d hi b
        (rationalChowReindex ha (firstChernChowOperation P hP L a z)))) := by
  let Q := StackOver.twoFibreProduct g i
  let N := rationalSectionPullbackTarget (StackOver.twoFibreProductFst g i).left hQ.1 hP.1 L
  let hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Q.X.toSchPseudofunctor) N :=
    isInvertible_rationalSectionPullbackTarget _ hQ.1 hP.1 L hL
  have move {u v : ℤ} (h : u = v) (x : rationalChowGroup Q.X u) :
      (Pi.single u (chowProperPushforward ℂ u hQ hM p hp x) :
        ∀ m, rationalChowGroup (stableMapDMRealization Y n β).X m) =
      Pi.single v (chowProperPushforward ℂ v hQ hM p hp (rationalChowReindex h x)) := by
    subst v
    rfl
  have hc : a - (d : ℤ) - 1 = b - (d : ℤ) := by omega
  have cap := trrGysin_cap hW hT hP i g d hi hQ L N (Iso.refl _) ha hc rfl z
  refine (trrPsi_push Y n β hQ hM p hp j N hN e _ _).trans ?_
  refine (move hc _).trans ?_
  exact congrArg (fun x => (Pi.single (b - (d : ℤ))
    (chowProperPushforward ℂ _ hQ hM p hp x) :
      ∀ m, rationalChowGroup (stableMapDMRealization Y n β).X m)) cap.symm

end HodgeAtoms
