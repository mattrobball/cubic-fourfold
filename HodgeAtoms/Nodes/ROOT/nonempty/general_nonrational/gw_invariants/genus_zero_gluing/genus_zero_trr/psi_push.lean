module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.step.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.c1_push

public section

open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- Move a marked operation on a homogeneous proper image to any isomorphic
line on its source, retaining the dimension index in the Chow family. -/
@[blueprint "HodgeAtoms.trrPsi_push"]
theorem trrPsi_push (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {S : StackOver (Spec (.of ℂ))} (hS : IsSeparatedDMFiniteType S)
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (p : StackOver.Hom S (stableMapDMRealization Y n β))
    (hp : IsProperMorphismDMStacks hS hM p) (i : Fin n)
    (N : SheafOfModules.{1} (structureSheaf S.X.toSchPseudofunctor))
    (hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf S.X.toSchPseudofunctor) N)
    (e : Nonempty (rationalSectionPullbackTarget p.left hS.1 hM.1
      (stableMapPsiPowerCotangentModule Y n β hM.1
        (chosenStableMapMarkedCotangentPresentation Y n β hM.1) i) ≅ N))
    (k : ℤ) (z : rationalChowGroup S.X k) :
    stableMapPsiPowerStep Y n β i (Pi.single k (chowProperPushforward ℂ k hS hM p hp z)) =
      Pi.single (k - 1) (chowProperPushforward ℂ (k - 1) hS hM p hp
        (@firstChernChowOperation ℂ _ S hS N hN k z)) := by
  let A := fun d => rationalChowGroup (stableMapDMRealization Y n β).X d
  have single {a b : ℤ} (h : a = b) (x : A a) :
      cast (congrArg A h) x = (Pi.single a x : ∀ d, A d) b := by
    subst b
    exact (Pi.single_eq_same _ _).symm
  have zero {a b : ℤ} (h : a = b) : cast (congrArg A h) (0 : A a) = 0 := by
    subst b
    rfl
  funext m
  rw [stableMapPsiPowerStep_apply]
  by_cases hm : m + 1 = k
  · subst k
    rw [Pi.single_eq_same]
    let c := chosenStableMapMarkedCotangentPresentation Y n β hM.1
    have he := firstChern_push_of_iso hS hM p hp _
      (stableMapPsiPowerCotangentModule_isInvertible Y n β hM.1 c i) N hN e (m+1) z
    rw [firstChernChowOperation_stableMapPsiPowerCotangentModule] at he
    rw [he]
    exact single (by omega) _
  · rw [Pi.single_eq_of_ne hm, map_zero, Pi.single_eq_of_ne (show m ≠ k - 1 by omega)]
    exact zero (by omega)

end HodgeAtoms
