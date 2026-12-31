module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.api

import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.swap_maps.api

import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.virtual

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Rep" P => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver (Spec (CommRingCat.of ℂ)))

/-- Exchanging two adjacent markings lifts to every geometric mixed stage: it is a
proper map of the mixed stable map stack over the transposition of the target factors,
it fixes the virtual class, and it exchanges the two commuting psi operations. -/
theorem exists_mixed_stage_marking_swap
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    ∀ (n s : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
      (D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)),
      IsGeometricStableMapBorelStage Y n β s D →
      ∀ (i j : Fin n), j.val = i.val + 1 →
      let c := PUnit.unit
      ∃ (p : D.P ⟶ D.P) (q : StackOver.Hom (Rep D.P) (Rep D.P))
        (r : StackOver.Hom (D.M c) (D.M c))
        (hr : IsProperMorphismDMStacks (D.hM c) (D.hM c) r),
        complexAnalytification.map p ≫ D.p = D.p ∧
        (∀ t, complexAnalytification.map p ≫ D.pr t = D.pr (Equiv.swap i j t)) ∧
        q.left = schemeStackMap p.left ∧
        Nonempty (((show (D.M c).X.toSchPseudofunctor ⟶ (D.M c).X.toSchPseudofunctor
        from r.left) ≫ (show (D.M c).X.toSchPseudofunctor ⟶ (Rep D.P).X.toSchPseudofunctor
        from (D.ev c).left)) ≅ (show (D.M c).X.toSchPseudofunctor ⟶
          (Rep D.P).X.toSchPseudofunctor from (show (D.M c).toOver ⟶ (Rep D.P).toOver from D.ev c ≫ q).left)) ∧
        chowProperPushforward ℂ (D.v c + s) (D.hM c) (D.hM c) r hr
            ((Equiv.ofBijective _ (D.homotopy c)).symm (D.cone c)) =
          (Equiv.ofBijective _ (D.homotopy c)).symm (D.cone c) ∧
        (∀ u d z, chowProperPushforward ℂ (d-1) (D.hM c) (D.hM c) r hr (D.psi c u d z) =
          D.psi c (Equiv.swap i j u) d (chowProperPushforward ℂ d (D.hM c) (D.hM c) r hr z)) ∧
        (∀ u v d z, D.psi c v (d-1) (D.psi c u d z) = D.psi c u (d-1) (D.psi c v d z)) := by
  intro n s β D hD i j hij
  obtain ⟨p, q, r, hr, hp, hpr, hq, he, -, hv, hψ, hc⟩ := mixedSwap_maps Y n s β D hD i j hij
  exact ⟨p, q, r, hr, hp, hpr, hq, he, hv (mixedSwap_virtual Y n s β), hψ, hc⟩

end HodgeAtoms
