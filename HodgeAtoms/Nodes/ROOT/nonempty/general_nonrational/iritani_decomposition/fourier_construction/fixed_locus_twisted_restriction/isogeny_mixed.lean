module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_proper_cap_public.equivariantChowProperCap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

universe u
variable {k : Type u} [Field k] {r : ℕ}
local notation "CH" X:max => (equivariantChowTotalModule X : Type _)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Evaluate a total proper pushforward sum after any operational insertion.
The same approximation is used for every component in the chosen degree. -/
theorem bigJFixed_mixed_sum {C : Type*} [Fintype C]
    (X : AffineEquivariantDMStack k r) (F : C → AffineEquivariantDMStack k r)
    (i : ∀ c, (F c).action.action ⟶ X.action.action)
    (hi : ∀ c, IsProperMorphismDMStacks (F c).isDM X.isDM
      (coherentActionUnderlyingMap Tgrp (F c).stack (F c).action X.stack X.action (i c)))
    (v : CH X) (y : ∀ c, CH (F c))
    (h : v = ∑ c, equivariantChowTotalMap (F c) X id
      (equivariantChowPushforward (F c) X (i c) (hi c)) (y c))
    (α : equivariantOperationalChowRing X) (j : ℤ)
    (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (hF : ∀ c, Nonempty (GeometricPoint (F c).toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r j X.toStackOver.chowDimension)
    (hs : ∀ c, (F c).toStackOver.chowDimension - j < (a.codim : ℤ)) :
    let b (c : C) : EdidinGrahamStablePair (K := k) r j (F c).toStackOver.chowDimension :=
      ⟨a.codim, hs c, a.pair, a.classifying, a.classifies⟩
    let proj (Z : AffineEquivariantDMStack k r) : CH Z →ₗ[ℚ] EquivariantChowGroup Z j :=
      DirectSum.component ℚ ℤ (fun l => EquivariantChowGroup Z l) j
    equivariantChowEval X j hX a (proj X (equivariantOpCap X α v)) =
      ∑ c, (let H := equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies
              (F c).stack X.stack (F c).action X.action (F c).isDM X.isDM (i c)
            chowProperPushforward k (j + a.pair.dimension - r) H.1 H.2.1
              (stackActionMixedQuotientMapAlong Tgrp (F c).stack (F c).action a.classifying
                X.stack X.action (i c)) (H.2.2.2.1 H.1 H.2.1 (hi c))
              (equivariantChowEval (F c) j (hF c) (b c)
                (proj (F c) (equivariantOpCap (F c) (equivariantOpPullback (i c) α) (y c))))) := by
  intro b proj
  rw [h, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  let f := equivariantChowPushforward (F c) X (i c) (hi c)
  have hp : (proj X).comp (equivariantChowTotalMap (F c) X id f) =
      (f j).comp (proj (F c)) := by
    refine DirectSum.linearMap_ext ℚ (M := fun l => EquivariantChowGroup (F c) l) ?_
    intro l
    apply LinearMap.ext
    intro w
    change proj X (equivariantChowTotalMap (F c) X id f
      (DirectSum.lof ℚ ℤ (fun d => EquivariantChowGroup (F c) d) l w)) =
        f j (proj (F c) (DirectSum.lof ℚ ℤ (fun d => EquivariantChowGroup (F c) d) l w))
    rw [equivariantChowTotalMap_lof]
    change DirectSum.component ℚ ℤ (fun d => EquivariantChowGroup X d) j
        (DirectSum.lof ℚ ℤ (fun d => EquivariantChowGroup X d) l (f l w)) =
      f j (DirectSum.component ℚ ℤ (fun d => EquivariantChowGroup (F c) d) j
        (DirectSum.lof ℚ ℤ (fun d => EquivariantChowGroup (F c) d) l w))
    by_cases he : l = j
    · subst l
      simp only [DirectSum.component.lof_self]
    · simp only [DirectSum.component.of, dite_eq_right he, map_zero]
  rw [equivariantChowProperCap]
  let z := equivariantOpCap (F c) (equivariantOpPullback (i c) α) (y c)
  have he : proj X (equivariantChowTotalMap (F c) X id f z) = f j (proj (F c) z) :=
    LinearMap.congr_fun hp z
  erw [he, show f j = _ from equivariantChowPushforward_atAnyStablePair
    (F c) X (i c) (hi c) j (hF c) hX (b c) a.stableRange]
  exact equivariantChowPushforwardAtStablePair_eval (F c) X (i c) (hi c) j
    (hF c) hX (b c) a.stableRange _ _ _ (proj (F c) z)

end HodgeAtoms
