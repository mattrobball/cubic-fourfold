module

public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Euler cap of a finite ordered sum of character twists. The index
list need not be the support of a weight presentation. -/
theorem bigJFixed_twisted_sum {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {idx : Type} (l : List idx)
    (V : idx → StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X)
    (d : idx → ℕ) (hV : ∀ i x, ∀ t : x.base, ((V i).pullback x).rank t = d i)
    (χ : idx → ULift (Fin r) →₀ ℤ) :
    let W := fun i => stackFiniteLocallyFree_tensor (V i)
      (stackFiniteLocallyFree_pullback
        (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
          X.stack X.action).left
        (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin r))).symm (χ i)))
    let A := (l.map W).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)
    (∀ x, ∀ t : x.base, (A.pullback x).rank t = (l.map d).sum) ∧
      localizedEquivariantChernCap X A (l.map d).sum =
        localizedEquivariantChowCap X (l.map (fun i =>
          characterWeightEulerFactor X (V i) (d i) (χ i))).prod := by
  intro W
  have hw : ∀ i x, ∀ t : x.base, ((W i).pullback x).rank t = d i := by
    intro i
    apply stackFiniteLocallyFree_tensor_rank_one _ _ _ (hV i)
    intro x t
    exact stackFiniteLocallyFree_pullback_rank _ _ 1
      (fun y s => torusCharacterLine_rank (χ i) y s) x t
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, List.sum_nil, List.prod_nil,
      localizedEquivariantChowCap_one]
    have hz : ∀ x, ∀ t : x.base, ((stackFiniteLocallyFree_zero (stackActionQuotient
        (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X).pullback x).rank t = 0 :=
      fun x t => (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp
        (stackFiniteLocallyFree_zero_pullback_obj_isZero x) t
    exact ⟨hz, localizedEquivariantChernCap_zero X _ 0 hz⟩
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons, List.prod_cons]
    refine ⟨stackFiniteLocallyFree_biprod_rank _ _ _ _ (hw i) ih.1, ?_⟩
    rw [localizedTopChernCap_biprod X _ _ _ _ (hw i) ih.1, ih.2, localizedEquivariantChowCap_mul]
    exact congrArg (· * _) (localizedEquivariantChernCap_tensor_line_character X (V i) (d i) (hV i) (χ i))

end HodgeAtoms.Stack
