module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twisted_sum
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
variable {k : Type} [Field k] {r : ℕ}
local notation "T" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "Quo[" X "]" => stackActionQuotient T (X).stack (X).action

/-- Regroup a bundle on the matching stack by characters or by flags.
The presentation by flags omits the free slots. -/
theorem bigJFixed_flag_weights (X : AffineEquivariantDMStack k r) {I : Type}
    (L : List I) (χ : I → ULift (Fin r) →₀ ℤ)
    (V : I → StackFiniteLocallyFreeModule (Quo[X]).X)
    (d : I → ℕ) (hV : ∀ i x, ∀ t : x.base, ((V i).pullback x).rank t = d i)
    {m : ℕ} (free : Finset (Fin m)) (R : Fin m → StackFiniteLocallyFreeModule (Quo[X]).X)
    (e : Fin m → ℕ) (hr : ∀ i ∉ free, ∀ x, ∀ t : x.base, ((R i).pullback x).rank t = e i) :
    let W := fun i => stackFiniteLocallyFree_tensor (V i)
      (stackFiniteLocallyFree_pullback (stackActionQuotientForget T X.stack X.action).left
        (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin r))).symm (χ i)))
    let flags := (List.finRange m).filter fun i => decide (i ∉ free)
    let A := (L.map W).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)
    let B := (flags.map R).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)
    (L.map d).sum = (flags.map e).sum → (A.carrier ≅ B.carrier) →
    (L.map fun i => localizedEquivariantChowCap X
      (characterWeightEulerFactor X (V i) (d i) (χ i))).prod =
      (List.ofFn fun i => if i ∈ free then 1 else localizedEquivariantChernCap X (R i) (e i)).prod := by
  intro W flags A B hs iso
  obtain ⟨ha, hcap⟩ := bigJFixed_twisted_sum X L V d hV χ
  have aux (l : List (Fin m)) :
      let g := l.filter fun i => decide (i ∉ free)
      let F := (g.map R).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)
      (∀ x, ∀ t : x.base, (F.pullback x).rank t = (g.map e).sum) ∧
      localizedEquivariantChernCap X F (g.map e).sum =
        (l.map fun i => if i ∈ free then 1 else localizedEquivariantChernCap X (R i) (e i)).prod := by
    induction l with
    | nil =>
      have hz : ∀ x, ∀ t : x.base, ((stackFiniteLocallyFree_zero (Quo[X]).X).pullback x).rank t = 0 :=
        fun x t => (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp
          (stackFiniteLocallyFree_zero_pullback_obj_isZero x) t
      exact ⟨hz, localizedEquivariantChernCap_zero X _ 0 hz⟩
    | cons i l ih =>
      by_cases h : i ∈ free
      · simpa [h] using ih
      · simp only [List.filter_cons, h, not_false_eq_true, decide_true, ↓reduceIte,
          List.map_cons, List.foldr_cons, List.sum_cons, List.prod_cons]
        refine ⟨stackFiniteLocallyFree_biprod_rank _ _ _ _ (hr i h) ih.1, ?_⟩
        exact (localizedTopChernCap_biprod X _ _ _ _ (hr i h) ih.1).trans
          (congrArg (_ * ·) ih.2)
  obtain ⟨hb, hflags⟩ := aux (List.finRange m)
  rw [List.ofFn_eq_map, ← hflags, List.prod_eq_foldr]
  have hp := localizedEquivariantChowCap_prod_list X
    (L.map fun i => characterWeightEulerFactor X (V i) (d i) (χ i))
  simp only [List.map_map, Function.comp_def] at hp
  rw [hp, ← hcap, hs]
  rw [hs] at ha
  exact localizedEquivariantChernCap_eq_of_carrierIso X A B _ ha hb iso _

end HodgeAtoms.Stack
