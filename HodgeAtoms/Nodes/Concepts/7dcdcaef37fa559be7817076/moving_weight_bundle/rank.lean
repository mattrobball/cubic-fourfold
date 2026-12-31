module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Every pullback of a torus character line to a test point has rank one. -/
theorem torusCharacterLine_rank {k : Type u} [Field k] {r : ℕ}
    (χ : ULift.{u} (Fin r) →₀ ℤ)
    (x : (quotientStackOver (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))).X
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))).X.toSchPseudofunctor.CoGrothendieck)
    (t : x.base) :
    ((torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ).pullback x).rank t = 1 := by
  obtain ⟨D, ⟨e⟩⟩ := torusCharacterLine_cocycleLine
    (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ x
  have hr := FiniteLocallyFreeSheaf.rank_eq_of_iso e
  have ht : ((torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ).pullback x).rank t =
      D.line.rank t :=
    congrArg (fun f => f t) hr
  rw [ht]
  exact D.rank t

/-- The moving weight bundle has rank the sum of the ranks of its pieces. -/
theorem movingWeightBundle_rank {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X Z)
    (characters : List (Fin r →₀ ℤ))
    (bundle : {χ // χ ∈ characters} → StackFiniteLocallyFreeModule Z)
    (rank : {χ // χ ∈ characters} → ℕ)
    (hrank : ∀ χ x, ∀ t : x.base, ((bundle χ).pullback x).rank t = rank χ) :
    ∀ x, ∀ t : x.base, ((movingWeightBundle X p characters bundle).pullback x).rank t =
      (characters.attach.map rank).sum := by
  have hpiece : ∀ χ : {χ // χ ∈ characters},
      ∀ x, ∀ t : x.base,
        ((stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p (bundle χ))
          (stackFiniteLocallyFree_pullback (stackActionQuotientForget
              (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).left
            (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin r))).symm
              (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
                (-χ.val))))).pullback x).rank t = rank χ := by
    intro χ x t
    apply stackFiniteLocallyFree_tensor_rank_one
    · intro y s
      exact stackFiniteLocallyFree_pullback_rank p (bundle χ) (rank χ) (hrank χ) y s
    · intro y s
      exact stackFiniteLocallyFree_pullback_rank _ _ 1
        (fun z w => torusCharacterLine_rank _ z w) y s
  have key : ∀ L : List (StackFiniteLocallyFreeModule (stackActionQuotient
        (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X × ℕ),
      (∀ q ∈ L, ∀ x, ∀ t : x.base, (q.1.pullback x).rank t = q.2) →
      ∀ x, ∀ t : x.base,
        (((L.map Prod.fst).foldr stackFiniteLocallyFree_biprod
          (stackFiniteLocallyFree_zero _)).pullback x).rank t = (L.map Prod.snd).sum := by
    intro L
    induction L with
    | nil =>
      intro _ x t
      simp only [List.map_nil, List.foldr_nil, List.sum_nil]
      exact (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp
        (stackFiniteLocallyFree_zero_pullback_obj_isZero x) t
    | cons q L ih =>
      intro hq x t
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      change ((q.1.pullback x) ⊞
        (((L.map Prod.fst).foldr stackFiniteLocallyFree_biprod
          (stackFiniteLocallyFree_zero _)).pullback x)).rank t =
        q.2 + (L.map Prod.snd).sum
      rw [FiniteLocallyFreeSheaf.rank_biprod_apply,
        hq q List.mem_cons_self x t,
        ih (fun q' hq' => hq q' (List.mem_cons_of_mem q hq')) x t]
  intro x t
  rw [movingWeightBundle_eq]
  have hmem : ∀ q ∈ characters.attach.map (fun χ =>
        (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p (bundle χ))
          (stackFiniteLocallyFree_pullback (stackActionQuotientForget
              (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).left
            (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin r))).symm
              (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
                (-χ.val)))), rank χ)),
      ∀ y, ∀ s : y.base, (q.1.pullback y).rank s = q.2 := by
    intro q hq y s
    simp only [List.mem_map, List.mem_attach, true_and] at hq
    obtain ⟨χ, rfl⟩ := hq
    exact hpiece χ y s
  have h := key _ hmem x t
  simp only [List.map_map, Function.comp_def] at h
  exact h

end HodgeAtoms.Stack
