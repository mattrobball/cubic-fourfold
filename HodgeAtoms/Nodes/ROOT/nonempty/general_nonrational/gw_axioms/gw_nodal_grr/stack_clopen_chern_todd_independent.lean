module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_bundle_rank_partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_clopen_chern_todd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_clopen_chern_todd.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.Concepts.clopen_rank_partition
import HodgeAtoms.Nodes.Concepts.clopen_chern_refinement

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

/-- The componentwise construction exists for every finite family and agrees
for any two choices, by restriction to a common refinement. -/
@[blueprint "stack_clopen_chern_todd_independent"]
theorem stackClopenChernTodd_independent
    {k : Type u} [Field k] (Y : StackOver (Spec (CommRingCat.of k)))
    (hY : IsSeparatedDMFiniteType Y)
    {ι : Type v} [Finite ι] (F : ι → StackFiniteLocallyFreeModule Y.X) :
    let R := StackBundleRankPartition Y hY F
    let refines (P Q : R) :=
      ∀ a : Fin P.size, ∃ (b : Fin Q.size)
        (r : StackOver.Hom ((P.partition.piece a).toStackOver Y)
          ((Q.partition.piece b).toStackOver Y)),
        Nonempty (@CategoryTheory.Iso
          (StackInGroupoids.toSchPseudofunctor ((P.partition.piece a).toStackOver Y).X ⟶
            StackInGroupoids.toSchPseudofunctor Y.X)
          Pseudofunctor.StrongTrans.homCategory
          (r.left.vcomp ((Q.partition.piece b).inclusionOver Y).left)
          ((P.partition.piece a).inclusionOver Y).left)
    Nonempty R ∧
    ∀ P Q : R, (∃ T : R, refines T P ∧ refines T Q) ∧
      ∀ i j m, stackClopenChernTodd P i j m = stackClopenChernTodd Q i j m := by
  intro R refines
  refine ⟨stackBundleRankPartition_nonempty Y hY F, fun P Q => ?_⟩
  obtain ⟨T, σ, τ, hσ, hτ⟩ := stackBundleRankPartition_common_refinement P Q
  have ref : ∀ (S : StackBundleRankPartition Y hY F) (ρ : Fin T.size → Fin S.size),
      (∀ t, ∃ f : StackOver.Hom ((T.partition.piece t).toStackOver Y)
          ((S.partition.piece (ρ t)).toStackOver Y),
        CategoryStruct.comp (obj := StackInGroupoids.{u}) f.left
            ((S.partition.piece (ρ t)).inclusionOver Y).left =
          ((T.partition.piece t).inclusionOver Y).left) → refines T S := by
    intro S ρ h a
    obtain ⟨f, hf⟩ := h a
    exact ⟨ρ a, f, ⟨eqToIso hf⟩⟩
  have res_eq : ∀ {A B : StackOver (Spec (CommRingCat.of k))} (hA : IsSeparatedDMFiniteType A)
      (hB : IsSeparatedDMFiniteType B) (i : StackOver.Hom A B)
      (hi : representableOpenImmersion B.X.toSchPseudofunctor A.X.toSchPseudofunctor i.left)
      (hf : IsFlatMorphismDMStacks i.left) (hd : IsPureRelativeDimensionDMStacks i.left 0)
      (m : ℤ) (z : rationalChowGroup B.X m),
      (Eq.mp (congrArg (fun n => rationalChowGroup B.X m →ₗ[ℚ] rationalChowGroup A.X n)
          (show m + ((0 : ℕ) : ℤ) = m from add_zero m))
          (rationalChowFlatPullback hA hB i hf 0 hd m)) z =
        openChowRestriction hA hB i hi m z := by
    intro A B hA hB i hi hf hd m z
    have cast_apply : ∀ (a b : ℤ) (e : a = b)
        (G : rationalChowGroup B.X m →ₗ[ℚ] rationalChowGroup A.X a),
        (Eq.mp (congrArg (fun n => rationalChowGroup B.X m →ₗ[ℚ] rationalChowGroup A.X n) e) G) z =
          rationalChowReindex e (G z) := by
      intro a b e G
      subst e
      rw [rationalChowReindex_rfl]
      rfl
    exact (cast_apply _ _ _ _).trans (openChowRestriction_apply hA hB i hi m z).symm
  have sum_eq : ∀ (S : StackBundleRankPartition Y hY F) (ρ : Fin T.size → Fin S.size),
      (∀ t, ∃ f : StackOver.Hom ((T.partition.piece t).toStackOver Y)
          ((S.partition.piece (ρ t)).toStackOver Y),
        CategoryStruct.comp (obj := StackInGroupoids.{u}) f.left
            ((S.partition.piece (ρ t)).inclusionOver Y).left =
          ((T.partition.piece t).inclusionOver Y).left) →
      ∀ i j m, stackClopenChernTodd S i j m = stackClopenChernTodd T i j m := by
    intro S ρ h i j m
    choose f hf using h
    have key := fun (φ : ∀ n : ℕ, MvPolynomial (Fin n) ℚ) (z : rationalChowGroup Y.X m) =>
      sum_push_chernPolynomialOperation_of_refinement hY S.partition S.good S.proper
        T.partition T.good T.proper ρ f hf (F i) (S.rank i) (S.hasRank i) (T.rank i)
        (T.hasRank i) φ j m z
    rw [stackClopenChernTodd_def, stackClopenChernTodd_def]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum, Prod.fst_sum]
      refine LinearMap.ext fun z => ?_
      rw [LinearMap.sum_apply, LinearMap.sum_apply]
      dsimp only [LinearMap.comp_apply]
      refine ((Finset.sum_congr rfl fun a _ => ?_).trans
        (key (fun n => TauCeti.chernCharacterPolynomial n j) z)).trans
          (Finset.sum_congr rfl fun a _ => ?_).symm
      all_goals
        first
        | exact congrArg _ ((LinearMap.congr_fun ((dmStackChernCharacter_def _ (S.good a)).1 _ _
            (S.hasRank i a) j m) _).trans (congrArg _ (res_eq (S.good a) hY _
              (S.partition.isOpen a) (S.flat a) (S.relDim a) m z)))
        | exact congrArg _ ((LinearMap.congr_fun ((dmStackChernCharacter_def _ (T.good a)).1 _ _
            (T.hasRank i a) j m) _).trans (congrArg _ (res_eq (T.good a) hY _
              (T.partition.isOpen a) (T.flat a) (T.relDim a) m z)))
    · rw [Prod.snd_sum, Prod.snd_sum]
      refine LinearMap.ext fun z => ?_
      rw [LinearMap.sum_apply, LinearMap.sum_apply]
      dsimp only [LinearMap.comp_apply]
      refine ((Finset.sum_congr rfl fun a _ => ?_).trans
        (key (fun n => (bernoulli'PowerSeries ℚ).multiplicativeSequence n j) z)).trans
          (Finset.sum_congr rfl fun a _ => ?_).symm
      all_goals
        first
        | exact congrArg _ ((LinearMap.congr_fun ((dmStackChernCharacter_def _ (S.good a)).2.1 _ _
            (S.hasRank i a) j m) _).trans (congrArg _ (res_eq (S.good a) hY _
              (S.partition.isOpen a) (S.flat a) (S.relDim a) m z)))
        | exact congrArg _ ((LinearMap.congr_fun ((dmStackChernCharacter_def _ (T.good a)).2.1 _ _
            (T.hasRank i a) j m) _).trans (congrArg _ (res_eq (T.good a) hY _
              (T.partition.isOpen a) (T.flat a) (T.relDim a) m z)))
  exact ⟨⟨T, ref P σ hσ, ref Q τ hτ⟩,
    fun i j m => (sum_eq P σ hσ i j m).trans (sum_eq Q τ hτ i j m).symm⟩

end HodgeAtoms.Stack
