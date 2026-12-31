module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.coordinates.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.generation
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

theorem rationalChowReindex_mem {Z : StackInGroupoids.{0}}
    (S : ∀ d : ℤ, Submodule ℚ (rationalChowGroup Z d)) {d e : ℤ} (h : d = e)
    {x : rationalChowGroup Z d} (hx : x ∈ S d) : rationalChowReindex h x ∈ S e := by
  subst e
  rwa [rationalChowReindex_rfl]

theorem projProductIter_eq_top_of_chern {K : Type} [Field K] (n : ℕ)
    (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X) (r : ℕ) :
    let Z := projProductIter K (List.replicate r n) X
    let q := projProductIter_proj K (List.replicate r n) X
    let c := projProductIter_coordinate K n r X
    ∀ (hZ : IsSeparatedDMFiniteType Z) (hflat : IsFlatMorphismDMStacks q.left)
      (hd : IsPureRelativeDimensionDMStacks q.left (r*n))
      (S : ∀ d : ℤ, Submodule ℚ (rationalChowGroup Z.X d)),
      (∀ (k : ℤ) (a : rationalChowGroup X.X k),
        rationalChowFlatPullback hZ hX q hflat (r*n) hd k a ∈ S (k + ((r*n : ℕ) : ℤ))) →
      (∀ (j : Fin r),
        let L := stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
          (c j).left (stackProjSpaceO1 K n))
        ∀ (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) L)
          (d : ℤ) (x : rationalChowGroup Z.X d), x ∈ S d →
          @firstChernChowOperation K _ Z hZ L hL d x ∈ S (d - 1)) →
      ∀ d, S d = ⊤ := by
  let M := fun (r : ℕ) (Z : StackOver (Spec (CommRingCat.of K))) (q : StackOver.Hom Z X)
    (c : Fin r → StackOver.Hom Z (projStack K n)) =>
    (IsFlatMorphismDMStacks q.left ∧ IsPureRelativeDimensionDMStacks q.left (r*n)) ∧
    ∀ (hZ : IsSeparatedDMFiniteType Z) (hflat : IsFlatMorphismDMStacks q.left)
      (hd : IsPureRelativeDimensionDMStacks q.left (r*n))
      (S : ∀ d : ℤ, Submodule ℚ (rationalChowGroup Z.X d)),
      (∀ (k : ℤ) (a : rationalChowGroup X.X k),
        rationalChowFlatPullback hZ hX q hflat (r*n) hd k a ∈ S (k + ((r*n : ℕ) : ℤ))) →
      (∀ (j : Fin r),
        let L := stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
          (c j).left (stackProjSpaceO1 K n))
        ∀ (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) L)
          (d : ℤ) (x : rationalChowGroup Z.X d), x ∈ S d →
          @firstChernChowOperation K _ Z hZ L hL d x ∈ S (d - 1)) →
      ∀ d, S d = ⊤
  refine (projProductIter_coordinates_induction K n X M ?_ ?_ hX r).2
  · unfold M
    rw [Nat.zero_mul]
    refine ⟨?_, ?_⟩
    · exact (equiv_isProper_flat_pureDimensionZero hX hX (𝟙 X.toOver) (by
        rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]; intro T; exact Functor.isEquivalence_refl)).2
    intro hZ hf hd S hbase _ d
    apply Submodule.eq_top_iff'.mpr
    intro x
    have h := hbase d x
    rw [rationalChowFlatPullback_id_eq_reindex hX hf hd] at h
    have h' := rationalChowReindex_mem S (Int.add_zero d) h
    rwa [rationalChowReindex_trans, rationalChowReindex_rfl] at h'
  · intro l Y f c hY ih P p q
    unfold M
    rw [Nat.succ_mul]
    have hq := projProductPr_flat_pureL K n Y hY
    obtain ⟨⟨hff, hfd⟩, ih⟩ := ih
    refine ⟨?_, ?_⟩
    · have hP := twoFibreProduct_dmFiniteType hY (baseStackL_dm K)
        (projStack_dm K n) (toBaseHomL Y) (toBaseHomL (projStack K n))
      obtain ⟨hf, hd, -⟩ := rationalChowFlatPullback_comp hP hY hX q f hq.1 hff n (l*n) hq.2 hfd 0
      exact ⟨hf, hd⟩
    intro hP hf hd S hbase hcap
    let T := fun d : ℤ => (S (d + (n : ℤ))).comap
      (rationalChowFlatPullback hP hY q hq.1 n hq.2 d)
    have inv (A : StackOver (Spec (CommRingCat.of K))) (hA : IsSeparatedDMFiniteType A)
        (a : StackOver.Hom A (projStack K n)) :
        TauCeti.SheafOfModules.IsInvertible (R := structureSheaf A.X.toSchPseudofunctor)
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback a.left (stackProjSpaceO1 K n))) :=
      etaleModuleHasRank_one_isInvertible _
        (stackFiniteLocallyFree_toEtale_hasRank hA.1 _ 1
          (stackFiniteLocallyFree_pullback_rank _ _ 1 (stackProjSpaceO1_rank n)))
    refine rationalChow_eq_top_projProduct Y hY n S ?_ ?_
    · intro k a
      suffices ht : T k = ⊤ by
        exact Submodule.mem_comap.mp (show a ∈ T k from ht.symm ▸ Submodule.mem_top)
      refine ih hY hff hfd T ?_ ?_ k
      · intro d x
        apply Submodule.mem_comap.mpr
        obtain ⟨_, _, h⟩ := rationalChowFlatPullback_comp hP hY hX q f hq.1 hff n (l*n) hq.2 hfd d
        rw [← h]
        exact rationalChowReindex_mem S _ (hbase d x)
      · intro j L hL d x hx
        apply Submodule.mem_comap.mpr
        let a : StackOver.Hom P (projStack K n) := (show P.toOver ⟶ (projStack K n).toOver from q ≫ c j)
        have he := @firstChernChowOperation_flatPullback_reindex K _ P Y hP hY q hq.1 n hq.2
          (stackFiniteLocallyFree_pullback (c j).left (stackProjSpaceO1 K n))
          (stackFiniteLocallyFree_pullback a.left (stackProjSpaceO1 K n)) hL (inv P hP a)
          ⟨stackFiniteLocallyFree_toEtaleIso_of_carrierIso
            (stackFiniteLocallyFree_pullbackCompIso q.left (c j).left _)⟩ d (d-1+n) (by omega) rfl x
        rw [rationalChowReindex_rfl] at he
        dsimp only [L]
        erw [← he]
        apply rationalChowReindex_mem S
        exact hcap j.succ (inv P hP a) _ _ (Submodule.mem_comap.mp hx)
    · intro d x hx
      obtain ⟨e⟩ := stackFiniteLocallyFree_toEtale_pullback_iso p.left (projStack_dm K n).1
        hP.1 (stackProjSpaceO1 K n)
      have h := hcap 0 (inv P hP p) d x hx
      have h0 := etaleModuleHasRank_one_isInvertible _
        (stackFiniteLocallyFree_toEtale_hasRank (projStack_dm K n).1 (stackProjSpaceO1 K n) 1
          (stackProjSpaceO1_rank n))
      have hi := isInvertible_rationalSectionPullbackTarget p.left hP.1 (projStack_dm K n).1 _ h0
      erw [@firstChernChowOperation_iso K _ P hP _ _ hi (inv P hP p) e d]
      exact h

end HodgeAtoms.Stack
