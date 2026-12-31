module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.coordinates.api
import all HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.coordinates.api
import all HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.mixed_stage_bridge.api
import all HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_iter
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.iterated_projective_bundle
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.power_step
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {K : Type} [Field K] (n r : ℕ)
    (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
include hX

theorem projProductIter_coordinate_invertible (j : Fin r) :
    TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (projProductIter K (List.replicate r n) X).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
        (projProductIter_coordinate K n r X j).left (stackProjSpaceO1 K n))) :=
  etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank (projProductIter_dm K _ X hX).1 _ 1
      (stackFiniteLocallyFree_pullback_rank _ _ 1 (stackProjSpaceO1_rank n)))

set_option cleanup.letToHave false in
theorem projProductIter_chow_injective (N : ℤ) :
    let Z := projProductIter K (List.replicate r n) X
    let q := projProductIter_proj K (List.replicate r n) X
    let hq := projProductIter_proj_flat_pure K n X hX r
    let H := fun j : Fin r => stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
      (projProductIter_coordinate K n r X j.rev).left (stackProjSpaceO1 K n))
    letI : ∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor)
        (H j) := fun j => projProductIter_coordinate_invertible n r X hX j.rev
    Function.Injective (iteratedProjectiveBundleFormulaMap hX (projProductIter_dm K _ X hX)
      r n q hq.1 hq.2 H N) := by
  intro Z q hq H
  let T := fun k : Fin (r+1) => projProductIter K (List.replicate k.val n) X
  let hT : ∀ k, IsSeparatedDMFiniteType (T k) := fun k => projProductIter_dm K _ X hX
  let f := fun k : Fin (r+1) => projProductIter_proj K (List.replicate k.val n) X
  let hf := fun k : Fin (r+1) => projProductIter_proj_flat_pure K n X hX k.val
  let p := fun i : Fin r => StackOver.twoFibreProductSnd (toBaseHomL (projStack K n))
    (toBaseHomL (T i.castSucc))
  let hp := fun i : Fin r => projProductPr_flat_pureL K n (T i.castSucc) (hT i.castSucc)
  let B := fun (k : Fin (r+1)) (j : Fin k.val) => stackFiniteLocallyFree_pullback
    (projProductIter_coordinate K n k.val X j.rev).left (stackProjSpaceO1 K n)
  refine ((@iteratedTrivialProjectiveBundle_chow_of_steps K _ False r n T hT f
    (fun k => (hf k).1) (fun k => (hf k).2) (Iso.refl _) p
    (fun i => (hp i).1) (fun i => (hp i).2) (fun i => Iso.refl _) B
    (fun k j => projProductIter_coordinate_invertible n _ X hX j.rev)
    ?_ ?_ (fun h => h.elim)).1 N).1
  · intro i j
    dsimp only [B, Fin.val_succ]
    rw [Fin.rev_castSucc]
    exact ⟨stackFiniteLocallyFree_toEtaleIso_of_carrierIso (stackFiniteLocallyFree_pullbackCompIso
      (p i).left (projProductIter_coordinate K n i.val X j.rev).left (stackProjSpaceO1 K n))⟩
  · intro i d
    refine ⟨?_, fun h => h.elim⟩
    have he : (projProductIter_coordinate K n (i.val+1) X (Fin.last i.val).rev) =
        StackOver.twoFibreProductFst (toBaseHomL (projStack K n)) (toBaseHomL (T i.castSucc)) := by
      rw [Fin.rev_last]
      rfl
    have hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (T i.succ).X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (B i.succ (Fin.last i.val))) :=
      projProductIter_coordinate_invertible n _ X hX (Fin.last i.val).rev
    refine @projProduct_chowPowerSum_injective K _ (T i.castSucc) (hT i.castSucc) n d _ hL ?_
    dsimp only [B, Fin.val_succ]
    rw [he]
    exact (stackFiniteLocallyFree_toEtale_pullback_iso _ (projStack_dm K n).1
      (hT i.succ).1 (stackProjSpaceO1 K n)).some.symm

end HodgeAtoms.Stack
