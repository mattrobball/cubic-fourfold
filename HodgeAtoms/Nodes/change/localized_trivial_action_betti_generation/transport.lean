module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation_step
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transport generation by pullbacks and a family of first Chern operations along an
equivalence over the base that identifies corresponding line bundles. -/
theorem rationalChow_eq_top_of_equiv_family
    {K : Type u} [Field K] {Q D Y : StackOver (Spec (CommRingCat.of K))}
    (hQ : IsSeparatedDMFiniteType Q) (hD : IsSeparatedDMFiniteType D)
    (hY : IsSeparatedDMFiniteType Y)
    (e : StackOver.Hom Q D) (he : e.left.IsFiberwiseEquiv)
    (f : StackOver.Hom D Y) (g : StackOver.Hom Q Y)
    (cell : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Q.X.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor)) (e.left.vcomp f.left) g.left))
    (hf : IsFlatMorphismDMStacks f.left) (hg : IsFlatMorphismDMStacks g.left) (r : ℕ)
    (df : IsPureRelativeDimensionDMStacks f.left r)
    (dg : IsPureRelativeDimensionDMStacks g.left r)
    {ι : Type*} (L : ι → StackFiniteLocallyFreeModule D.X) (M : ι → StackFiniteLocallyFreeModule Q.X)
    (hL : ∀ i, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf D.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (L i)))
    (hM : ∀ i, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Q.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (M i)))
    (line : ∀ i, Nonempty ((stackFiniteLocallyFree_pullback e.left (L i)).carrier ≅ (M i).carrier))
    (gen : ∀ T : ∀ d : ℤ, Submodule ℚ (rationalChowGroup D.X d),
      (∀ (k : ℤ) (a : rationalChowGroup Y.X k),
        rationalChowFlatPullback hD hY f hf r df k a ∈ T (k + (r : ℤ))) →
      (∀ i (d : ℤ) (x : rationalChowGroup D.X d), x ∈ T d →
        @firstChernChowOperation K _ D hD (stackFiniteLocallyFree_toEtale (L i)) (hL i) d x ∈ T (d - 1)) →
      ∀ d, T d = ⊤)
    (S : ∀ d : ℤ, Submodule ℚ (rationalChowGroup Q.X d))
    (hpull : ∀ (k : ℤ) (a : rationalChowGroup Y.X k),
      rationalChowFlatPullback hQ hY g hg r dg k a ∈ S (k + (r : ℤ)))
    (hcap : ∀ i (d : ℤ) (x : rationalChowGroup Q.X d), x ∈ S d →
      @firstChernChowOperation K _ Q hQ (stackFiniteLocallyFree_toEtale (M i)) (hM i) d x ∈ S (d - 1)) :
    ∀ d, S d = ⊤ := by
  obtain ⟨hp, hflat, hdim⟩ := equiv_isProper_flat_pureDimensionZero hQ hD e he
  let T := fun d => (S d).map (chowProperPushforward K d hQ hD e hp)
  have hT : ∀ d, T d = ⊤ := by
    apply gen T
    · intro k a
      exact Submodule.mem_map.mpr ⟨_, hpull k a,
        (rationalChowFlatPullback_eq_pushforward_of_equiv hQ hD hY e he hp f g cell
          hf hg r df dg k a).symm⟩
    · intro i d x hx
      obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hx
      refine Submodule.mem_map.mpr ⟨_, hcap i d z hz, ?_⟩
      obtain ⟨eL⟩ := stackFiniteLocallyFree_toEtale_pullback_iso e.left hD.1 hQ.1 (L i)
      obtain ⟨eM⟩ := line i
      have hpb := isInvertible_rationalSectionPullbackTarget e.left hQ.1 hD.1 _ (hL i)
      have hi := @firstChernChowOperation_iso K _ Q hQ _ _ hpb (hM i)
        (eL ≪≫ stackFiniteLocallyFree_toEtaleIso_of_carrierIso eM) d
      have := hL i
      exact ((firstChernChowOperation_chowProperPushforward hQ hD e hp
        (stackFiniteLocallyFree_toEtale (L i)) d z).trans
        (congrArg (chowProperPushforward K (d-1) hQ hD e hp) (LinearMap.congr_fun hi z))).symm
  intro d
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp (Submodule.eq_top_iff'.mp (hT d)
    (chowProperPushforward K d hQ hD e hp x))
  have cancel := rationalChowFlatPullback_comp_pushforward_of_isEquivalence hQ hD e
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp he) hp hflat hdim d
  have heq := cancel z
  rw [hzx, cancel] at heq
  exact heq.symm ▸ hz

end HodgeAtoms.Stack
