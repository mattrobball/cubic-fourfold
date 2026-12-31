module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation_step
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transport generation by pullbacks and a first Chern operation along an
equivalence over the base that identifies the two line bundles. -/
theorem rationalChow_eq_top_of_equiv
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
    (L : SheafOfModules.{u + 1} (structureSheaf D.X.toSchPseudofunctor))
    (M : SheafOfModules.{u + 1} (structureSheaf Q.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf D.X.toSchPseudofunctor) L]
    [hM : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Q.X.toSchPseudofunctor) M]
    (line : Nonempty (rationalSectionPullbackTarget e.left hQ.1 hD.1 L ≅ M))
    (gen : ∀ S : ∀ d : ℤ, Submodule ℚ (rationalChowGroup Q.X d),
      (∀ (k : ℤ) (a : rationalChowGroup Y.X k),
        rationalChowFlatPullback hQ hY g hg r dg k a ∈ S (k + (r : ℤ))) →
      (∀ (d : ℤ) (x : rationalChowGroup Q.X d), x ∈ S d →
        firstChernChowOperation Q hQ M d x ∈ S (d - 1)) →
      ∀ d, S d = ⊤)
    (T : ∀ d : ℤ, Submodule ℚ (rationalChowGroup D.X d))
    (hpull : ∀ (k : ℤ) (a : rationalChowGroup Y.X k),
      rationalChowFlatPullback hD hY f hf r df k a ∈ T (k + (r : ℤ)))
    (hcap : ∀ (d : ℤ) (x : rationalChowGroup D.X d), x ∈ T d →
      firstChernChowOperation D hD L d x ∈ T (d - 1)) :
    ∀ d, T d = ⊤ := by
  obtain ⟨hp, hflat, hdim⟩ := equiv_isProper_flat_pureDimensionZero hQ hD e he
  obtain ⟨iso⟩ := line
  have hpb := isInvertible_rationalSectionPullbackTarget e.left hQ.1 hD.1 L hL
  let S := fun d => (T d).comap (chowProperPushforward K d hQ hD e hp)
  have hS : ∀ d, S d = ⊤ := by
    apply gen S
    · intro k a
      apply Submodule.mem_comap.mpr
      rw [← rationalChowFlatPullback_eq_pushforward_of_equiv hQ hD hY e he hp f g cell
        hf hg r df dg k a]
      exact hpull k a
    · intro d x hx
      apply Submodule.mem_comap.mpr
      have h := hcap d _ (Submodule.mem_comap.mp hx)
      have eq := (firstChernChowOperation_chowProperPushforward hQ hD e hp L d x).trans
        (congrArg (chowProperPushforward K (d - 1) hQ hD e hp)
          (LinearMap.congr_fun (@firstChernChowOperation_iso K _ Q hQ _ M hpb hM iso d) x))
      exact (congrArg (fun z => z ∈ T (d - 1)) eq).mp h
  intro d
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hx := Submodule.eq_top_iff'.mp (hS d)
    (rationalChowReindex (Int.add_zero d) (rationalChowFlatPullback hQ hD e hflat 0 hdim d x))
  have hx' := Submodule.mem_comap.mp hx
  rw [chowProperPushforward_flatPullback_of_equiv hQ hD e he hp hflat hdim d x] at hx'
  exact hx'

end HodgeAtoms.Stack
