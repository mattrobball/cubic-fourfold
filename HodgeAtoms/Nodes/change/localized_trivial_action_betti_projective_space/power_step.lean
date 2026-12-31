module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.power_recurrence
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.proper
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.power_push
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.injectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_iso_congr

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
theorem projProduct_chowPowerSum_injective {K : Type} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (n : ℕ) (d : ℤ) :
    let P := StackOver.twoFibreProduct (toBaseHomL (projStack K n)) (toBaseHomL Y)
    let hP : IsSeparatedDMFiniteType P := twoFibreProduct_dmFiniteType hY (baseStackL_dm K)
      (projStack_dm K n) (toBaseHomL Y) (toBaseHomL (projStack K n))
    let p := StackOver.twoFibreProductFst (toBaseHomL (projStack K n)) (toBaseHomL Y)
    let q := StackOver.twoFibreProductSnd (toBaseHomL (projStack K n)) (toBaseHomL Y)
    let L₀ := stackFiniteLocallyFree_toEtale (stackProjSpaceO1 K n)
    let h₀ : TauCeti.SheafOfModules.IsInvertible L₀ :=
      etaleModuleHasRank_one_isInvertible L₀
        (stackFiniteLocallyFree_toEtale_hasRank (projStack_dm K n).1 (stackProjSpaceO1 K n) 1
          (stackProjSpaceO1_rank n))
    let pL : StackInGroupoids.Hom P.X (projStack K n).X := p.left
    let L := rationalSectionPullbackTarget pL hP.1 (projStack_dm K n).1 L₀
    let hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L :=
      isInvertible_rationalSectionPullbackTarget pL hP.1 (projStack_dm K n).1 L₀ h₀
    let hq := projProductPr_flat_pureL K n Y hY
    ∀ (M : SheafOfModules.{1} (structureSheaf P.X.toSchPseudofunctor))
      [hM : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) M],
      (M ≅ L) →
  let term : ∀ j : Fin (n + 1),
      rationalChowGroup Y.X (d - (n : ℤ) + (j : ℤ)) →ₗ[ℚ] rationalChowGroup P.X d :=
    fun j =>
      (rationalChowReindex (X := P.X)
          (show d - (n : ℤ) + ((j : ℕ) : ℤ) + (n : ℤ) - ((j : ℕ) : ℤ) = d by omega)).comp
        ((firstChernChowOperationIter P hP M (j : ℕ) (d - (n : ℤ) + ((j : ℕ) : ℤ) + (n : ℤ))).comp
          (rationalChowFlatPullback hP hY q hq.1 n hq.2 (d - (n : ℤ) + ((j : ℕ) : ℤ))))
  Function.Injective ((∑ j : Fin (n+1), (term j).comp (LinearMap.proj j)) :
    (∀ j : Fin (n+1), rationalChowGroup Y.X (d - (n : ℤ) + (j : ℤ))) →ₗ[ℚ]
    rationalChowGroup P.X d) := by
  intro P hP p q L₀ h₀ pL L hL hq M hM e
  apply chowPowerSum_injective_of_push hP hY q (projProductPr_isProper K n Y hY) hq.1 n hq.2 M
  intro k a r hr t h
  rw [@firstChernChowOperationIter_iso_congr K _ P hP M L hM hL e r _]
  exact projProduct_hyperplane_power_push Y hY k a n r hr t h

end HodgeAtoms.Stack
