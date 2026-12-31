module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.commutativity_cap_generator

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The first Chern class cap operations of two line bundles commute: for invertible
`𝒪_Y`-modules `L` and `M` on a separated finite-type Deligne–Mumford stack `Y` over a field
`K`, `c₁(L) ∩ c₁(M) ∩ γ = c₁(M) ∩ c₁(L) ∩ γ` in `CH_{m-2}(Y)_ℚ` for every
`γ ∈ CH_m(Y)_ℚ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.commutativity"]
theorem firstChernChowOperation_commutativity
    {K : Type u} [Field K] :
    let B := Spec (CommRingCat.of K)
    ∀ (Y : StackOver B) (hY : IsSeparatedDMFiniteType Y)
      (L M : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) M]
      (m : ℤ) (γ : rationalChowGroup Y.X m),
      firstChernChowOperation Y hY L (m - 1) (firstChernChowOperation Y hY M m γ) =
        firstChernChowOperation Y hY M (m - 1) (firstChernChowOperation Y hY L m γ) := by
  intro B Y hY L M hL hM m γ
  have hChow : ∀ (d : ℤ)
      (N : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) N]
      (w : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 d),
      firstChernChowOperation Y hY N d
          ((rationalChowQuotientComparison Y hY d).exists.choose
            (Submodule.Quotient.mk w)) =
        firstChernOperationDMStacks Y hY N d w := by
    intro d N _ w
    unfold firstChernChowOperation
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
  obtain ⟨q, rfl⟩ := EquivLike.surjective
    (rationalChowQuotientComparison Y hY m).exists.choose γ
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (rationalEquivalenceSubspace K Y hY m) q
  simp only [Submodule.mkQ_apply, hChow]
  have hgen : ∀ V : IntegralClosedSubstack Y,
      firstChernChowOperation Y hY L (m - 1) (firstChernCapGenerator Y hY M V m) =
        firstChernChowOperation Y hY M (m - 1) (firstChernCapGenerator Y hY L V m) :=
    fun V => @firstChernCapGenerator_commutativity K _ Y hY L M _ _ m V
  have hmaps : (firstChernChowOperation Y hY L (m - 1)).comp
        (firstChernOperationDMStacks Y hY M m) =
      (firstChernChowOperation Y hY M (m - 1)).comp
        (firstChernOperationDMStacks Y hY L m) := by
    apply Finsupp.lhom_ext
    intro V q
    have hsingle : ∀ (N : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
        [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) N]
        (q : ℚ), firstChernOperationDMStacks Y hY N m (Finsupp.single V q) =
          q • firstChernCapGenerator Y hY N V.1 m := by
      intro N _ q
      unfold firstChernOperationDMStacks
      rw [Finsupp.linearCombination_single]
    simp only [LinearMap.comp_apply, hsingle, map_smul, hgen V.1]
  simpa only [LinearMap.comp_apply] using LinearMap.congr_fun hmaps w

end HodgeAtoms.Stack
