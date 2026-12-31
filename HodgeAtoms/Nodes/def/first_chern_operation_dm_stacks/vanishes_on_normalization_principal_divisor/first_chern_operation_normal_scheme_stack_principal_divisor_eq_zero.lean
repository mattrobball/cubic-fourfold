module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernCapGenerator
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.normal_scheme_stack_whole_substack_topological_krull_dim
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.normal_scheme_stack_principal_divisor_basis_comparison
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.normal_scheme_stack_first_chern_comparison
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute.normal_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative
import TauCeti.AlgebraicGeometry.Chow.DivisorClass

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For a normal integral scheme `Z` over `Spec K`, viewed as its associated stack `X_Z`, the
first Chern operation of an invertible sheaf `L` on `X_Z` kills the pushforward of the principal
divisor of a nonzero rational function on a whole integral closed substack of dimension `m + 1`.
The structure morphism of `Z` is separated, locally of finite type, and quasi-compact, and `X_Z`
is Deligne–Mumford, separated, and finite type. -/
@[blueprint "first_chern_operation_normal_scheme_stack_principal_divisor_eq_zero"]
theorem firstChernOperationDMStacks_normalSchemeStack_principalDivisor_eq_zero
    {K : Type u} [Field K]
    (Z : Over (Spec (CommRingCat.of K)))
    [IsIntegral Z.left]
    [IsNormalScheme Z.left]
    [IsSeparated Z.hom]
    [LocallyOfFiniteType Z.hom]
    [QuasiCompact Z.hom]
    (hZ : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (m : ℤ) (hm : 0 ≤ m)
    (ZW : IntegralSubstack.IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (hZW_top : ZW.W.objects.prop = ⊤)
    (hZW_dim : ZW.dimension = if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥)
    (νZ : IntegralSubstack.normalizationDatum
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW)
    (L : SheafOfModules.{u + 1}
      (structureSheaf
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor) L]
    (g : (substackFunctionField
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW)ˣ) :
    firstChernOperationDMStacks
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ L m
      (cyclePushforward
        ⟨νZ.sourceWhole.isDeligneMumford, νZ.sourceWhole.isSeparated,
          νZ.sourceWhole.isFiniteType⟩
        hZ
        (show νZ.source.toOver ⟶
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).toOver from
          νZ.nu ≫ ClosedSubstack.inclusionOver _ ZW.W)
        (normalization_pushforward_proper _ ZW νZ) m
        (IntegralSubstack.principalDivisor K _ m ZW hZW_dim νZ g)) = 0 := by
  by_cases hm0 : m = 0
  · subst hm0
    haveI := rationalChowGroup_subsingleton_of_neg
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X (0 - 1) (by norm_num)
    exact Subsingleton.elim _ _
  have hm1 : 1 ≤ m := by omega
  haveI : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  letI : Z.left.Over (Spec (CommRingCat.of K)) := ⟨Z.hom⟩
  haveI : LocallyOfFiniteType (Z.left ↘ Spec (CommRingCat.of K)) :=
    inferInstanceAs (LocallyOfFiniteType Z.hom)
  have hZ_dim := normalSchemeStack_wholeSubstack_topologicalKrullDim Z m ZW hZW_top hZW_dim
  obtain ⟨s, β, γ, hβval, hγ, hα⟩ :=
    normalSchemeStack_principalDivisor_basisComparison Z hZ m hm hZ_dim ZW hZW_top hZW_dim νZ g
  obtain ⟨Lz, hLz, hcomp⟩ := normalSchemeStack_firstChernComparison Z hZ L m
  haveI := hLz
  let β' : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Z.left (m - 1 + 1) :=
    ⟨β.val, by rw [sub_add_cancel]; exact β.property⟩
  have hγ' : ∀ y : Z.left, (β' : AlgebraicGeometry.AlgebraicCycle Z.left ℤ) y =
      (γ : Function.locallyFinsuppWithin
          (Set.univ : Set (StackPoints
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)) ℤ)
        (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor) y) :=
    hγ
  have hC := hcomp β' γ hγ' _ hα
  have hf : TauCeti.AlgebraicGeometry.AlgebraicCycle.div (Units.map s.toMonoidHom g) ∈
      TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Z.left (m - 1 + 1) := by
    rw [← hβval, sub_add_cancel]
    exact β.property
  have hgen : genericPoint Z.left ∈
      TauCeti.AlgebraicGeometry.Chow.pointsOfDimension Z.left (m - 1 + 1 + 1) := by
    have hn : topologicalKrullDim Z.left = ((m + 1).toNat : WithBot ℕ∞) := by
      rw [hZ_dim, if_pos (by omega)]
    have h := (TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension_iff_eq_genericPoint K hn).2 rfl
    rwa [show ((m + 1).toNat : ℤ) = m - 1 + 1 + 1 by
      rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m + 1)]; ring] at h
  have hcap : HodgeAtoms.Chow.cyclesChernCap K Lz β' = 0 := by
    have hβ'eq : β' = ⟨TauCeti.AlgebraicGeometry.AlgebraicCycle.div
        (Units.map s.toMonoidHom g), hf⟩ := Subtype.ext hβval
    rw [hβ'eq]
    exact HodgeAtoms.Chow.FirstChernCapCommute.cyclesChernCap_div_eq_zero_of_isNormal
      K Lz hgen _ hf
  rw [hcap] at hC
  simp only [TensorProduct.tmul_zero] at hC
  have hinj : Function.Injective
      ((exists_addEquiv_chowGroup_schemeStack K Z.left (m - 1)).choose.toIntLinearEquiv.toLinearMap.baseChange
        ℚ) := by
    have hleft : Function.LeftInverse
        ((exists_addEquiv_chowGroup_schemeStack K Z.left (m - 1)).choose.toIntLinearEquiv.symm.toLinearMap.baseChange
          ℚ)
        ((exists_addEquiv_chowGroup_schemeStack K Z.left (m - 1)).choose.toIntLinearEquiv.toLinearMap.baseChange
          ℚ) := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul q x => simp [LinearMap.baseChange_tmul]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    exact hleft.injective
  have hC0 : ((exists_addEquiv_chowGroup_schemeStack K Z.left (m - 1)).choose.toIntLinearEquiv.toLinearMap.baseChange
        ℚ)
      (firstChernOperationDMStacks
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ L m
        (cyclePushforward
          ⟨νZ.sourceWhole.isDeligneMumford, νZ.sourceWhole.isSeparated,
            νZ.sourceWhole.isFiniteType⟩
          hZ
          (show νZ.source.toOver ⟶
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).toOver from
            νZ.nu ≫ ClosedSubstack.inclusionOver _ ZW.W)
          (normalization_pushforward_proper _ ZW νZ) m
          (IntegralSubstack.principalDivisor K _ m ZW hZW_dim νZ g))) =
      ((exists_addEquiv_chowGroup_schemeStack K Z.left (m - 1)).choose.toIntLinearEquiv.toLinearMap.baseChange
        ℚ) 0 := by
    rw [hC, map_zero]
  exact hinj hC0

end HodgeAtoms.Stack
