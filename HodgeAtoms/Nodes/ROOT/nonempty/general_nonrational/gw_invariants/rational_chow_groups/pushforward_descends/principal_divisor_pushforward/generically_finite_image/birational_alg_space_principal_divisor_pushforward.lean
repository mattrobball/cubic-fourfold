module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.cycle_pushforward_of_iso
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Proper pushforward of a principal divisor along a proper birational morphism `h : S ⟶ M` from
a normal integral separated finite-type scheme `S` to an integral separated finite-type algebraic
space `M` of the same dimension `k + 1` over a field `K` preserves the principal divisor. -/
@[blueprint "generically_finite_image.birational_alg_space_principal_divisor_pushforward"]
theorem birational_algSpace_principalDivisor_pushforward {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (S : Scheme.{u}) [S.Over (Spec (.of K))]
    [IsIntegral S] [IsNormalScheme S]
    [IsSeparated (S ↘ Spec (.of K))]
    [LocallyOfFiniteType (S ↘ Spec (.of K))]
    [QuasiCompact (S ↘ Spec (.of K))]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hS : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (SW : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))))
    (hSW_top : SW.W.objects.prop = ⊤)
    (hSW_dim : SW.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νS : normalizationDatum
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))) SW)
    (MW : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hMW_top : MW.W.objects.prop = ⊤)
    (hMW_dim : MW.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM : normalizationDatum (StackOver.ofAlgSpace M) MW)
    (h : Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))) ⟶ M)
    (hStack : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))))
      (StackOver.ofAlgSpace M))
    (hh_eq : hStack.left = HodgeAtoms.Stack.ofPresheafHom h.left.hom)
    (hh_proper : IsProperMorphismDMStacks hS hM hStack)
    (hh_birat : ∃ (U : Scheme.{u}) (i : U ⟶ S) (j : yoneda.obj U ⟶ M.left.obj),
      Nonempty U ∧ IsOpenImmersion i ∧ DenseRange i ∧
      (@IsOpenImmersion).presheaf j ∧ DenseRange (Points.map j) ∧
      yoneda.map i ≫ h.left.hom = j) :
    ∃ e : substackFunctionField (StackOver.ofAlgSpace M) MW ≃+*
        substackFunctionField
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))) SW,
      ∀ r : (substackFunctionField (StackOver.ofAlgSpace M) MW)ˣ,
        cyclePushforward hS hM hStack hh_proper k
          (cyclePushforward
            ⟨νS.sourceWhole.isDeligneMumford, νS.sourceWhole.isSeparated,
              νS.sourceWhole.isFiniteType⟩
            hS
            (show νS.source.toOver ⟶
                (StackOver.ofAlgSpace
                  (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).toOver from
              νS.nu ≫ ClosedSubstack.inclusionOver _ SW.W)
            (normalization_pushforward_proper _ SW νS) k
            (principalDivisor K _ k SW hSW_dim νS (Units.map e.toMonoidHom r))) =
          cyclePushforward
            ⟨νM.sourceWhole.isDeligneMumford, νM.sourceWhole.isSeparated,
              νM.sourceWhole.isFiniteType⟩
            hM
            (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from
              νM.nu ≫ ClosedSubstack.inclusionOver _ MW.W)
            (normalization_pushforward_proper _ MW νM) k
            (principalDivisor K _ k MW hMW_dim νM r) := by
  classical
  obtain ⟨p, hp, hcomm, U, hU, i, j, hi, hj, hi_dense, hj_dense, hij, hpb, hpoints⟩ :=
    birational_algSpace_normalization_open k hk S M hS hM SW hSW_top hSW_dim νS
      MW hMW_top hMW_dim νM h hStack hh_eq hh_proper hh_birat
  obtain ⟨e, he⟩ := divisorialOrder_eq_of_common_open _ _ k SW MW hSW_dim hMW_dim
    νS νM U hU i j hi hj hi_dense hj_dense
  refine ⟨e, ?_⟩
  intro r
  let hNS : IsDeligneMumford νS.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack νS.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack νS.source :=
    ⟨νS.sourceWhole.isDeligneMumford, νS.sourceWhole.isSeparated, νS.sourceWhole.isFiniteType⟩
  let hNM : IsDeligneMumford νM.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack νM.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack νM.source :=
    ⟨νM.sourceWhole.isDeligneMumford, νM.sourceWhole.isSeparated, νM.sourceWhole.isFiniteType⟩
  let divS := principalDivisor K _ k SW hSW_dim νS (Units.map e.toMonoidHom r)
  let divM := principalDivisor K _ k MW hMW_dim νM r
  let push := cyclePushforward hNS hNM p hp k
  have evaluate_push {I J : Type (u + 1)} (L : (I →₀ ℚ) →ₗ[ℚ] (J →₀ ℚ))
      (D : I) (E : J) (h : ∀ D', L (Finsupp.single D' 1) E = Finsupp.single D 1 D')
      (a : I →₀ ℚ) : L a E = a D := by
    have hEval : (Finsupp.lapply E).comp L = Finsupp.lapply D := by
      apply Finsupp.lhom_ext'
      intro D'
      apply LinearMap.ext_ring
      have hsingle : (Finsupp.single D (1 : ℚ)) D' = (Finsupp.single D' (1 : ℚ)) D := by
        by_cases hEq : D = D'
        · subst D'
          rfl
        · simp only [Finsupp.single_apply, ite_eq_right hEq, ite_eq_right (Ne.symm hEq)]
      simpa only [LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.lsingle_apply] using
        (h D').trans hsingle
    simpa only [LinearMap.comp_apply, Finsupp.lapply_apply] using LinearMap.congr_fun hEval a
  have coeff_of_order {I : Type (u + 1)} {G : Type u} [AddCommGroup G]
      (orders : WeilDivisor.OrderSystem I G) (a : G) (D : I) :
      orders.principalDivisor a D = orders.ord D a :=
    orders.coeff_principalDivisor a D
  have hpush : push divS = divM := by
    apply Finsupp.ext
    intro E
    obtain ⟨z, hz⟩ := hpoints E.1 E.2.1
    obtain ⟨D, hD, hcoeff⟩ :=
      cyclePushforward_coeff_of_common_open hNS hNM p hp k U i j hi hj hij hpb E z hz
    have hd : D.1.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥ := by
      rw [ite_eq_left hk, ← WithBot.coe_natCast (α := ℕ∞)]
      exact D.2.1
    have ht : E.1.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥ := by
      rw [ite_eq_left hk, ← WithBot.coe_natCast (α := ℕ∞)]
      exact E.2.1
    calc
      push divS E = divS D := evaluate_push push D E hcoeff divS
      _ = divM E := by
        simpa only [divS, divM, principalDivisor, Finsupp.mapRange_apply, coeff_of_order] using
          congrArg (fun n : ℤ => (n : ℚ)) (he D.1 E.1 hd ht z hD hz r)
  let nS : νS.source.toOver ⟶
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).toOver :=
    νS.nu ≫ ClosedSubstack.inclusionOver _ SW.W
  let nM : νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver :=
    νM.nu ≫ ClosedSubstack.inclusionOver _ MW.W
  let pushM := cyclePushforward hNM hM nM (normalization_pushforward_proper _ MW νM) k
  have hsq := LinearMap.congr_fun
    (cyclePushforward_comp_eq_of_iso hNS hS hNM hM nS hStack p nM
      (normalization_pushforward_proper _ SW νS) hh_proper hp
      (normalization_pushforward_proper _ MW νM) hcomm k) divS
  have hleft : cyclePushforward hS hM hStack hh_proper k
      (cyclePushforward hNS hS nS (normalization_pushforward_proper _ SW νS) k divS) =
        pushM (push divS) := by
    simpa only [LinearMap.comp_apply, pushM, push] using hsq
  have hright : pushM (push divS) = pushM divM := congrArg (fun z => pushM z) hpush
  with_reducible exact hleft.trans hright

end HodgeAtoms.Stack
