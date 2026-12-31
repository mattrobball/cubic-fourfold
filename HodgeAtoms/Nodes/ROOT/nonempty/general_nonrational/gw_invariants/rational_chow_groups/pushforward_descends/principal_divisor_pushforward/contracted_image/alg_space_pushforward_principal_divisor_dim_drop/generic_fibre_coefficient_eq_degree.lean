module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
import TauCeti.Algebra.BigOperators.Finprod
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_degree_div_zero

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_orders
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- In the dominant case, the coefficient at `V` of the pushforward of the principal
divisor is the degree over `K(B)` of the principal divisor on the generic-fibre scheme
`F`: horizontal divisors on the normalization correspond to closed points of `F`, with
orders and residue degrees matching the scheme factors. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree"]
theorem genericFibre_coefficient_eq_degree {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [IsIntegral F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase)))
    (φ : substackFunctionField (StackOver.ofAlgSpace M₁) MW₁ ≃+* F.functionField) :
    let c := yoneda.preimage (e.hom ≫ R.toBase)
    haveI : IsProper c := hF_proper
    haveI : IsLocallyNoetherian F := LocallyOfFiniteType.isLocallyNoetherian c
    haveI : CompactSpace F := (quasiCompact_iff_compactSpace c).mp inferInstance
    ∀ (r : (substackFunctionField (StackOver.ofAlgSpace M₁) MW₁)ˣ)
      (V : {V : IntegralClosedSubstack (StackOver.ofAlgSpace M₂) //
        V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
      cyclePushforward hM₁ hM₂ gStack hg_proper k
        (cyclePushforward
          ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
            νM₁.sourceWhole.isFiniteType⟩
          hM₁
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W)
          (normalization_pushforward_proper (StackOver.ofAlgSpace M₁) MW₁ νM₁) k
          (principalDivisor K (StackOver.ofAlgSpace M₁) k MW₁ hMW₁_dim νM₁ r)) V =
        Int.cast (AlgebraicGeometry.AlgebraicCycle.degree c
          (TauCeti.AlgebraicGeometry.AlgebraicCycle.div (Units.map φ.toMonoidHom r))) := by
  classical
  intro c r V
  have hc : IsProper c := hF_proper
  have hnoeth : IsLocallyNoetherian F := LocallyOfFiniteType.isLocallyNoetherian c
  have hcompact : CompactSpace F := (quasiCompact_iff_compactSpace c).mp inferInstance
  let hWtilde : IsDeligneMumford νM₁.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack νM₁.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack νM₁.source :=
    ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
      νM₁.sourceWhole.isFiniteType⟩
  let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
    show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
      νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
  have hνincl : IsProperMorphismDMStacks hWtilde hM₁ iν :=
    normalization_pushforward_proper (StackOver.ofAlgSpace M₁) MW₁ νM₁
  let q : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₂) :=
    show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from iν ≫ gStack
  have hq : IsProperMorphismDMStacks hWtilde hM₂ q :=
    dmStackProperComposition hWtilde hM₁ hM₂ iν gStack hνincl hg_proper
  let z := principalDivisor K (StackOver.ofAlgSpace M₁) k MW₁ hMW₁_dim νM₁ r
  have hfun : cyclePushforward hWtilde hM₂ q hq k z V =
      cyclePushforward hM₁ hM₂ gStack hg_proper k
        (cyclePushforward hWtilde hM₁ iν hνincl k z) V := by
    have h := LinearMap.congr_fun
      ((properCyclePushforwardFunctoriality νM₁.source hWtilde k).2
        (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂) hM₁ hM₂
        iν gStack hνincl hg_proper hq) z
    exact congrArg (fun a : rationalCycleGroupDMStack (StackOver.ofAlgSpace M₂)
      hM₂.1 hM₂.2.1 hM₂.2.2 k => a V) h
  have hdegree : AlgebraicGeometry.AlgebraicCycle.degree c
      (TauCeti.AlgebraicGeometry.AlgebraicCycle.div (Units.map φ.toMonoidHom r)) = 0 :=
    genericFibre_degree_div_eq_zero c hc _
  obtain ⟨ι, hι⟩ := genericFibre_horizontalPoints k hk M₁ M₂ hM₁ hM₂ hM₂_int
    B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack
    hg_eq hg_proper hg_dense R F e hF_proper
  obtain ⟨ψ, hψ⟩ := genericFibre_horizontalOrders k hk M₁ M₂ hM₁ hM₂ hM₂_int
    B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack
    hg_eq hg_proper hg_dense R F e hF_proper
  have hweight := genericFibre_basisWeight k hk M₁ M₂ hM₁ hM₂ hM₂_int
    B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack
    hg_eq hg_proper hg_dense R F e hF_proper hq
  let L := (Finsupp.lapply V).comp (cyclePushforward hWtilde hM₂ q hq k)
  let term := fun D => z D * L (Finsupp.single D 1)
  let s := Units.map ψ.toMonoidHom r
  let pointTerm := fun x : F => (F.ord (s : F.functionField) x : ℚ) * (c.residueDegree x : ℚ)
  have hsum : L z = ∑ᶠ D, term D := by
    have hz : (∑ D ∈ z.support, z D • Finsupp.single D (1 : ℚ)) = z := by
      simpa only [Finsupp.sum, Finsupp.smul_single, smul_eq_mul, mul_one]
        using Finsupp.sum_single z
    have hsupport : Function.support term ⊆ (↑z.support : Set _) := by
      intro D hD
      exact Finsupp.mem_support_iff.mpr fun h => hD (by simp [term, h])
    rw [finsum_eq_sum_of_support_subset term hsupport]
    simpa only [map_sum, map_smul, smul_eq_mul, term] using (congrArg (fun a => L a) hz).symm
  have hfin : Function.HasFiniteSupport
      (fun x : F => c.residueDegree x • (TauCeti.AlgebraicGeometry.AlgebraicCycle.div s) x) :=
    (TauCeti.AlgebraicGeometry.AlgebraicCycle.div s).finite_support.subset
      fun x hx h => hx (by simp only [h, smul_zero])
  have hdeg : (Int.cast (AlgebraicGeometry.AlgebraicCycle.degree c
      (TauCeti.AlgebraicGeometry.AlgebraicCycle.div s)) : ℚ) = ∑ᶠ x, pointTerm x := by
    have hcast := map_finsum (Int.castRingHom ℚ) hfin
    simp only [Int.coe_castRingHom] at hcast
    rw [AlgebraicGeometry.AlgebraicCycle.degree_apply, hcast]
    refine finsum_congr fun x => ?_
    simp only [pointTerm, TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply, nsmul_eq_mul]
    rw [Int.cast_mul, Int.cast_natCast, mul_comm]
  have hdegreeψ : AlgebraicGeometry.AlgebraicCycle.degree c
      (TauCeti.AlgebraicGeometry.AlgebraicCycle.div s) = 0 :=
    genericFibre_degree_div_eq_zero c hc _
  calc
    _ = L z := hfun.symm
    _ = ∑ᶠ D, term D := hsum
    _ = ∑ᶠ x, term (ι x) := by
      symm
      apply TauCeti.finsum_comp_eq_of_injective ι.injective
      intro D hD
      have hw : L (Finsupp.single D 1) = 0 := by
        apply (hweight D V).2
        rintro ⟨x, hx⟩
        exact hD ⟨x, (hι x D).mp hx⟩
      change z D * L (Finsupp.single D 1) = 0
      rw [hw, mul_zero]
    _ = ∑ᶠ x : {x : F // Order.coheight x = 1}, pointTerm x.1 := by
      refine finsum_congr fun x => ?_
      have hx := (hι x (ι x)).mpr rfl
      have ho : z (ι x) = (F.ord (s : F.functionField) x.1 : ℚ) := hψ r x (ι x) hx
      have hw : L (Finsupp.single (ι x) 1) = (c.residueDegree x.1 : ℚ) :=
        (hweight (ι x) V).1 x hx
      change z (ι x) * L (Finsupp.single (ι x) 1) = pointTerm x.1
      rw [ho, hw]
    _ = ∑ᶠ x, pointTerm x := by
      apply TauCeti.finsum_comp_eq_of_injective Subtype.val_injective
      intro x hx
      have hx' : Order.coheight x ≠ 1 := fun h => hx ⟨⟨x, h⟩, rfl⟩
      simp [pointTerm, F.ord_eq_zero_of_coheight_neq_one hx']
    _ = _ := hdeg.symm.trans (congrArg (fun n : ℤ => (n : ℚ)) (hdegreeψ.trans hdegree.symm))

end HodgeAtoms.Stack
