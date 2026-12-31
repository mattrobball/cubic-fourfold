module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_field_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_degree_div_zero

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Every top-dimensional pushforward coefficient is the degree of the principal divisor
after restriction to the generic-fibre scheme. -/
@[blueprint "contracted_image.generic_fibre_divisor_coefficient"]
theorem genericFibre_principalDivisor_coefficient {K : Type u} [Field K]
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
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase))) :
    let c := yoneda.preimage (e.hom ≫ R.toBase)
    haveI : IsProper c := hF_proper
    haveI := LocallyOfFiniteType.isLocallyNoetherian c
    haveI : CompactSpace F := (quasiCompact_iff_compactSpace c).mp inferInstance
    ∃ φ : substackFunctionField (StackOver.ofAlgSpace M₁) MW₁ ≃+* F.functionField,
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
  obtain ⟨φ⟩ := genericFibre_fieldIso k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open
    hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq hg_proper R F e hF_proper
  refine ⟨φ, fun r V => ?_⟩
  have h1 : cyclePushforward hM₁ hM₂ gStack hg_proper k
        (cyclePushforward
          ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
            νM₁.sourceWhole.isFiniteType⟩
          hM₁
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W)
          (normalization_pushforward_proper (StackOver.ofAlgSpace M₁) MW₁ νM₁) k
          (principalDivisor K (StackOver.ofAlgSpace M₁) k MW₁ hMW₁_dim νM₁ r)) V = 0 :=
    genericFibre_coefficient_eq_zero k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open
      hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq hg_proper r V
  let c := yoneda.preimage (e.hom ≫ R.toBase)
  haveI : IsProper c := hF_proper
  haveI : IsLocallyNoetherian F := LocallyOfFiniteType.isLocallyNoetherian c
  haveI : CompactSpace F := (quasiCompact_iff_compactSpace c).mp inferInstance
  have h2 : AlgebraicGeometry.AlgebraicCycle.degree c
        (TauCeti.AlgebraicGeometry.AlgebraicCycle.div (Units.map φ.toMonoidHom r)) = 0 :=
    genericFibre_degree_div_eq_zero c hF_proper _
  rw [h1, h2]
  norm_num

end HodgeAtoms.Stack
