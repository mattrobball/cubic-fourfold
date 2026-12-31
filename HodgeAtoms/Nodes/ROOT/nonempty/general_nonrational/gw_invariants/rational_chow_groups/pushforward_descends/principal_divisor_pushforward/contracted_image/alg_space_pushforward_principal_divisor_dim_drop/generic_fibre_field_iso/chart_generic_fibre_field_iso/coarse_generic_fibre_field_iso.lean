module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_field_iso.chart_generic_fibre_field_iso.scheme_generic_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_field_iso.chart_generic_fibre_field_iso.coarse_generic_fibre_dense_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_field_iso.chart_generic_fibre_field_iso.coarse_generic_fibre_dominance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_field_iso.chart_generic_fibre_field_iso.coarse_generic_fibre_function_field

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The generic fibre `G` of the coarse open `V_B ⟶ B` and the representing integral scheme `F`
of the stack generic fibre have isomorphic function fields: over the field `K(B)` both `G` and
`F` represent the generic fibre of the normalization source, with `G` its coarse moduli space
through the coarse factor `ψ` and `F` the scheme representing the fibre product `R`; a scheme
representing a Deligne-Mumford stack over a field has the function field of its coarse moduli
space, since the coarse map is then an isomorphism of schemes. -/
@[blueprint "contracted_image.generic_fibre_field_iso.chart_generic_fibre_field_iso.coarse_generic_fibre_field_iso"]
theorem genericFibre_fieldIso_chartGenericFibreFieldIso_coarseGenericFibreFieldIso {K : Type u}
    [Field K]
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
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase)))
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π_W : StackOver.Hom (νM₁.sourceWhole.W.toStackOver νM₁.source) (StackOver.ofAlgSpace M))
    (V : Scheme.{u}) [IsIntegral V] [IsAffine V] (jV : yoneda.obj V ⟶ M.left.obj)
    (hDM : IsDeligneMumford νM₁.sourceWhole.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack
      (νM₁.sourceWhole.W.toStackOver νM₁.source))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack
      (νM₁.sourceWhole.W.toStackOver νM₁.source))
    (hCoarse : coarseModuliSpaceDMStack (νM₁.sourceWhole.W.toStackOver νM₁.source)
      hDM hSep hFT M.left π_W.left)
    (hjV_open : (@IsOpenImmersion).presheaf jV)
    (hjV_dense : DenseRange (Points.map jV))
    (ψ : M.left.obj ⟶ M₂.left.obj)
    (hψmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π_W.left.vcomp (HodgeAtoms.Stack.ofPresheafHom ψ))
      (Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp
          (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left)
        gStack.left)))
    (V_B : Scheme.{u}) [IsIntegral V_B] (i : V_B ⟶ V) (hi : IsOpenImmersion i) (f : V_B ⟶ B)
    (G : Scheme.{u}) [IsIntegral G]
    (hsq : yoneda.map i ≫ jV ≫ ψ = yoneda.map f ≫ jB)
    (eG : G ≅ f.fiber (genericPoint B)) :
    Nonempty (G.functionField ≃+* F.functionField) := by
  classical
  letI : IsOpenImmersion i := hi
  have higen : i (genericPoint V_B) = genericPoint V :=
    isDominant_iff_genericPoint_eq.mp (AlgebraicGeometry.isDominant_of_isOpenImmersion i)
  have hg_dense : DenseRange (Points.map g.left.hom) :=
    genericFibre_fieldIso_chartGenericFibreFieldIso_coarseGenericFibreDenseRange
      k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g
      gStack hg_eq hg_proper R F e hF_proper
  have hf : IsDominant f :=
    genericFibre_fieldIso_chartGenericFibreFieldIso_coarseGenericFibreDominance
      k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g
      gStack hg_eq hg_proper R F e hF_proper M π_W V jV hDM hSep hFT hCoarse hjV_open hjV_dense ψ
      hψmod V_B i hi f hsq hg_dense
  obtain ⟨eVG⟩ :=
    genericFibre_fieldIso_chartGenericFibreFieldIso_schemeGenericFibre
      i hi higen f hf eG
  obtain ⟨eVF⟩ :=
    genericFibre_fieldIso_chartGenericFibreFieldIso_coarseGenericFibreFunctionField
      k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g
      gStack hg_eq hg_proper R F e hF_proper M π_W V jV hDM hSep hFT hCoarse hjV_open hjV_dense ψ
      hψmod hg_dense
  exact ⟨eVG.symm.trans eVF⟩

end HodgeAtoms.Stack
