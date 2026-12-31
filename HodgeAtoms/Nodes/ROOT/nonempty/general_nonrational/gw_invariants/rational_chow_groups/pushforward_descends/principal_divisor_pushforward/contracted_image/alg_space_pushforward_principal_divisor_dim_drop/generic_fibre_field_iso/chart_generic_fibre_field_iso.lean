module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_field_iso.chart_generic_fibre_field_iso.scheme_generic_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_field_iso.chart_generic_fibre_field_iso.coarse_generic_fibre_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_field_iso.chart_generic_fibre_field_iso.coarse_generic_fibre_field_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The function field of the whole normalization source is the function field of its
generic-fibre scheme `F`: passage to the generic fibre over the generic point of `B` localizes
at the generic point of the target and leaves the stalk at the generic point of the integral
source unchanged. No etale chart is used, so no nontrivial finite extension of function fields
can intervene. -/
@[blueprint "contracted_image.generic_fibre_field_iso.chart_generic_fibre_field_iso"]
theorem genericFibre_fieldIso_chartGenericFibreFieldIso {K : Type u} [Field K]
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
    Nonempty (substackFunctionField νM₁.source νM₁.sourceWhole ≃+* F.functionField) := by
  set A := selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole with hA
  haveI : IsAffine A.2.2.1 := (selectedCoarseDenseAffineOpen_properties
    νM₁.source νM₁.sourceWhole).1
  haveI : IsIntegral A.2.2.1 := (selectedCoarseDenseAffineOpen_properties
    νM₁.source νM₁.sourceWhole).2.2
  have hκeq : substackFunctionField νM₁.source νM₁.sourceWhole = A.2.2.1.functionField :=
    substackFunctionField_def νM₁.source νM₁.sourceWhole
  let eκ : substackFunctionField νM₁.source νM₁.sourceWhole ≃+* A.2.2.1.functionField :=
    (eqToIso hκeq).commRingCatIsoToRingEquiv
  obtain ⟨ψ, V_B, hVBint, i, f, G, hGint, hψmod, hi, higen, hf, ⟨eG⟩, hsq⟩ :=
    genericFibre_fieldIso_chartGenericFibreFieldIso_coarseGenericFibreData k hk M₁ M₂ hM₁ hM₂
      hM₂_int B jB hB_ne hjB_open hjB_dense MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq
      hg_proper R F e hF_proper A.1 A.2.1 A.2.2.1 A.2.2.2.1 A.2.2.2.2.1 A.2.2.2.2.2.1
      A.2.2.2.2.2.2.1 A.2.2.2.2.2.2.2.1 A.2.2.2.2.2.2.2.2.2.1 A.2.2.2.2.2.2.2.2.2.2
  haveI : IsIntegral V_B := hVBint
  haveI : IsIntegral G := hGint
  obtain ⟨eVG⟩ := genericFibre_fieldIso_chartGenericFibreFieldIso_schemeGenericFibre
    i hi higen f hf eG
  obtain ⟨eGF⟩ := genericFibre_fieldIso_chartGenericFibreFieldIso_coarseGenericFibreFieldIso
    k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g
    gStack hg_eq hg_proper R F e hF_proper A.1 A.2.1 A.2.2.1 A.2.2.2.1 A.2.2.2.2.1
    A.2.2.2.2.2.1 A.2.2.2.2.2.2.1 A.2.2.2.2.2.2.2.1 A.2.2.2.2.2.2.2.2.2.1
    A.2.2.2.2.2.2.2.2.2.2 ψ hψmod V_B i hi f G hsq eG
  exact ⟨eκ.trans (eVG.trans eGF)⟩

end HodgeAtoms.Stack
