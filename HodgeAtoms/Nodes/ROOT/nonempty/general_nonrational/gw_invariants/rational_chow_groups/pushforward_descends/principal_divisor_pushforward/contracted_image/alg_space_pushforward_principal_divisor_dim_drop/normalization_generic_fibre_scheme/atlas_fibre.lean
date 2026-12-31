module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.Topology.PureDimension
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.source_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.restricted_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.generic_fibre_atlas

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The generic-fibre algebraic space of the normalized composite has an étale atlas by a
reduced, locally Noetherian, pure one-dimensional scheme: pull back an étale atlas of the
normalization source, restrict to the dense open `B`, and take the full generic fibre scheme
(not a single irreducible component, which need not surject). -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.atlas_fibre"]
theorem normalizationGenericFibre_atlas_fibre {K : Type u} [Field K]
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
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t)) :
    ∃ (U : Scheme.{u}) (_ : AlgebraicGeometry.IsReduced U)
      (_ : AlgebraicGeometry.IsLocallyNoetherian U)
      (p : yoneda.obj U ⟶ R.space),
      Spaces.EtaleAtlas p ∧ TauCeti.IsPureDimensional 1 ↥U ∧
        topologicalKrullDim U = 1 := by
  obtain ⟨U, hUred, pU, hpU, a, φ, haE, haS, hUdim, hφ, hφ_dense⟩ :=
    normalizationGenericFibre_atlas_source k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB
      hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq hg_proper
      hg_dense
  obtain ⟨X₁, hX₁red, i₁, hi₁, f₁, hf₁, pX₁, pB, hpX₁, hpB, hfp, hsq, hX₁dim, ha₁E⟩ :=
    normalizationGenericFibre_atlas_restrict k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB
      hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq hg_proper
      hg_dense U hUred pU hpU a φ haE haS hUdim hφ hφ_dense
  exact normalizationGenericFibre_atlas_genericFibre k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB
    hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq hg_proper
    hg_dense U hUred pU hpU a φ haE haS hUdim hφ hφ_dense X₁ hX₁red i₁ hi₁ f₁ hf₁ pX₁ pB
    hpX₁ hpB hfp hsq hX₁dim ha₁E R

end HodgeAtoms.Stack
