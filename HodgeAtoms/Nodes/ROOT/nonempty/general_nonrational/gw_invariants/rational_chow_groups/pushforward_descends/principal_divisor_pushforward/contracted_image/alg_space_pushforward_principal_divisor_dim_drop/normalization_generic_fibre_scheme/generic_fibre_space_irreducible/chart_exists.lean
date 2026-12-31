module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Sober
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.points.basic
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.source_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.restricted_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.generic_fibre_space_irreducible.chart_exists_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.generic_fibre_space_irreducible.chart_exists_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.generic_fibre_space_irreducible.chart_exists_generic_unique
import StacksFrontier.AlgebraicGeometry.Variety.FindingAffineOpens.OpenImmersionCriterion

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The generic fibre has a scheme chart: there is a scheme `V` (the generic fibre of
the restricted atlas of the normalization source over `B`) and a morphism
`ψ : h_V ⟶ R.space` that is surjective on points and sends every generic point of `V`
to one and the same point of `R.space` — the point over the generic point of the
normalization source. Surjectivity is lifting a field point of `R` to the étale atlas
of the source over a field point lying over the generic point of `B`; uniqueness is
that generic points of `V` lie over the generic point of the source, which is unique,
and the target is an algebraic space, so the fibre-point iso data is an equality. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.generic_fibre_space_irreducible.chart_exists"]
theorem normalizationGenericFibre_space_irreducible_chart_exists {K : Type u} [Field K]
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
    (hB_ne : Nonempty B) [AlgebraicGeometry.IsIntegral B]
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
    ∃ (V : Scheme.{u}) (ψ : yoneda.obj V ⟶ R.space) (v0 : V),
      Function.Surjective (Points.map ψ) ∧ v0 ∈ genericPoints V ∧
        ∀ v w : V, v ∈ genericPoints V → w ∈ genericPoints V →
          Points.map ψ (schemePoint V v) = Points.map ψ (schemePoint V w) := by
  obtain ⟨U, hUred, pU, hpU, a, φ, haE, haS, hUdim, hφ, hφ_dense⟩ :=
    normalizationGenericFibre_atlas_source k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB
      hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq hg_proper
      hg_dense
  obtain ⟨X₁, hX₁red, i₁, hi₁, f₁, hf₁, pX₁, pB, hpX₁, hpB, hfp, hsq, hX₁dim, ha₁E⟩ :=
    normalizationGenericFibre_atlas_restrict k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB
      hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq hg_proper
      hg_dense U hUred pU hpU a φ haE haS hUdim hφ hφ_dense
  obtain ⟨V, ψ, q, r, hpull, hVne, hcompat⟩ :=
    normalizationGenericFibre_space_irreducible_chart_exists_map k hk M₁ M₂ hM₁ hM₂ hM₂_int B
      jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq hg_proper
      hg_dense U hUred pU hpU a φ haE haS hUdim hφ hφ_dense X₁ hX₁red i₁ hi₁ f₁ hf₁ pX₁ pB
      hpX₁ hpB hfp hsq hX₁dim ha₁E R
  obtain ⟨v⟩ := hVne
  obtain ⟨v0, hv0, _⟩ := Stacks.AlgebraicGeometry.exists_genericPoint_specializes v
  exact ⟨V, ψ, v0,
    normalizationGenericFibre_space_irreducible_chart_exists_surjective k hk M₁ M₂ hM₁ hM₂
      hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq
      hg_proper hg_dense U hUred pU hpU a φ haE haS hUdim hφ hφ_dense X₁ hX₁red i₁ hi₁ f₁ hf₁
      pX₁ pB hpX₁ hpB hfp hsq hX₁dim ha₁E R V ψ q r hpull hcompat, hv0,
    normalizationGenericFibre_space_irreducible_chart_exists_generic_unique k hk M₁ M₂ hM₁ hM₂
      hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq
      hg_proper hg_dense U hUred pU hpU a φ haE haS hUdim hφ hφ_dense X₁ hX₁red i₁ hi₁ f₁ hf₁
      pX₁ pB hpX₁ hpB hfp hsq hX₁dim ha₁E R V ψ q r hpull hcompat⟩

end HodgeAtoms.Stack
