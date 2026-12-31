module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import Mathlib.AlgebraicGeometry.Properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas

/-!
# Noetherian etale atlas of a normalization source

Finite atlas step for the finite support of the section orders: the normalization source
`S` admits a Noetherian etale surjective scheme atlas.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For a separated, quasi-compact, locally Noetherian base `B`, a stack `Y` over `B`, an
integral closed substack `W` of `Y` and a normalization datum `a` of `W` with source `S`,
there is a Noetherian scheme `U` with a representable etale surjective chart
`p : h_U ⟶ S`. -/
@[blueprint "def.first_chern_operation_dm_stacks.section_order_finite_support_child1"]
theorem sectionOrderFiniteSupport_child1
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W) :
    ∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) a.source.X),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p ∧
        IsNoetherian U := by
  obtain ⟨U, p, hAff, hLFT, hEt, hSurj⟩ :=
    exists_affine_etale_atlas a.source a.sourceWhole.isDeligneMumford
      a.sourceWhole.isFiniteType
  have : IsAffine U.left := hAff
  have : LocallyOfFiniteType U.hom := hLFT
  have : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
  exact ⟨U.left, p.left, hEt, hSurj,
    (AlgebraicGeometry.isNoetherian_iff U.left).mpr ⟨inferInstance, inferInstance⟩⟩

end HodgeAtoms.Stack.IntegralSubstack
