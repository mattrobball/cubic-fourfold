module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.scheme_whole_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For a finite surjective scheme cover `p : X_Z ⟶ S` by a normal integral scheme `Z` of
dimension `m + 1`, the stack `X_Z` is Deligne–Mumford, separated and of finite type over
`Spec K`, `p` is proper, and `X_Z` carries a whole integral closed substack of dimension
`m + 1` together with a normalization datum. -/
@[blueprint "finite_cover_scheme_stack_data"]
theorem finiteCover_schemeStackData
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (m : ℤ) (hm : 0 ≤ m)
    (W : IntegralSubstack.IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : IntegralSubstack.normalizationDatum Y W)
    (Z : Over (Spec (CommRingCat.of K)))
    [IsIntegral Z.left]
    [IsNormalScheme Z.left]
    (p : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ν.source)
    (hpCover : IsFiniteSurjectiveSchemeCoverDMStack ν.source Z p)
    (hdimZ : topologicalKrullDim Z.left =
      if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥) :
    ∃ (hZ : IsDeligneMumford
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
      (hp : IsProperMorphismDMStacks hZ
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
          ν.sourceWhole.isFiniteType⟩ p)
      (ZW : IntegralSubstack.IntegralClosedSubstack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
      (_ : ZW.W.objects.prop = ⊤)
      (hZW_dim : ZW.dimension =
        if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥)
      (νZ : IntegralSubstack.normalizationDatum
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW),
      νZ.sourceWhole.W.objects.prop = ⊤ := by
  obtain ⟨hDM_S, hSep_S, hFT_S, hSepZ, hLFTZ, hQCZ, hRep, hSurj⟩ := hpCover
  haveI : IsSeparated Z.hom := hSepZ
  haveI : LocallyOfFiniteType Z.hom := hLFTZ
  haveI : QuasiCompact Z.hom := hQCZ
  have hgood := @schemeStackOver_dm_ft (Spec (CommRingCat.of K)) Z
    inferInstance inferInstance inferInstance
  have hZ : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.1
    · simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.1
    · simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.2
  have hfin : IsRepresentableWith
      (fun {Z' : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z' ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z'),
          IsFinite (yoneda.preimage (e.hom ≫ q)))
      p.left :=
    ⟨hRep.1, hRep.2.1, fun T t => let ⟨R, hR⟩ := hRep.2.2 T t; ⟨R, hR.2⟩⟩
  have hS : IsDeligneMumford ν.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
      ν.sourceWhole.isFiniteType⟩
  have hp : IsProperMorphismDMStacks hZ
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
        ν.sourceWhole.isFiniteType⟩ p :=
    ⟨isProperMorphismDMStacks_of_representable_finite_qc hZ hS p hfin,
      isProperMorphismDMStacks_of_representable_finite_lft hZ hS p hfin,
      isProperMorphismDMStacks_of_representable_finite_separated hZ hS p hfin,
      isProperMorphismDMStacks_of_representable_finite_closed hZ hS p hfin⟩
  obtain ⟨ZW, hZWtop, hZWdim_eq⟩ :=
    chowSchemeCover_single_schemeWholeSubstack Z.left hSepZ hLFTZ hQCZ
  have hZW_dim : ZW.dimension =
      if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥ :=
    hZWdim_eq.trans hdimZ
  obtain ⟨νZ⟩ := IntegralSubstack.dmStackNormalization_exists K
    (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW
  exact ⟨hZ, hp, ZW, hZWtop, hZW_dim, νZ, νZ.source_is_whole⟩

end HodgeAtoms.Stack
