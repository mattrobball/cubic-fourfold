module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.finite_cover_gz_dense
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.finite_cover_function_field_finite_dimensional
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.generically_finite_principal_divisor_norm_pushforward
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.principal_divisor_pow_smul
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.finite_cover_principal_divisor_sourceWhole_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.source_dimension_eq
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

open scoped Bicategory Pseudofunctor.StrongTrans

local notation "XZ" Z =>
  HodgeAtoms.Stack.StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

namespace HodgeAtoms.Stack

universe u

/-- With all data of a finite surjective scheme cover `p : X_Z ⟶ S` supplied (the cover is
proper, `ZW` is a whole integral closed substack of `X_Z` of dimension `m + 1` with
normalization datum `νZ`, and `g` is the pullback along `p` of the rational function `f`
transported to `S`), pushing the principal divisor of `g` forward first to `X_Z` and then
along `p` to `S` gives a positive rational multiple of the principal divisor of `f` on `S`. -/
@[blueprint "finite_cover_pushforward_principal_divisor_eq"]
theorem finiteCover_pushforward_pullback_principalDivisor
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
    (f : (substackFunctionField Y W)ˣ)
    (hZ : IsDeligneMumford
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
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW)
    (gZ : StackOver.Hom (ZW.W.toStackOver
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
        (ν.sourceWhole.W.toStackOver ν.source))
    (_ : Nonempty (((show ZW.W.toStack.toSchPseudofunctor ⟶
          ν.sourceWhole.W.toStack.toSchPseudofunctor from
          gZ.left) ≫
          (show ν.sourceWhole.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            (ν.sourceWhole.W.inclusionOver ν.source).left)) ≅
        (show ZW.W.toStack.toSchPseudofunctor ⟶ (XZ Z).X.toSchPseudofunctor from
          (ZW.W.inclusionOver (XZ Z)).left) ≫
          (show (XZ Z).X.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            p.left)))
    (ψ : substackFunctionField ν.source ν.sourceWhole →+*
      substackFunctionField
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW)
    (_ : IntegralSubstack.SubstackFunctionFieldPullback ν.source
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom)))
      ν.sourceWhole ZW gZ ψ)
    (g : (substackFunctionField
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW)ˣ)
    (hg : g = Units.map ψ.toMonoidHom (Units.map ν.fieldIso.toMonoidHom f)) :
    ∃ q : ℚ,
      0 < q ∧
      cyclePushforward hZ
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
          ν.sourceWhole.isFiniteType⟩ p hp m
        (cyclePushforward
          ⟨νZ.sourceWhole.isDeligneMumford, νZ.sourceWhole.isSeparated,
            νZ.sourceWhole.isFiniteType⟩
          hZ
          (show νZ.source.toOver ⟶
              (StackOver.ofAlgSpace
                (Over.mk (AlgSpace.ofScheme.map Z.hom))).toOver from
            νZ.nu ≫ ClosedSubstack.inclusionOver
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW.W)
          (normalization_pushforward_proper
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW νZ) m
          (IntegralSubstack.principalDivisor K
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom)))
            m ZW hZW_dim νZ g)) =
        q • IntegralSubstack.principalDivisor K Y m W hW ν f := by
  have hZWtop : ZW.W.objects.prop = ⊤ := by assumption
  have hcomm : Nonempty (((show ZW.W.toStack.toSchPseudofunctor ⟶
          ν.sourceWhole.W.toStack.toSchPseudofunctor from
          gZ.left) ≫
          (show ν.sourceWhole.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            (ν.sourceWhole.W.inclusionOver ν.source).left)) ≅
        (show ZW.W.toStack.toSchPseudofunctor ⟶ (XZ Z).X.toSchPseudofunctor from
          (ZW.W.inclusionOver (XZ Z)).left) ≫
          (show (XZ Z).X.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            p.left)) := by assumption
  have hψpull : IntegralSubstack.SubstackFunctionFieldPullback ν.source
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom)))
      ν.sourceWhole ZW gZ ψ := by assumption
  have hS : IsDeligneMumford ν.source.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
      ν.sourceWhole.isFiniteType⟩
  have hZWprops := closedSubstack_inherits_stack_properties (XZ Z) ZW
  have hSWprops := closedSubstack_inherits_stack_properties ν.source ν.sourceWhole
  have hgZproper : IsProperMorphismDMStacks hZWprops hSWprops gZ :=
    isProperMorphismDMStacks_of_closedSubstacks hZ hS p hp ZW.W ν.sourceWhole.W
      hZWprops hSWprops gZ hcomm
  have hdense := finiteCover_gz_dense Y W ν Z p hpCover ZW hZWtop gZ hcomm
  have hV : ν.sourceWhole.dimension =
      if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥ := by
    rw [IntegralSubstack.source_dimension_eq Y W ν]
    exact hW
  letI : Algebra (substackFunctionField ν.source ν.sourceWhole)
      (substackFunctionField
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW) :=
    ψ.toAlgebra
  obtain ⟨hfin, hfree⟩ :=
    finiteCover_functionField_finiteDimensional Y W ν Z p hpCover ZW hZWtop gZ hcomm ψ hψpull
  haveI := hfin
  haveI := hfree
  have hψmap : algebraMap (substackFunctionField ν.source ν.sourceWhole)
      (substackFunctionField
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW) = ψ := by
    ext x
    simp [RingHom.algebraMap_toAlgebra]
  obtain ⟨ν', c, hcpos, hBeq⟩ :=
    genericallyFinite_principalDivisor_norm_pushforward hZ hS p hp m hm ZW hZW_dim νZ g
      ν.sourceWhole hV hZWprops hSWprops gZ hgZproper hcomm hdense ψ hψpull hψmap
  have hnorm : Units.map (Algebra.norm (substackFunctionField ν.source ν.sourceWhole) :
        substackFunctionField
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW →*
        substackFunctionField ν.source ν.sourceWhole) g =
      (Units.map ν.fieldIso.toMonoidHom f) ^
        Module.finrank (substackFunctionField ν.source ν.sourceWhole)
          (substackFunctionField
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW) := by
    rw [hg]
    ext
    simp only [Units.coe_map, Units.val_pow_eq_pow_val]
    rw [← hψmap]
    exact Algebra.norm_algebraMap _
  have hnontriv : ∀ {S : Scheme.{u}} [S.IsSeparated] [CompactSpace S] [IsLocallyNoetherian S]
      (X : StackOver S) (W : IntegralSubstack.IntegralClosedSubstack X),
      Nontrivial (substackFunctionField X W) := by
    intro S _ _ _ X W
    haveI : IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties X W).2.2
    rw [substackFunctionField_def]
    infer_instance
  haveI := hnontriv ν.source ν.sourceWhole
  haveI := hnontriv (XZ Z) ZW
  have hn : 0 < Module.finrank (substackFunctionField ν.source ν.sourceWhole)
      (substackFunctionField
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW) :=
    (Module.finrank_pos_iff_of_free _ _).2 inferInstance
  refine ⟨c * (Module.finrank (substackFunctionField ν.source ν.sourceWhole)
      (substackFunctionField
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW) : ℚ),
    mul_pos hcpos (by exact_mod_cast hn), ?_⟩
  rw [hBeq, hnorm, principalDivisor_pow_smul, map_smul,
    finiteCover_principalDivisor_sourceWhole_eq Y m W hW ν f ν', smul_smul]

end HodgeAtoms.Stack
