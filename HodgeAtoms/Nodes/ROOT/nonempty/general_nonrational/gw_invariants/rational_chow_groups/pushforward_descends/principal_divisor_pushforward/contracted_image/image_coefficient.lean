module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.cycle_pushforward_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `q = p ∘ i_W ∘ ν : W~ ⟶ Y`. If the reduced image `V` of `W` in `Y` has dimension `k`
with `0 ≤ k`, then the `cyclePushforward` coefficient at `⟨V, hVk⟩` of the stack principal divisor
`principalDivisor K X k W hW ν r` along `q` is zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.image_coefficient"]
theorem pushforward_principalDivisor_coeff_image_eq_zero {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (k : ℤ) (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W)
    (V : IntegralClosedSubstack Y)
    (hWs : IsDeligneMumford (W.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (hVs : IsDeligneMumford (V.W.toStackOver Y).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (V.W.toStackOver Y) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver Y))
    (factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (hfactor : IsProperMorphismDMStacks hWs hVs factor)
    (hcomm : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
          factor.left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.W.inclusionOver Y).left)) ≅
        (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left)))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (factor.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (hq : IsProperMorphismDMStacks
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩ hY
      (show ν.source.toOver ⟶ Y.toOver from
        (show ν.source.toOver ⟶ X.toOver from ν.nu ≫ ClosedSubstack.inclusionOver X W.W) ≫ p))
    (r : (substackFunctionField X W)ˣ)
    (hVk : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k) :
    cyclePushforward
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
      hY (show ν.source.toOver ⟶ Y.toOver from
        (show ν.source.toOver ⟶ X.toOver from ν.nu ≫ ClosedSubstack.inclusionOver X W.W) ≫ p)
      hq k (principalDivisor K X k W hW ν r) ⟨V, hVk⟩ = 0 := by
  classical
  have hk : 0 ≤ k := hVk.2
  have hWtilde : IsDeligneMumford ν.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
  have hiV : IsProperMorphismDMStacks hVs hY (V.W.inclusionOver Y) :=
    closedSubstack_inclusionOver_isProper hY V.W hVs
  let b := selectedCoarseDenseAffineOpen Y V
  let M_V := b.1
  let π_V := b.2.1
  let B := b.2.2.1
  let jB := b.2.2.2.1
  have hMV_sep : dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M_V) :=
    selectedCoarseDenseAffineOpen_isSeparatedStack_fst Y V
  have hMV_ft : dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M_V) :=
    selectedCoarseDenseAffineOpen_isFiniteTypeStack_fst Y V
  have hCoarseV : coarseModuliSpaceDMStack (V.W.toStackOver Y) hVs.1 hVs.2.1 hVs.2.2
      M_V.left π_V.left := b.2.2.2.2.2.2.2.1
  have hMV_int : integralAlgebraicSpace M_V.left :=
    integral_coarse_moduli_space Y V M_V.left ⟨hVs.1, hVs.2.1, hVs.2.2, π_V.left, hCoarseV⟩
  have hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞) :=
    (coarseDenseAffineDimension Y V).trans hVk.1
  obtain ⟨hMV_DM, hπV, hπV_inj, hdescV⟩ :=
    coarseModuli_pushforward_injective hVs M_V hMV_sep hMV_ft π_V hCoarseV
  have hMV : IsDeligneMumford (StackOver.ofAlgSpace M_V).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M_V) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M_V) :=
    ⟨hMV_DM, hMV_sep, hMV_ft⟩
  obtain ⟨hnuW, hnuW_dense, M₁, π₁, hM₁, hCoarse₁, hπ₁, MW₁, hMW₁_top, hMW₁_dim, νM₁, eW,
      hpushW, -⟩ :=
    coarseModuli_pushforward_principalDivisor k hk W hW ν
  let q₁ : StackOver.Hom ν.source (V.W.toStackOver Y) :=
    show ν.source.toOver ⟶ (V.W.toStackOver Y).toOver from ν.nu ≫ factor
  have hq₁ : IsProperMorphismDMStacks hWtilde hVs q₁ :=
    dmStackProperComposition hWtilde hWs hVs ν.nu factor hnuW hfactor
  have hq₁_dense : @Dense (dmFiniteTypeProperStacks.points (V.W.toStackOver Y).X)
      (dmFiniteTypeProperStacks.pointsTopology (V.W.toStackOver Y).X)
      {y | ∃ a : StackFieldPoint ν.source.X.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points (V.W.toStackOver Y).X from
          Quot.mk _ ⟨a.S, a.isSpecOfField,
            (q₁.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    obtain ⟨fmap, hfmap, hfv⟩ := stackPoints_map_continuous
      (X := W.W.toStack) (Y := V.W.toStack) factor.left
    let tW := dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    let tV := dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    have hfr : DenseRange fmap := hdense.mono (by
      rintro y ⟨a, rfl⟩
      exact ⟨_, hfv a⟩)
    refine (hfr.dense_image hfmap hnuW_dense).mono ?_
    rintro y ⟨x, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, hfv ⟨a.S, a.isSpecOfField, (ν.nu.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩⟩
  obtain ⟨g₁, g₁Stack, hg₁_eq, hg₁_proper, ⟨eg₁⟩, hg₁_dense_imp⟩ :=
    hdescV hWtilde M₁ hM₁ π₁ hCoarse₁ q₁ hq₁
  have hg₁_dense : DenseRange (Points.map g₁.left.hom) := hg₁_dense_imp hq₁_dense
  have hdrop := algSpace_pushforward_principalDivisor_dim_drop k hk M₁ M_V hM₁ hMV hMV_int
    B jB b.2.2.2.2.2.2.2.2.1.2.1 b.2.2.2.2.2.2.2.2.1.2.2
    b.2.2.2.2.2.2.2.2.2.1 b.2.2.2.2.2.2.2.2.2.2 hB_dim
    MW₁ hMW₁_top hMW₁_dim νM₁ g₁ g₁Stack hg₁_eq hg₁_proper hg₁_dense
    (Units.map eW.toMonoidHom r)
  have hsq1 := LinearMap.congr_fun
    (cyclePushforward_comp_eq_of_iso hWtilde hM₁ hVs hMV π₁ g₁Stack q₁ π_V
      hπ₁ hg₁_proper hq₁ hπV ⟨eg₁⟩ k)
    (principalDivisor K X k W hW ν r)
  have h_on_MV :
      cyclePushforward hVs hMV π_V hπV k
        (cyclePushforward hWtilde hVs q₁ hq₁ k (principalDivisor K X k W hW ν r)) =
      cyclePushforward hVs hMV π_V hπV k 0 := by
    dsimp only [LinearMap.comp_apply] at hsq1
    rw [← hsq1, hpushW r, map_smul, hdrop, smul_zero, map_zero]
  have h_on_V :
      cyclePushforward hWtilde hVs q₁ hq₁ k (principalDivisor K X k W hW ν r) = 0 :=
    hπV_inj k h_on_MV
  obtain ⟨ecomm⟩ := hcomm
  have hiso_top : Nonempty
      (((show ν.source.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (show ν.source.toOver ⟶ X.toOver from
              ν.nu ≫ ClosedSubstack.inclusionOver X W.W).left) ≫ p.left) ≅
        ((show ν.source.X.toSchPseudofunctor ⟶ (V.W.toStackOver Y).X.toSchPseudofunctor from
            q₁.left) ≫ (ClosedSubstack.inclusionOver Y V.W).left)) :=
    ⟨(Bicategory.associator _ _ _).trans
      ((Bicategory.whiskerLeftIso ν.nu.left ecomm.symm).trans
        (Bicategory.associator _ _ _).symm)⟩
  have hsq_top := LinearMap.congr_fun
    (cyclePushforward_comp_eq_of_iso hWtilde hX hVs hY
      (show ν.source.toOver ⟶ X.toOver from ν.nu ≫ ClosedSubstack.inclusionOver X W.W)
      p q₁ (ClosedSubstack.inclusionOver Y V.W)
      (normalization_pushforward_proper X W ν) hp hq₁ hiV hiso_top k)
    (principalDivisor K X k W hW ν r)
  have hfun_q := LinearMap.congr_fun
    ((properCyclePushforwardFunctoriality ν.source hWtilde k).2 X Y hX hY
      (show ν.source.toOver ⟶ X.toOver from ν.nu ≫ ClosedSubstack.inclusionOver X W.W)
      p (normalization_pushforward_proper X W ν) hp hq)
    (principalDivisor K X k W hW ν r)
  dsimp only [LinearMap.comp_apply] at hsq_top hfun_q
  have hzero :
      cyclePushforward hWtilde hY
        (show ν.source.toOver ⟶ Y.toOver from
          (show ν.source.toOver ⟶ X.toOver from ν.nu ≫ ClosedSubstack.inclusionOver X W.W) ≫ p)
        hq k (principalDivisor K X k W hW ν r) = 0 := by
    rw [hfun_q, hsq_top, h_on_V, map_zero]
  rw [hzero]
  rfl

end HodgeAtoms.Stack
