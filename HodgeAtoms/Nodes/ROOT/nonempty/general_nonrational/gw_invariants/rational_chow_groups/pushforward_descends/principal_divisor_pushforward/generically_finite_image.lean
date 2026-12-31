module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.cycle_pushforward_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.alg_space_chow_lemma_dominating_schemes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.Nagata

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If the reduced image `V` of `W` in `Y` has dimension `k + 1`, proper pushforward to `Y` of the
cycle of a principal divisor from the normalization of `W` is a rational multiple of the pushforward
of a principal divisor from a normalization of `V`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image"]
theorem principal_divisor_pushforward_of_image_dim_eq {K : Type u} [Field K]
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
    (ν : normalizationDatum X W) (r : (substackFunctionField X W)ˣ)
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
    (hVdim : V.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥) :
    ∃ (ν' : normalizationDatum Y V) (r' : (substackFunctionField Y V)ˣ) (c : ℚ),
      cyclePushforward hX hY p hp k
        (cyclePushforward
          ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
          hX (show ν.source.toOver ⟶ X.toOver from
            ν.nu ≫ ClosedSubstack.inclusionOver X W.W)
          (normalization_pushforward_proper X W ν) k
          (principalDivisor K X k W hW ν r)) =
        c • cyclePushforward
          ⟨ν'.sourceWhole.isDeligneMumford, ν'.sourceWhole.isSeparated,
            ν'.sourceWhole.isFiniteType⟩
          hY (show ν'.source.toOver ⟶ Y.toOver from
            ν'.nu ≫ ClosedSubstack.inclusionOver Y V.W)
          (normalization_pushforward_proper Y V ν') k
          (principalDivisor K Y k V hVdim ν' r') := by
  classical
  obtain ⟨ν'⟩ := dmStackNormalization_exists K Y V
  by_cases hk : 0 ≤ k
  swap
  · refine ⟨ν', 1, 0, ?_⟩
    have : IsEmpty {Z : IntegralClosedSubstack Y //
        Z.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} :=
      ⟨fun Z => hk Z.2.2⟩
    exact Subsingleton.elim _ _
  have hWtilde : IsDeligneMumford ν.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
  have hVtilde : IsDeligneMumford ν'.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ν'.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ν'.source :=
    ⟨ν'.sourceWhole.isDeligneMumford, ν'.sourceWhole.isSeparated, ν'.sourceWhole.isFiniteType⟩
  have hiV : IsProperMorphismDMStacks hVs hY (V.W.inclusionOver Y) :=
    closedSubstack_inclusionOver_isProper hY V.W hVs
  obtain ⟨M_V, π_V, hMV_sep, hMV_ft, hCoarseV⟩ :=
    coarseModuliSpace_exists (V.W.toStackOver Y) hVs.1 hVs.2.1 hVs.2.2
  have hMV_int : integralAlgebraicSpace M_V.left :=
    integral_coarse_moduli_space Y V M_V.left ⟨hVs.1, hVs.2.1, hVs.2.2, π_V.left, hCoarseV⟩
  obtain ⟨hMV_DM, hπV, hπV_inj, hdescV⟩ :=
    coarseModuli_pushforward_injective hVs M_V hMV_sep hMV_ft π_V hCoarseV
  have hMV : IsDeligneMumford (StackOver.ofAlgSpace M_V).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M_V) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M_V) :=
    ⟨hMV_DM, hMV_sep, hMV_ft⟩
  obtain ⟨hnuW, hnuW_dense, M₁, π₁, hM₁, hCoarse₁, hπ₁, MW₁, hMW₁_top, hMW₁_dim, νM₁, eW,
      hpushW, -⟩ :=
    coarseModuli_pushforward_principalDivisor k hk W hW ν
  obtain ⟨hnuV, -, M₂, π₂, hM₂, hCoarse₂, hπ₂, MW₂, hMW₂_top, hMW₂_dim, νM₂, eV,
      hpushV, hbiratV⟩ :=
    coarseModuli_pushforward_principalDivisor k hk V hVdim ν'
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
  obtain ⟨g₂, g₂Stack, hg₂_eq, hg₂_proper, ⟨eg₂⟩, hg₂_birat⟩ :=
    hbiratV M_V π_V hMV hCoarseV
  rcases algSpace_chowLemma_dominatingSchemes k hk M₁ M₂ M_V hM₁ hM₂ hMV hMV_int
      MW₁ hMW₁_top hMW₁_dim MW₂ hMW₂_top hMW₂_dim
      g₁ g₁Stack hg₁_eq hg₁_proper hg₁_dense
      g₂ g₂Stack hg₂_eq hg₂_proper hg₂_birat with
    ⟨S₁, S₂, hS₁_over, hS₂_over, gS,
      hS₁_int, hS₂_int, hS₁_norm, hS₂_norm,
      hS₁_sep, hS₁_lft, hS₁_qc, hS₂_sep, hS₂_lft, hS₂_qc,
      hgS_over, hgS_proper, hgS_dom,
      hS₁_dim, hS₂_dim, hS₁_good, hS₂_good,
      SW₁, νS₁, SW₂, νS₂, gSStack, h₁, h₁Stack, h₂, h₂Stack,
      hSW₁_top, hSW₁_dim, hSW₂_top, hSW₂_dim, hgS_eq, hpropers,
      hh₁_eq, hh₂_eq, hh₁_birat, hh₂_birat, ⟨eSq⟩⟩
  obtain ⟨hgS_stack_proper, hh₁_proper, hh₂_proper⟩ := hpropers hS₁_good hS₂_good
  let := hS₁_over
  let := hS₂_over
  have := hS₁_int
  have := hS₂_int
  have := hS₁_norm
  have := hS₂_norm
  have := hS₁_sep
  have := hS₁_lft
  have := hS₁_qc
  have := hS₂_sep
  have := hS₂_lft
  have := hS₂_qc
  have := hgS_over
  have := hgS_proper
  have := hgS_dom
  obtain ⟨e₁, hbirat₁⟩ :=
    birational_algSpace_principalDivisor_pushforward k hk S₁ M₁ hS₁_good hM₁
      SW₁ hSW₁_top hSW₁_dim νS₁ MW₁ hMW₁_top hMW₁_dim νM₁ h₁ h₁Stack hh₁_eq hh₁_proper hh₁_birat
  obtain ⟨e₂, hbirat₂⟩ :=
    birational_algSpace_principalDivisor_pushforward k hk S₂ M₂ hS₂_good hM₂
      SW₂ hSW₂_top hSW₂_dim νS₂ MW₂ hMW₂_top hMW₂_dim νM₂ h₂ h₂Stack hh₂_eq hh₂_proper hh₂_birat
  obtain ⟨s₁, s₂, hnormS⟩ :=
    schemeStack_pushforward_principalDivisor_norm k hk S₁ S₂ hS₁_dim hS₂_dim gS hS₁_good hS₂_good
      SW₁ hSW₁_top hSW₁_dim νS₁ SW₂ hSW₂_top hSW₂_dim νS₂ gSStack hgS_eq hgS_stack_proper
  let : Algebra S₂.functionField S₁.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap gS).hom.toAlgebra
  let rM₁ := Units.map eW.toMonoidHom r
  let rS₁ := Units.map e₁.toMonoidHom rM₁
  let rS₂ := Units.map s₂.symm.toMonoidHom
    (Units.map (Algebra.norm S₂.functionField : S₁.functionField →* S₂.functionField)
      (Units.map s₁.toMonoidHom rS₁))
  let rM₂ := Units.map e₂.symm.toMonoidHom rS₂
  let r' := Units.map eV.symm.toMonoidHom rM₂
  let c : ℚ := (genericStabilizerOrder Y V : ℚ) / (genericStabilizerOrder X W : ℚ)
  have he₂_rM₂ : Units.map e₂.toMonoidHom rM₂ = rS₂ := by ext; simp [rM₂]
  have heV_r' : Units.map eV.toMonoidHom r' = rM₂ := by ext; simp [r']
  have heV_ne : (genericStabilizerOrder Y V : ℚ) ≠ 0 := by
    exact_mod_cast (genericStabilizerOrder_pos Y V).ne'
  have hstep_W := hpushW r
  have hstep_V := hpushV r'
  rw [heV_r'] at hstep_V
  have hstep_birat₁ := hbirat₁ rM₁
  have hstep_normS := hnormS rS₁
  have hstep_birat₂ := hbirat₂ rM₂
  rw [he₂_rM₂] at hstep_birat₂
  have hcomp_h₂_g₂ := dmStackProperComposition hS₂_good hM₂ hMV h₂Stack g₂Stack hh₂_proper hg₂_proper
  have hsq1 := LinearMap.congr_fun
    (cyclePushforward_comp_eq_of_iso hWtilde hM₁ hVs hMV π₁ g₁Stack q₁ π_V
      hπ₁ hg₁_proper hq₁ hπV ⟨eg₁⟩ k)
    (principalDivisor K X k W hW ν r)
  have hsq2 := LinearMap.congr_fun
    (cyclePushforward_comp_eq_of_iso hVtilde hM₂ hVs hMV π₂ g₂Stack ν'.nu π_V
      hπ₂ hg₂_proper hnuV hπV ⟨eg₂⟩ k)
    (principalDivisor K Y k V hVdim ν' r')
  have hsq3 := LinearMap.congr_fun
    (cyclePushforward_comp_eq_of_iso hS₁_good hM₁ hS₂_good hMV h₁Stack g₁Stack gSStack
      (show (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).toOver ⟶
          (StackOver.ofAlgSpace M_V).toOver from h₂Stack ≫ g₂Stack)
      hh₁_proper hg₁_proper hgS_stack_proper hcomp_h₂_g₂ ⟨eSq⟩ k)
    (cyclePushforward
      ⟨νS₁.sourceWhole.isDeligneMumford, νS₁.sourceWhole.isSeparated, νS₁.sourceWhole.isFiniteType⟩
      hS₁_good (show νS₁.source.toOver ⟶ _ from νS₁.nu ≫ ClosedSubstack.inclusionOver _ SW₁.W)
      (normalization_pushforward_proper _ SW₁ νS₁) k
      (principalDivisor K _ k SW₁ hSW₁_dim νS₁ rS₁))
  have hfun_h₂g₂ := LinearMap.congr_fun
    ((properCyclePushforwardFunctoriality _ hS₂_good k).2
      (StackOver.ofAlgSpace M₂) (StackOver.ofAlgSpace M_V) hM₂ hMV h₂Stack g₂Stack
      hh₂_proper hg₂_proper hcomp_h₂_g₂)
    (cyclePushforward hS₁_good hS₂_good gSStack hgS_stack_proper k
      (cyclePushforward
        ⟨νS₁.sourceWhole.isDeligneMumford, νS₁.sourceWhole.isSeparated, νS₁.sourceWhole.isFiniteType⟩
        hS₁_good (show νS₁.source.toOver ⟶ _ from νS₁.nu ≫ ClosedSubstack.inclusionOver _ SW₁.W)
        (normalization_pushforward_proper _ SW₁ νS₁) k
        (principalDivisor K _ k SW₁ hSW₁_dim νS₁ rS₁)))
  have h_on_MV :
      cyclePushforward hVs hMV π_V hπV k
        (cyclePushforward hWtilde hVs q₁ hq₁ k (principalDivisor K X k W hW ν r)) =
      cyclePushforward hVs hMV π_V hπV k
        (c • cyclePushforward hVtilde hVs ν'.nu hnuV k
          (principalDivisor K Y k V hVdim ν' r')) := by
    dsimp only [LinearMap.comp_apply] at hsq1 hsq2 hsq3 hfun_h₂g₂
    rw [← hsq1, hstep_W, map_smul, ← hstep_birat₁, hsq3, hfun_h₂g₂, hstep_normS, hstep_birat₂]
    rw [map_smul, ← hsq2]
    have hV_scale :
        cyclePushforward hM₂ hMV g₂Stack hg₂_proper k
          (cyclePushforward
            ⟨νM₂.sourceWhole.isDeligneMumford, νM₂.sourceWhole.isSeparated,
              νM₂.sourceWhole.isFiniteType⟩
            hM₂ (show νM₂.source.toOver ⟶ _ from νM₂.nu ≫ ClosedSubstack.inclusionOver _ MW₂.W)
            (normalization_pushforward_proper _ MW₂ νM₂) k
            (principalDivisor K _ k MW₂ hMW₂_dim νM₂ rM₂)) =
        (genericStabilizerOrder Y V : ℚ) •
          cyclePushforward hM₂ hMV g₂Stack hg₂_proper k
            (cyclePushforward hVtilde hM₂ π₂ hπ₂ k (principalDivisor K Y k V hVdim ν' r')) := by
      rw [hstep_V, map_smul, smul_smul, mul_inv_cancel₀ heV_ne, one_smul]
    rw [hV_scale, smul_smul]
    congr 1
    dsimp only [c]
    ring
  have h_on_V := hπV_inj k h_on_MV
  refine ⟨ν', r', c, ?_⟩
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
  have hR1 := LinearMap.congr_fun
    ((properCyclePushforwardFunctoriality ν'.source hVtilde k).2
      (V.W.toStackOver Y) Y hVs hY ν'.nu (ClosedSubstack.inclusionOver Y V.W)
      hnuV hiV (normalization_pushforward_proper Y V ν'))
    (principalDivisor K Y k V hVdim ν' r')
  dsimp only [LinearMap.comp_apply] at hsq_top hR1
  rw [hsq_top, h_on_V, map_smul, ← hR1]

end HodgeAtoms.Stack
