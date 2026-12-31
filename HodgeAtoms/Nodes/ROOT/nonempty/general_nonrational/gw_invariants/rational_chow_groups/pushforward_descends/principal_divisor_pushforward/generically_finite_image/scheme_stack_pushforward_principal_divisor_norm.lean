module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.pushforward_div_norm
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.normal_scheme_stack_principal_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.scheme_stack_cycle_pushforward_eq_map_height
import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- For a proper dominant morphism `g : S₁ ⟶ S₂` of normal integral separated finite-type schemes
over a field `K` of the same dimension `k + 1` (`0 ≤ k`), viewed as stacks over `Spec K`, proper
pushforward sends the principal divisor of a rational function `r` on `S₁` to the principal divisor
of its norm `Nm_{K(S₁)/K(S₂)}(r)` on `S₂` (transport of `def.chow.pushforward_div_norm`). -/
@[blueprint "generically_finite_image.scheme_stack_pushforward_principal_divisor_norm"]
theorem schemeStack_pushforward_principalDivisor_norm {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (S₁ S₂ : Scheme.{u}) [S₁.Over (Spec (.of K))] [S₂.Over (Spec (.of K))]
    [AlgebraicGeometry.IsIntegral S₁] [AlgebraicGeometry.IsIntegral S₂]
    [IsNormalScheme S₁] [IsNormalScheme S₂]
    [IsSeparated (S₁ ↘ Spec (.of K))]
    [LocallyOfFiniteType (S₁ ↘ Spec (.of K))]
    [QuasiCompact (S₁ ↘ Spec (.of K))]
    [IsSeparated (S₂ ↘ Spec (.of K))]
    [LocallyOfFiniteType (S₂ ↘ Spec (.of K))]
    [QuasiCompact (S₂ ↘ Spec (.of K))]
    (hS₁_dim : topologicalKrullDim S₁ = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (hS₂_dim : topologicalKrullDim S₂ = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (g : S₁ ⟶ S₂) [g.IsOver (Spec (.of K))] [IsProper g] [IsDominant g]
    (hS₁ : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))))
    (hS₂ : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))))
    (SW₁ : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))))
    (hSW₁_top : SW₁.W.objects.prop = ⊤)
    (hSW₁_dim : SW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νS₁ : normalizationDatum
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))) SW₁)
    (SW₂ : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))))
    (hSW₂_top : SW₂.W.objects.prop = ⊤)
    (hSW₂_dim : SW₂.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νS₂ : normalizationDatum
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))) SW₂)
    (gStack : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K)))))
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map g))
    (hg_proper : IsProperMorphismDMStacks hS₁ hS₂ gStack) :
    letI : Algebra S₂.functionField S₁.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
    ∃ (s₁ : substackFunctionField
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))) SW₁ ≃+*
        S₁.functionField)
      (s₂ : substackFunctionField
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))) SW₂ ≃+*
        S₂.functionField),
      ∀ r : (substackFunctionField
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))) SW₁)ˣ,
        cyclePushforward hS₁ hS₂ gStack hg_proper k
          (cyclePushforward
            ⟨νS₁.sourceWhole.isDeligneMumford, νS₁.sourceWhole.isSeparated,
              νS₁.sourceWhole.isFiniteType⟩
            hS₁
            (show νS₁.source.toOver ⟶
                (StackOver.ofAlgSpace
                  (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).toOver from
              νS₁.nu ≫ ClosedSubstack.inclusionOver _ SW₁.W)
            (normalization_pushforward_proper _ SW₁ νS₁) k
            (principalDivisor K _ k SW₁ hSW₁_dim νS₁ r)) =
          cyclePushforward
            ⟨νS₂.sourceWhole.isDeligneMumford, νS₂.sourceWhole.isSeparated,
              νS₂.sourceWhole.isFiniteType⟩
            hS₂
            (show νS₂.source.toOver ⟶
                (StackOver.ofAlgSpace
                  (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).toOver from
              νS₂.nu ≫ ClosedSubstack.inclusionOver _ SW₂.W)
            (normalization_pushforward_proper _ SW₂ νS₂) k
            (principalDivisor K _ k SW₂ hSW₂_dim νS₂
              (Units.map s₂.symm.toMonoidHom
                (Units.map (Algebra.norm S₂.functionField : S₁.functionField →* S₂.functionField)
                  (Units.map s₁.toMonoidHom r)))) := by
  classical
  let : Algebra S₂.functionField S₁.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
  have : IsLocallyNoetherian S₁ := LocallyOfFiniteType.isLocallyNoetherian (S₁ ↘ Spec (.of K))
  have : IsLocallyNoetherian S₂ := LocallyOfFiniteType.isLocallyNoetherian (S₂ ↘ Spec (.of K))
  let XS₁ := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))
  let XS₂ := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))
  obtain ⟨e₁, he₁⟩ := rationalCycleBasisComparison XS₁ hS₁ k
  obtain ⟨e₂, he₂⟩ := rationalCycleBasisComparison XS₂ hS₂ k
  obtain ⟨s₁, hs₁⟩ := normalSchemeStack_principalDivisor_pointCoefficient k hk S₁ hS₁_dim hS₁
    SW₁ hSW₁_top hSW₁_dim νS₁ e₁ he₁
  obtain ⟨s₂, hs₂⟩ := normalSchemeStack_principalDivisor_pointCoefficient k hk S₂ hS₂_dim hS₂
    SW₂ hSW₂_top hSW₂_dim νS₂ e₂ he₂
  refine ⟨s₁, s₂, fun r => ?_⟩
  have hcoord : ∀ v₁ v₂ : rationalCycleGroupDMStack XS₂ hS₂.1 hS₂.2.1 hS₂.2.2 k,
      (∀ y : S₂,
        rationalCyclePointCoefficient
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack S₂).toSchPseudofunctor) y) (e₂ v₁) =
        rationalCyclePointCoefficient
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack S₂).toSchPseudofunctor) y) (e₂ v₂)) →
      v₁ = v₂ := by
    intro v₁ v₂ hv
    ext D
    obtain ⟨V, q, hq, hqs⟩ := D.1.etaleAtlas_exists
    obtain ⟨η, δ, _, _, hδ, hD⟩ := he₂ D V q hq hqs
    have hEval : (rationalCyclePointCoefficient η).comp e₂.toLinearMap =
        Finsupp.lapply D := by
      apply Finsupp.lhom_ext
      intro E c
      have hsingle : Finsupp.single E c = c • Finsupp.single E (1 : ℚ) := by simp
      rw [hsingle, map_smul, map_smul]
      congr 1
      by_cases hED : E = D
      · subst E
        simp [hD, hδ]
      · obtain ⟨V', q', hq', hqs'⟩ := E.1.etaleAtlas_exists
        obtain ⟨η', δ', _, _, hδ', hE⟩ := he₂ E V' q' hq' hqs'
        have hne : η ≠ η' := by
          intro h
          subst η'
          have hcycle : δ' = δ := Subtype.ext (hδ'.trans hδ.symm)
          subst δ'
          have hF := e₂.injective (hE.trans hD.symm)
          have hcoeff := congrArg (fun w => w E) hF
          simp [hED] at hcoeff
        simp [hE, hδ', hED, hne]
    obtain ⟨y, rfl⟩ := (isHomeomorph_stackPointsOfScheme_id S₂).surjective η
    change Finsupp.lapply (R := ℚ) D v₁ = Finsupp.lapply (R := ℚ) D v₂
    rw [← hEval]
    exact hv y
  apply hcoord
  intro y
  let r₁ : S₁.functionFieldˣ := Units.map s₁.toMonoidHom r
  let αℤ : AlgebraicGeometry.AlgebraicCycle S₁ ℤ :=
    TauCeti.AlgebraicGeometry.AlgebraicCycle.div r₁
  let αℚ : AlgebraicGeometry.AlgebraicCycle S₁ ℚ :=
    ⟨fun x => (αℤ x : ℚ),
      fun _ _ => Set.mem_univ _,
      fun x hx => by
        obtain ⟨U, hU, hfin⟩ := αℤ.supportLocallyFiniteWithinDomain' x hx
        refine ⟨U, hU, hfin.subset fun z hz => ?_⟩
        refine ⟨hz.1, ?_⟩
        intro h0
        have h : αℤ z = 0 := h0
        exact hz.2 (by simp [h])⟩
  have hL := schemeStack_cyclePushforward_pointCoefficient_eq_map_height k S₁ S₂ g hS₁ hS₂
    gStack hg_eq hg_proper e₁ he₁ e₂ he₂
    (cyclePushforward
      ⟨νS₁.sourceWhole.isDeligneMumford, νS₁.sourceWhole.isSeparated,
        νS₁.sourceWhole.isFiniteType⟩
      hS₁
      (show νS₁.source.toOver ⟶ XS₁.toOver from
        νS₁.nu ≫ ClosedSubstack.inclusionOver _ SW₁.W)
      (normalization_pushforward_proper _ SW₁ νS₁) k
      (principalDivisor K _ k SW₁ hSW₁_dim νS₁ r))
    αℚ (hs₁ r) y
  have hcast :
      AlgebraicGeometry.AlgebraicCycle.map g Order.height Order.height αℚ y =
        ((AlgebraicGeometry.AlgebraicCycle.map g Order.height Order.height αℤ y : ℤ) : ℚ) := by
    rw [AlgebraicGeometry.AlgebraicCycle.map_height_apply K,
      AlgebraicGeometry.AlgebraicCycle.map_height_apply K]
    have : CompactSpace S₁ :=
      AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace (S₁ ↘ Spec (.of K))
    have hfin : (g ⁻¹' {y} ∩ Function.support fun x : S₁ =>
        αℤ x * (g.residueDegree x : ℤ)).Finite := by
      refine (Function.locallyFinsupp.finite_support αℤ).subset fun x hx => ?_
      simp only [Set.mem_inter_iff, Function.mem_support, ne_eq] at hx ⊢
      intro h0
      exact hx.2 (by rw [h0]; simp)
    have hmap := (Int.castAddHom ℚ).map_finsum_mem' hfin
    have hα : ∀ x : S₁, αℚ x = (αℤ x : ℚ) := fun x => rfl
    simpa [hα] using hmap.symm
  have hnorm := HodgeAtoms.AlgebraicCycle.map_height_div_eq_div_norm K g
    (hS₁_dim.trans hS₂_dim.symm) r₁
  have hR := hs₂ (Units.map s₂.symm.toMonoidHom
    (Units.map (Algebra.norm S₂.functionField : S₁.functionField →* S₂.functionField) r₁)) y
  have hr₂ : Units.map s₂.toMonoidHom
      (Units.map s₂.symm.toMonoidHom
        (Units.map (Algebra.norm S₂.functionField : S₁.functionField →* S₂.functionField) r₁)) =
      Units.map (Algebra.norm S₂.functionField : S₁.functionField →* S₂.functionField) r₁ := by
    ext
    simp
  rw [hr₂] at hR
  rw [hL, hcast, hnorm, ← hR]

end HodgeAtoms.Stack
