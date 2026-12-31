module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_chart_cycle_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.normalization_chart_branch_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.divisor_integral_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack
public import HodgeAtoms.Nodes.def.chow.stack_div
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient.api
public import HodgeAtoms.Nodes.«def».chow.stack_cycles
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TensorProduct Order

open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

set_option maxHeartbeats 1000000 in
open Classical in
/-- The integral principal cycle of a function agrees with the pushforward from every
normalization, under the identification of the cycle bases by generic points.
The coefficient at a point is the weighted sum of normalized divisor orders,
using the degrees of the full divisor fibres over a field representative. -/
@[blueprint "stack_principal_cycle_normalization"]
theorem principalCycleNormalization {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (k : ℤ)
    (e : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ≃ₗ[ℚ] (ℚ ⊗[ℤ] cyclesOfDimension X.X k))
    (he : ∀ (W : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.1.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t →
      IsRepresentableWith (HoldsViaSome @Surjective) t →
      ∃ (ξ : StackPoints X.X) (α : cyclesOfDimension X.X k),
        closure {ξ} = Set.range (StackPoints.ofScheme
          (t.vcomp (ClosedSubstack.inclusionOver X W.1.W).left)) ∧
        (∀ η : StackPoints X.X, closure {η} = closure {ξ} → η = ξ) ∧
        (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints X.X)) ℤ) =
          Function.locallyFinsuppWithin.single ξ 1 ∧
        e (Finsupp.single W 1) = (1 : ℚ) ⊗ₜ[ℤ] α)
    (kpos : 0 ≤ k) (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hps : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (ξ : StackPoints X.X)
    (hξ : closure {ξ} = Set.range (StackPoints.ofScheme
      (p.vcomp (ClosedSubstack.inclusionOver X W.W).left))) :
    ∃ a : substackFunctionField X W ≃+* functionField X.X ξ,
      ∀ (ν : normalizationDatum X W) (f : (substackFunctionField X W)ˣ),
        ∃ α : cyclesOfDimension X.X k,
          (∀ η, (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints X.X)) ℤ) η =
            div X.X ξ (Units.map a.toMonoidHom f) η) ∧
          (let p : ν.source.toOver ⟶ X.toOver := ν.nu ≫ ClosedSubstack.inclusionOver X W.W
           let z := principalDivisor K X k W hW ν f
           ∀ (F : Type u) [Field F]
             (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X),
             let η := StackPoints.ofScheme r (IsLocalRing.closedPoint F)
             (∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) η = m ∧ (m : ℤ) = k) →
             (α.1 η : ℚ) =
               ∑ D ∈ z.support, (finitePointFiberDegree
                 ((ClosedSubstack.inclusionOver ν.source D.1.W).left.vcomp p.left) r : ℚ) * z D) ∧
          e (cyclePushforward
            ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
              ν.sourceWhole.isFiniteType⟩ hX
            (show ν.source.toOver ⟶ X.toOver from ν.nu ≫ ClosedSubstack.inclusionOver X W.W)
            (normalization_pushforward_proper X W ν) k (principalDivisor K X k W hW ν f)) =
            (1 : ℚ) ⊗ₜ[ℤ] α := by
  classical
  obtain ⟨a, _ha, hpoints, hbranches⟩ :=
    normalizationField_branchSum X hX k kpos W hW U p hp hps ξ hξ
  refine ⟨a, fun ν f => ?_⟩
  obtain ⟨hfin, hbranch⟩ := hbranches ν f
  have hheight := (pointHeight_iff_substackDimension X hX (k + 1) ξ).2
    ⟨W, U, p, hW, hp, hps, hξ⟩
  obtain ⟨α, hα⟩ := div_exists_integralCycle X hX k ξ hheight (Units.map a.toMonoidHom f)
  refine ⟨α, hα, ?_, ?_⟩
  · dsimp only
    intro F _ r hη
    rw [hα]
    exact hbranch F r hη
  · have coordinates (z z' : ℚ ⊗[ℤ] cyclesOfDimension X.X k)
        (hz : ∀ η, rationalCyclePointCoefficient η z = rationalCyclePointCoefficient η z') :
        z = z' := by
      obtain ⟨v, rfl⟩ := e.surjective z
      obtain ⟨v', rfl⟩ := e.surjective z'
      congr 1
      ext D
      obtain ⟨V, q, hq, hqs⟩ := D.1.etaleAtlas_exists
      obtain ⟨η, δ, _, _, hδ, hD⟩ := he D V q hq hqs
      have hEval : (rationalCyclePointCoefficient η).comp e.toLinearMap =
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
          obtain ⟨η', δ', _, _, hδ', hE⟩ := he E V' q' hq' hqs'
          have hne : η ≠ η' := by
            intro h
            subst η'
            have hcycle : δ' = δ := Subtype.ext (hδ'.trans hδ.symm)
            subst δ'
            have hF := e.injective (hE.trans hD.symm)
            have hcoeff := congrArg (fun w => w E) hF
            simp [hED] at hcoeff
          simp [hE, hδ', hED, hne]
      change Finsupp.lapply (R := ℚ) D v = Finsupp.lapply (R := ℚ) D v'
      rw [← hEval]
      exact hz η
    apply coordinates
    intro η
    by_cases hη : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) η = m ∧
        (m : ℤ) = k
    · obtain ⟨F, hF, r, rfl⟩ := hpoints η
      let _ : Field F := hF
      have hpush := cyclePushforward_coefficient_finite
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
          ν.sourceWhole.isFiniteType⟩ hX _
        (normalization_pushforward_proper X W ν) k e he hfin
        (principalDivisor K X k W hW ν f) F r hη
      rw [rationalCyclePointCoefficient_tmul, mul_one, hα]
      exact hpush.trans (hbranch F r hη).symm
    · have hzero (v : ℚ ⊗[ℤ] cyclesOfDimension X.X k) :
          rationalCyclePointCoefficient η v = 0 := by
        refine TensorProduct.inductionOn v ?_ ?_
        · intro q β
          have hv : β.1 η = 0 := by
            by_contra hne
            exact hη (β.2 hne)
          simp [hv]
        · intro v w hv hw
          simp [hv, hw]
      rw [hzero, hzero]

end HodgeAtoms.Stack
