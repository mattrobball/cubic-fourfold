module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.scheme_stack_generic_stabilizer_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.single_generator_point_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.single_generic_point_degree
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TensorProduct Order
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Single-generator case: for an integral closed substack `D` of `S₁`-stack, the point
coefficient of the pushforward of `[D]` equals the finsum over the scheme fibre weighted by
residue degrees. -/
@[blueprint "generically_finite_image.scheme_stack_single_pushforward_height"]
theorem schemeStack_cyclePushforward_single_height {K : Type u} [Field K]
    (k : ℤ)
    (S₁ S₂ : Scheme.{u}) [S₁.Over (Spec (.of K))] [S₂.Over (Spec (.of K))]
    [IsSeparated (S₁ ↘ Spec (.of K))]
    [LocallyOfFiniteType (S₁ ↘ Spec (.of K))]
    [QuasiCompact (S₁ ↘ Spec (.of K))]
    [IsSeparated (S₂ ↘ Spec (.of K))]
    [LocallyOfFiniteType (S₂ ↘ Spec (.of K))]
    [QuasiCompact (S₂ ↘ Spec (.of K))]
    (g : S₁ ⟶ S₂) [g.IsOver (Spec (.of K))] [IsProper g]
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
    (gStack : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K)))))
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map g))
    (hg_proper : IsProperMorphismDMStacks hS₁ hS₂ gStack)
    (e₁ : rationalCycleGroupDMStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K)))))
        hS₁.1 hS₁.2.1 hS₁.2.2 k ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] cyclesOfDimension
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X k))
    (he₁ : ∀ (W : {W : IntegralClosedSubstack
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))) //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
        (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.1.W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) t →
        IsRepresentableWith (HoldsViaSome @Surjective) t →
        ∃ (ξ : StackPoints
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X)
          (α : cyclesOfDimension
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X k),
          closure {ξ} = Set.range (StackPoints.ofScheme
            (t.vcomp (ClosedSubstack.inclusionOver _ W.1.W).left)) ∧
          (∀ η : StackPoints
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X,
            closure {η} = closure {ξ} → η = ξ) ∧
          (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X)) ℤ) =
            Function.locallyFinsuppWithin.single ξ 1 ∧
          e₁ (Finsupp.single W 1) = (1 : ℚ) ⊗ₜ[ℤ] α)
    (e₂ : rationalCycleGroupDMStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K)))))
        hS₂.1 hS₂.2.1 hS₂.2.2 k ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] cyclesOfDimension
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X k))
    (he₂ : ∀ (W : {W : IntegralClosedSubstack
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))) //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
        (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.1.W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) t →
        IsRepresentableWith (HoldsViaSome @Surjective) t →
        ∃ (ξ : StackPoints
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X)
          (α : cyclesOfDimension
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X k),
          closure {ξ} = Set.range (StackPoints.ofScheme
            (t.vcomp (ClosedSubstack.inclusionOver _ W.1.W).left)) ∧
          (∀ η : StackPoints
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X,
            closure {η} = closure {ξ} → η = ξ) ∧
          (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X)) ℤ) =
            Function.locallyFinsuppWithin.single ξ 1 ∧
          e₂ (Finsupp.single W 1) = (1 : ℚ) ⊗ₜ[ℤ] α)
    (D : {W : IntegralClosedSubstack
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))) //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (y : S₂) :
    rationalCyclePointCoefficient
      (StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack S₂).toSchPseudofunctor) y)
      (e₂ (cyclePushforward hS₁ hS₂ gStack hg_proper k (Finsupp.single D 1))) =
      ∑ᶠ x ∈ g ⁻¹' {y},
        rationalCyclePointCoefficient
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack S₁).toSchPseudofunctor) x)
          (e₁ (Finsupp.single D 1)) * (g.residueDegree x : ℚ) := by
  classical
  obtain ⟨V, r, d, _hr, hfactor, hdense, hdegree, hpush, hzero⟩ :=
    cyclePushforward_single_spec (K := K) hS₁ hS₂ gStack hg_proper k D
  have hstab₁ := schemeStack_genericStabilizerOrder_one (K := K) S₁ D.1
  have hstab₂ := schemeStack_genericStabilizerOrder_one (K := K) S₂ V
  obtain ⟨U₁, t₁, ht₁_etale, ht₁_surj⟩ := D.1.etaleAtlas_exists
  obtain ⟨ξ₁, α₁, hclosure₁, hunique₁, hsingle₁, he₁single⟩ :=
    he₁ D U₁ t₁ ht₁_etale ht₁_surj
  obtain ⟨U₂, t₂, ht₂_etale, ht₂_surj⟩ := V.etaleAtlas_exists
  let φ₁ := StackPoints.ofScheme
    (Pseudofunctor.StrongTrans.id (schemeStack S₁).toSchPseudofunctor)
  let φ₂ := StackPoints.ofScheme
    (Pseudofunctor.StrongTrans.id (schemeStack S₂).toSchPseudofunctor)
  obtain ⟨x₀, hx₀, hgeneric, hres, hdrop⟩ :=
    schemeStack_single_genericPoint_degree (K := K) S₁ S₂ g gStack hg_eq D.1 V r
      hfactor hdense d hdegree U₁ t₁ ht₁_etale ht₁_surj ξ₁ hclosure₁ U₂ t₂ ht₂_etale ht₂_surj
  have hφ₁inj : Function.Injective φ₁ := by
    exact (isHomeomorph_stackPointsOfScheme_id S₁).injective
  have hφ₂inj : Function.Injective φ₂ := by
    exact (isHomeomorph_stackPointsOfScheme_id S₂).injective
  have hφ₁eq (x : S₁) : φ₁ x = ξ₁ ↔ x = x₀ := by
    constructor
    · intro h
      apply hφ₁inj
      exact h.trans hx₀.symm
    · intro h
      rw [h]
      exact hx₀
  have hcoeff₁ (x : S₁) :
      rationalCyclePointCoefficient (φ₁ x) (e₁ (Finsupp.single D 1)) =
        if x = x₀ then (1 : ℚ) else 0 := by
    have hcoeff := rationalCyclePointCoefficient_singleGenerator (K := K) hS₁ k e₁ D
      ξ₁ α₁ he₁single hsingle₁ (φ₁ x) (1 : ℚ)
    calc
      rationalCyclePointCoefficient (φ₁ x) (e₁ (Finsupp.single D 1)) =
          if φ₁ x = ξ₁ then (1 : ℚ) else 0 := hcoeff
      _ = if x = x₀ then (1 : ℚ) else 0 := by
        rw [propext (hφ₁eq x)]
  have hsum (y : S₂) :
      (∑ᶠ x ∈ g ⁻¹' {y},
        rationalCyclePointCoefficient (φ₁ x) (e₁ (Finsupp.single D 1)) *
          (g.residueDegree x : ℚ)) =
        if g x₀ = y then (g.residueDegree x₀ : ℚ) else 0 := by
    rw [finsum_eq_single _ x₀]
    · by_cases hxy : g x₀ = y
      · have hxmem : x₀ ∈ g ⁻¹' {y} := by simp [hxy]
        simp [hcoeff₁, hxmem, hxy]
      · have hxmem : x₀ ∉ g ⁻¹' {y} := by simp [hxy]
        simp [hcoeff₁, hxmem, hxy]
    · intro x hx
      simp [hcoeff₁, hx]
  by_cases hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
  · obtain ⟨ξ₂, α₂, hclosure₂, hunique₂, hsingle₂, he₂single⟩ :=
      he₂ ⟨V, hV⟩ U₂ t₂ ht₂_etale ht₂_surj
    have hgeneric' : closure {φ₂ (g x₀)} = closure {ξ₂} := by
      exact hgeneric.trans hclosure₂.symm
    have hξ₂ : φ₂ (g x₀) = ξ₂ := hunique₂ (φ₂ (g x₀)) hgeneric'
    have hφ₂eq : φ₂ y = ξ₂ ↔ g x₀ = y := by
      constructor
      · intro h
        apply hφ₂inj
        exact hξ₂.trans h.symm
      · intro h
        exact (congrArg φ₂ h).symm.trans hξ₂
    have hpush' :
        cyclePushforward hS₁ hS₂ gStack hg_proper k (Finsupp.single D 1) =
          Finsupp.single ⟨V, hV⟩ (d : ℚ) := by
      simpa [hstab₁, hstab₂] using hpush hV
    calc
      rationalCyclePointCoefficient (φ₂ y)
          (e₂ (cyclePushforward hS₁ hS₂ gStack hg_proper k (Finsupp.single D 1))) =
          if φ₂ y = ξ₂ then (d : ℚ) else 0 := by
        rw [hpush']
        exact rationalCyclePointCoefficient_singleGenerator (K := K) hS₂ k e₂
          ⟨V, hV⟩ ξ₂ α₂ he₂single hsingle₂ (φ₂ y) d
      _ = ∑ᶠ x ∈ g ⁻¹' {y},
          rationalCyclePointCoefficient (φ₁ x) (e₁ (Finsupp.single D 1)) *
            (g.residueDegree x : ℚ) := by
        rw [hsum y, hres]
        simp [hφ₂eq]
  · have hdim : V.dimension ≠ D.1.dimension := by
      intro hEq
      have hdimV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) := by
        simpa [D.2.1] using hEq
      exact hV ⟨hdimV, D.2.2⟩
    have hd : d = 0 := hdrop hdim
    have hsumzero :
        (∑ᶠ x ∈ g ⁻¹' {y},
          rationalCyclePointCoefficient (φ₁ x) (e₁ (Finsupp.single D 1)) *
            (g.residueDegree x : ℚ)) = 0 := by
      rw [hsum y, hres, hd]
      simp
    calc
      rationalCyclePointCoefficient (φ₂ y)
          (e₂ (cyclePushforward hS₁ hS₂ gStack hg_proper k (Finsupp.single D 1))) = 0 := by
        rw [hzero hV, map_zero]
        exact (rationalCyclePointCoefficient (φ₂ y)).map_zero
      _ = ∑ᶠ x ∈ g ⁻¹' {y},
          rationalCyclePointCoefficient (φ₁ x) (e₁ (Finsupp.single D 1)) *
            (g.residueDegree x : ℚ) := hsumzero.symm

end HodgeAtoms.Stack
