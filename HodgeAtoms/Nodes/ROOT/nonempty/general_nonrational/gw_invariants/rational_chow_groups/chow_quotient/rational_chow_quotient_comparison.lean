module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.normalized_relations_kernel
public import Mathlib.LinearAlgebra.Isomorphisms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TensorProduct

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

open Classical in
/-- Under the cycle-basis identification, the span of normalization-pushforward
principal cycles is the scalar extension of the integral rational-equivalence
subgroup. The induced rational Chow isomorphism is characterized by taking the
class of each integral closed substack to the tensor of its generic-point class. -/
@[blueprint "rational_chow_quotient_comparison"]
theorem rationalChowQuotientComparison {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (k : ℤ) :
    ∃! e : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
        rationalEquivalenceSubspace K X hX k) ≃ₗ[ℚ] rationalChowGroup X.X k,
      (rationalEquivalenceSubspace K X hX k).map
        (rationalCycleBasisComparison X hX k).choose.toLinearMap =
        (RatEquiv X.X k).toIntSubmodule.baseChange ℚ ∧
      ∀ (W : {W : IntegralClosedSubstack X //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
        (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.1.W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) t →
        IsRepresentableWith (HoldsViaSome @Surjective) t →
        ∃ (ξ : StackPoints X.X) (α : cyclesOfDimension X.X k),
          closure {ξ} = Set.range (StackPoints.ofScheme
            (t.vcomp (ClosedSubstack.inclusionOver X W.1.W).left)) ∧
          (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints X.X)) ℤ) =
            Function.locallyFinsuppWithin.single ξ 1 ∧
          e (Submodule.Quotient.mk (Finsupp.single W 1)) =
            (1 : ℚ) ⊗ₜ[ℤ] ChowGroup.cycleClass α := by
  classical
  let e := (rationalCycleBasisComparison X hX k).choose
  have he := (rationalCycleBasisComparison X hX k).choose_spec
  let p := rationalEquivalenceSubspace K X hX k
  let r := (RatEquiv X.X k).toIntSubmodule
  let q : cyclesOfDimension X.X k →ₗ[ℤ] ChowGroup X.X k :=
    ChowGroup.cycleClass.toIntLinearMap
  have hq : Function.Surjective q := ChowGroup.cycleClass_surjective
  have hker : LinearMap.ker (q.baseChange ℚ) = r.baseChange ℚ := by
    change LinearMap.ker (q.baseChange ℚ) = LinearMap.range (r.subtype.baseChange ℚ)
    have hExact : Function.Exact r.subtype q := by
      rw [LinearMap.exact_iff]
      rw [Submodule.range_subtype, AddMonoidHom.coe_toIntLinearMap_ker,
        ChowGroup.ker_cycleClass]
    have hTensor := lTensor_exact ℚ hExact hq
    apply Submodule.restrictScalars_injective ℤ
    rw [← LinearMap.ker_restrictScalars, ← LinearMap.range_restrictScalars]
    exact hTensor.linearMap_ker_eq
  have hnormalized : p.map e.toLinearMap = r.baseChange ℚ :=
    normalizedRelations_baseChange X hX k e he
  have hrel : p.map e.toLinearMap = LinearMap.ker (q.baseChange ℚ) :=
    hnormalized.trans hker.symm
  let equiv := (Submodule.Quotient.equiv p _ e hrel).trans
    ((q.baseChange ℚ).quotKerEquivOfSurjective (q.baseChange_surjective ℚ hq))
  refine ⟨equiv, ⟨hnormalized, ?_⟩, ?_⟩
  · intro W U t ht hts
    obtain ⟨ξ, α, hξ, _, hα, hgen⟩ := he W U t ht hts
    refine ⟨ξ, α, hξ, hα, ?_⟩
    change (q.baseChange ℚ).quotKerEquivOfSurjective (q.baseChange_surjective ℚ hq)
      (Submodule.Quotient.mk (e (Finsupp.single W 1))) = _
    rw [LinearMap.quotKerEquivOfSurjective_apply_mk, hgen, LinearMap.baseChange_tmul]
    rfl
  · intro e' he'
    have hmaps : e'.toLinearMap.comp p.mkQ = equiv.toLinearMap.comp p.mkQ := by
      apply Finsupp.lhom_ext
      intro W c
      obtain ⟨U, t, ht, hts⟩ := W.1.etaleAtlas_exists
      obtain ⟨ξ, α, hξ, huni, hα, hgen⟩ := he W U t ht hts
      obtain ⟨ξ', α', hξ', hα', hgen'⟩ := he'.2 W U t ht hts
      have hpoint : ξ' = ξ := huni ξ' (hξ'.trans hξ.symm)
      subst ξ'
      have hcycle : α' = α := Subtype.ext (hα'.trans hα.symm)
      subst α'
      have h_eq : e' (Submodule.Quotient.mk (Finsupp.single W 1)) =
          equiv (Submodule.Quotient.mk (Finsupp.single W 1)) := by
        rw [hgen']
        change _ = (q.baseChange ℚ).quotKerEquivOfSurjective (q.baseChange_surjective ℚ hq)
          (Submodule.Quotient.mk (e (Finsupp.single W 1)))
        rw [LinearMap.quotKerEquivOfSurjective_apply_mk, hgen, LinearMap.baseChange_tmul]
        rfl
      have hs : Finsupp.single W c = c • Finsupp.single W (1 : ℚ) := by
        simp
      rw [hs, map_smul, map_smul]
      exact congrArg (c • ·) h_eq
    ext x
    obtain ⟨y, rfl⟩ := p.mkQ_surjective x
    exact LinearMap.congr_fun hmaps y

end HodgeAtoms.Stack
