module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.principal_cycle_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists
public import Mathlib.Topology.Compactness.LocallyFinite
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
public import HodgeAtoms.Nodes.«def».chow.stack_ratequiv
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TensorProduct

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

open Classical in
/-- Under the cycle identification the normalized relations span the extension of
scalars of the integral rational-equivalence subgroup generated using the
weighted orders over full normalization fibres. -/
@[blueprint "stack_normalized_relations_kernel"]
theorem normalizedRelations_baseChange {K : Type u} [Field K]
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
        e (Finsupp.single W 1) = (1 : ℚ) ⊗ₜ[ℤ] α) :
    (rationalEquivalenceSubspace K X hX k).map e.toLinearMap =
      (RatEquiv X.X k).toIntSubmodule.baseChange ℚ := by
  classical
  by_cases hk : 0 ≤ k
  swap
  · haveI : IsEmpty {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} :=
      ⟨fun W => hk W.2.2⟩
    ext x
    have hx : x = 0 := e.symm.injective (Subsingleton.elim _ _)
    simp [hx]
  let relations := (rationalEquivalenceSubspace K X hX k).map e.toLinearMap
  let r := (RatEquiv X.X k).toIntSubmodule
  change relations = r.baseChange ℚ
  refine le_antisymm ?_ ((Submodule.baseChange_le_iff_le_comap).2 ?_)
  · dsimp only [relations]
    rw [rationalEquivalenceSubspace_eq]
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨z, ⟨W, hW, ν, f, rfl⟩, rfl⟩
    obtain ⟨U, t, ht, hts⟩ := W.etaleAtlas_exists
    have hW' : W.dimension = WithBot.some (Int.toNat (k + 1) : ℕ∞) ∧ 0 ≤ k + 1 := by
      have hkp : 0 ≤ k + 1 := by omega
      exact ⟨by simpa [hkp] using hW, hkp⟩
    obtain ⟨e', he'⟩ := rationalCycleBasisComparison X hX (k + 1)
    obtain ⟨ξ, _, hξ, _, _, _⟩ := he' ⟨W, hW'⟩ U t ht hts
    have hheight := (pointHeight_iff_substackDimension X hX (k + 1) ξ).2
      ⟨W, U, t, hW, ht, hts, hξ⟩
    obtain ⟨a, ha⟩ := principalCycleNormalization X hX k e he hk W hW U t ht hts ξ hξ
    obtain ⟨α, hα, _, hαeq⟩ := ha ν f
    change e _ ∈ r.baseChange ℚ
    rw [hαeq]
    apply Submodule.tmul_mem_baseChange_of_mem
    apply AddSubgroup.subset_closure
    exact ⟨PUnit.{u + 2}, fun _ => ξ, fun _ => Units.map a.toMonoidHom f,
      fun _ => hheight, locallyFinite_of_finite _,
      fun η => by simpa [finsum_eq_sum_of_fintype] using hα η⟩
  · letI : CompactSpace (StackPoints X.X) :=
      ((finite_type_atlas_criterion X hX.1.isAlgebraicStack).2
        inferInstance inferInstance).1 hX.2.2 |>.2
    change RatEquiv X.X k ≤ (relations.restrictScalars ℤ).toAddSubgroup.comap
      (TensorProduct.mk ℤ ℚ (cyclesOfDimension X.X k) 1).toAddMonoidHom
    apply (AddSubgroup.closure_le _).2
    rintro α ⟨ι, ξ, f, hheight, hlf, hα⟩
    letI : Fintype ι := hlf.fintypeOfCompact fun _ => ⟨_, subset_closure (Set.mem_singleton _)⟩
    have hgen (i : ι) : ∃ β : cyclesOfDimension X.X k,
        (∀ η, (β : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints X.X)) ℤ) η =
          div X.X (ξ i) (f i) η) ∧ (1 : ℚ) ⊗ₜ[ℤ] β ∈ relations := by
      obtain ⟨W, U, t, hW, ht, hts, hξ⟩ :=
        (pointHeight_iff_substackDimension X hX (k + 1) (ξ i)).1 (hheight i)
      obtain ⟨ν⟩ := dmStackNormalization_exists K X W
      obtain ⟨a, ha⟩ := principalCycleNormalization X hX k e he hk W hW U t ht hts (ξ i) hξ
      let g := Units.map a.symm.toMonoidHom (f i)
      obtain ⟨β, hβ, _, hβeq⟩ := ha ν g
      have hfg : Units.map a.toMonoidHom g = f i := by
        ext
        simp [g]
      refine ⟨β, fun η => (hβ η).trans (congrArg (fun r => div X.X (ξ i) r η) hfg), ?_⟩
      rw [← hβeq]
      apply Submodule.mem_map.2
      refine ⟨_, ?_, rfl⟩
      rw [rationalEquivalenceSubspace_eq]
      exact Submodule.subset_span ⟨W, hW, ν, g, rfl⟩
    choose β hβ hβrel using hgen
    have hsum : α = ∑ i, β i := by
      apply Subtype.ext
      ext η
      simpa [finsum_eq_sum_of_fintype, hβ] using hα η
    change (1 : ℚ) ⊗ₜ[ℤ] α ∈ relations
    rw [hsum, TensorProduct.tmul_sum]
    exact Submodule.sum_mem _ fun i _ => hβrel i

end HodgeAtoms.Stack
