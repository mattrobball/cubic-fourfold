module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_completion_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_not_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_exists


public section

open CategoryTheory

open scoped TensorProduct DirectSum
open HodgeAtoms
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

local notation "Pos" => {n : ℕ // 0 < n}
local notation "Bulk[" d "]" => NatBulkSuperPolynomialAlgebra ℂ d

/-- In any actual Laurent presentation, a continuous lift of the polynomial
substitution agrees with the bulk-free substitution for the same matrix. -/
theorem bulkLinearLift_agrees
    {C : Type} [AddCommMonoid C] {d : Pos → ℕ} {L : ℕ}
    (j : Fin (L + 1) → Pos) (hj : Function.Injective j)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (degC : C →+ ℤ) (wt : C →+ ℝ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    {A : AlgCat.{0} ℂ} (hA : A = degreewiseBulkCoordinateCompletion data.quotData)
    {τ : TopologicalSpace A} {z a : A} {Q : C → A} {b : Pos → A}
    (hc : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b)
    {ops : @LaurentConeBulkOperators A _ _ τ C _ d z a Q b}
    {σ : A →ₐ[ℂ] A}
    (hσ : IsBulkFreeSubstitution ops σ (bulkLinearSubstitution b j M))
    {φ : Bulk[d] →ₐ[ℂ] Bulk[d]}
    (hφ : ∀ k, φ (natBulkGenerator ℂ d k) =
      bulkLinearSubstitution (natBulkGenerator ℂ d) j M k)
    {T : degreewiseBulkCoordinateCompletion data.quotData →ₐ[ℂ]
      degreewiseBulkCoordinateCompletion data.quotData}
    (hT : @Continuous _ _ (degreewiseCompletionTopology data.quotData)
      (degreewiseCompletionTopology data.quotData) T)
    (hcanon : letI : CommRing laur.1 := laur.2.1
              letI : Algebra ℂ laur.1 := laur.2.2.1
              ∀ p : (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] Bulk[d],
                T (degreewiseCompletionCanonicalMap data.quotData p) =
                  degreewiseCompletionCanonicalMap data.quotData
                    (Algebra.TensorProduct.map
                      (AlgHom.id ℂ (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C)) φ p))
    (x : A) :
    (eqToIso hA).toAlgEquiv (σ x) = T ((eqToIso hA).toAlgEquiv x) := by
  subst A
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  have ht : τ = degreewiseCompletionTopology data.quotData := eq_of_heq hc.2.1
  subst τ
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  letI : T2Space (degreewiseBulkCoordinateCompletion data.quotData) :=
    (degreewiseCompletionDenseRange data.quotData).1
  let G := laurentConeBulkGenerators degA laur C degC wt d data
  let s := laurentConeBulkScalar degA laur C degC wt d data
  have hs : ∀ f, σ (s f) = s f :=
    hσ.actualScalar_eq degA hdegA laur degC wt data s hc HEq.rfl
  have hz : z = G.1 := eq_of_heq hc.2.2.1
  have hQ : Q = G.2.2.1 := eq_of_heq hc.2.2.2.2.1
  have hb : b = G.2.2.2 := eq_of_heq hc.2.2.2.2.2
  have hfix : ∀ u : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C,
      T (degreewiseCompletionCanonicalMap data.quotData (u ⊗ₜ[ℂ] (1 : Bulk[d]))) =
        degreewiseCompletionCanonicalMap data.quotData (u ⊗ₜ[ℂ] (1 : Bulk[d])) := by
    intro u
    rw [hcanon, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  have hbulk : ∀ k, T (G.2.2.2 k) = bulkLinearSubstitution G.2.2.2 j M k := by
    intro k
    have hG := funext (laurentConeBulkGenerators_bulk degA laur C degC wt d data)
    dsimp only [G]
    rw [hG]
    rw [hcanon, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hφ]
    by_cases hk : ∃ γ, j γ = k
    · obtain ⟨γ, rfl⟩ := hk
      rw [bulkLinearSubstitution_apply_of_mem _ _ _ hj γ,
        bulkLinearSubstitution_apply_of_mem _ _ _ hj γ]
      simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul]
    · rw [bulkLinearSubstitution_apply_of_not_mem _ _ _ _ hk,
        bulkLinearSubstitution_apply_of_not_mem _ _ _ _ hk]
  have he : (fun u => σ u) = fun u => T u := by
    apply Continuous.ext_on (bulkFreeSubstitutionCanonicalAdjoinDense degA laur degC wt data)
      hσ.1.1 hT
    intro u hu
    induction hu using Algebra.adjoin_induction with
    | mem u hu =>
        rcases hu with ⟨f, rfl⟩ | hu | ⟨c, rfl⟩ | ⟨k, rfl⟩
        · refine (hs f).trans ?_
          change s f = T (s f)
          dsimp only [s]
          rw [laurentConeBulkScalar_apply]
          exact (hfix _).symm
        · obtain rfl : u = G.1 := hu
          have hz' : σ G.1 = G.1 := hz ▸ hσ.1.2.1
          refine hz'.trans ?_
          change G.1 = T G.1
          dsimp only [G]
          rw [(laurentConeBulkGenerators_z_a degA laur C degC wt d data).1]
          exact (hfix _).symm
        · have hq' : σ (G.2.2.1 c) = G.2.2.1 c := hQ ▸ hσ.1.2.2.2.1 c
          refine hq'.trans ?_
          change G.2.2.1 c = T (G.2.2.1 c)
          dsimp only [G]
          rw [laurentConeBulkGenerators_curve]
          exact (hfix _).symm
        · exact (show σ (G.2.2.2 k) = bulkLinearSubstitution G.2.2.2 j M k from
            hb ▸ hσ.1.2.2.2.2 k).trans (hbulk k).symm
    | algebraMap r => simp
    | add u v _ _ hu hv => simp only [map_add, hu, hv]
    | mul u v _ _ hu hv => simp only [map_mul, hu, hv]
  exact congrFun he x

end HodgeAtoms
