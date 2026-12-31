module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coordinate_series.surviving_bulk_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coordinate_series.surviving_bulk_coefficient_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coordinate_series.surviving_bulk_coefficient_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.origin_jets.ops_core_odd

public section

open CategoryTheory
open scoped Classical

namespace HodgeAtoms

open BlowupCoefficientRings

/-- Transport of a substitution-free coefficient identity along an identification
`X = AlgCat.of ℂ T` of complex algebras with topologies and coordinates. -/
theorem surviving_bulk_coefficient_transport_free
    {S : Type} [CommRing S] [Algebra ℂ S]
    {X : AlgCat ℂ} {T : Type} [Ring T] [Algebra ℂ T]
    [τX : TopologicalSpace X] [τT : TopologicalSpace T]
    (h : X = AlgCat.of ℂ T) (hτ : HEq τT τX)
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z0 a0 : X} {Q0 : C → X} {b0 : {k : ℕ // 0 < k} → X}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (hz : HEq z z0) (ha : HEq a a0) (hQ : HEq Q Q0) (hb : HEq b b0)
    (k : {k : ℕ // 0 < k})
    (opsT : @LaurentConeBulkOperators T _ _ τT C _ d z a Q b)
    (coeffX : X →ₗ[ℂ] S) (restrX : X →ₗ[ℂ] S)
    (hcore : ∀ (opsX : @LaurentConeBulkOperators X _ _ τX C _ d z0 a0 Q0 b0)
        (y0 : X), coeffX y0 = restrX (opsX.bulkDerivative k y0))
    (y : T) :
    restrX ((eqToIso h.symm).toAlgEquiv (opsT.bulkDerivative k y)) =
      coeffX ((eqToIso h.symm).toAlgEquiv y) := by
  subst h
  cases eq_of_heq hτ
  cases eq_of_heq hz
  cases eq_of_heq ha
  cases eq_of_heq hQ
  cases eq_of_heq hb
  exact (hcore opsT y).symm

set_option cleanup.letToHave false in
/-- The zero restriction of the `k`-th bulk derivative of a completed element equals its
cone-bulk coefficient at curve class zero and the single bulk monomial of index `k`, for
both parities: the even monomial `b_k` when `d k` is even, and the odd singleton `b_k`
when `d k` is odd. -/
theorem coneBulkZeroRestriction_bulkDerivative_eq_coefficient
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    {C : Type} [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (hwt_pos : ∀ q : C, q ≠ 0 → 0 < wt q)
    {d : {k : ℕ // 0 < k} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 C inferInstance degC wt d)
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data
      (AlgCat.of ℂ T) inferInstance z a Q b)
    (e : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      T ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    (he : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      ∀ x : T, e x = (eqToIso hcoords.1.symm).toAlgEquiv x)
    (k : {k : ℕ // 0 < k}) (y : T) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    coneBulkZeroRestriction data (e (ops.bulkDerivative k y)) =
      coneBulkCoefficient data 0
        (if h : Even (d k) then (Finsupp.single ⟨k, h⟩ 1, ∅)
         else (0, {⟨k, Nat.not_even_iff_odd.mp h⟩})) (e y) := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  by_cases hk : Even (d k)
  · rw [dif_pos hk]
    have hσ : IsBulkFreeSubstitution ops (AlgHom.id ℂ T) b := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact continuous_id
        · simp
        · simp
        · intro c
          simp
        · intro l
          simp
      · intro x hx
        simp
    have hcomm : ∀ x, ops.bulkDerivative k (AlgHom.id ℂ T x) =
        AlgHom.id ℂ T (ops.bulkDerivative k x) := fun x => by simp
    have h := surviving_bulk_coefficient degA hdegA laur degC wt hwt_pos data ops hcoords
      e he k hk (AlgHom.id ℂ T) (b' := b) hσ (fun l => Or.inr rfl) hcomm y
    simpa using h.symm
  · rw [dif_neg hk]
    have hodd : Odd (d k) := Nat.not_even_iff_odd.mp hk
    letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
      degreewiseCompletionTopology data.quotData
    have hcoords' := hcoords
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcoords'
    let coeffX : degreewiseBulkCoordinateCompletion data.quotData →ₗ[ℂ] laur.1 :=
      coneBulkCoefficient data 0 (0, {⟨k, hodd⟩})
    let restrX : degreewiseBulkCoordinateCompletion data.quotData →ₗ[ℂ] laur.1 :=
      coneBulkZeroRestriction data
    have hcoreX : ∀ (opsX : @LaurentConeBulkOperators
        (degreewiseBulkCoordinateCompletion data.quotData) _ _
        (degreewiseCompletionTopology data.quotData) C _ d
        (laurentConeBulkGenerators degA laur C degC wt d data).1
        (laurentConeBulkGenerators degA laur C degC wt d data).2.1
        (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1
        (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2)
        (y0 : degreewiseBulkCoordinateCompletion data.quotData),
        coeffX y0 = restrX (opsX.bulkDerivative k y0) := by
      intro opsX y0
      exact surviving_bulk_coefficient_core_odd degA hdegA laur degC wt hwt_pos data
        k hodd opsX y0
    rw [he (ops.bulkDerivative k y), he y]
    exact surviving_bulk_coefficient_transport_free
      (S := laur.1) (X := (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ))
      (T := T)
      (τX := degreewiseCompletionTopology data.quotData) (τT := inferInstance)
      h1 h2 h3 h4 h5 h6 k ops coeffX restrX hcoreX y

end HodgeAtoms
