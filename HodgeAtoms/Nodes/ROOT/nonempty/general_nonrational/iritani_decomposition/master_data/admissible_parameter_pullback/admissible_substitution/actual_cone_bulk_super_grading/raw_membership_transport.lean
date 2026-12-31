module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading.cone_bulk_parity_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading.abstract_parity_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure

public section

open scoped DirectSum TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

private theorem abstractDegreewiseCompletionSuperGrading_of_eq
    {R : Type} [CommRing R]
    {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ u v (x : G u) (y : G v), (x : P) * (y : P) ∈ G (u + v)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (parity : ZMod 2 → Submodule R P)
    (π : ZMod 2 → (P →ₗ[R] P))
    (hπ_add : ∀ x : P, π 0 x + π 1 x = x)
    (hπ_idem : ∀ (p₁ p₂ : ZMod 2) (x : P), π p₁ (π p₂ x) = if p₁ = p₂ then π p₁ x else 0)
    (hπ_parity : ∀ (p : ZMod 2) (x : P), x ∈ parity p ↔ π p x = x)
    (hπ_G : ∀ (p : ZMod 2) (w : ℤ) (x : G w), π p (x : P) ∈ G w)
    (hπ_J : ∀ (p : ZMod 2) (n : ℕ) (x : P), x ∈ J n → π p x ∈ J n)
    (hparity_alg : ∀ r : R, algebraMap R P r ∈ parity 0)
    (hparity_mul : ∀ (p₁ p₂ : ZMod 2) (x y : P),
      x ∈ parity p₁ → y ∈ parity p₂ → x * y ∈ parity (p₁ + p₂))
    (hparity_comm : ∀ (p₁ p₂ : ZMod 2) (x y : P),
      x ∈ parity p₁ → y ∈ parity p₂ →
        x * y = if p₁ = 1 ∧ p₂ = 1 then -(y * x) else y * x)
    {A : Type} [Ring A] [Algebra R A]
    (B : AlgCat R) (hB : B = degreewiseBulkCoordinateCompletion q)
    (e : A ≃ₐ[R] B)
    (comp : B → ∀ u : ℤ, (q.quotientTower u).lim)
    (hcomp : ∀ (y : B) (u : ℤ), comp y u = degreewiseCompletionComponent q (hB ▸ y) u)
    (limIn : Submodule R P → B → Prop)
    (hlim : ∀ (S : Submodule R P) (y : B), limIn S y ↔ degreewiseLimitIn q S (hB ▸ y))
    (can : P → B)
    (hcan : ∀ (g : P), hB ▸ can g = degreewiseCompletionCanonicalMap q g) :
    ∃ (st : Σ (grading : ℤ × ZMod 2 → Submodule R A) (_ : GradedRing grading)
        (_ : @SupercommutativeAlgebra R _ A _ _ grading _)
        (𝒜 : ZMod 2 → Submodule R A) (_ : GradedAlgebra 𝒜),
        ℕ → Ideal A),
      (∀ n : ℕ, (st.2.2.2.2.2 n).IsTwoSided) ∧
      ((∀ (w : ℤ) (p : ZMod 2) (x : A), x ∈ st.1 (w, p) ↔
        (∀ u, u ≠ w → comp (e x) u = 0) ∧ limIn (parity p) (e x)) ∧
       (∀ (p : ZMod 2) (x : A), x ∈ st.2.2.2.1 p ↔ limIn (parity p) (e x)) ∧
       (∀ (n : ℕ) (x : A), x ∈ st.2.2.2.2.2 n ↔
        ∀ w, (q.quotientTower w).limπ n (comp (e x) w) = 0)) ∧
      (∀ (w : ℤ) (p : ZMod 2) (g : P), g ∈ G w → g ∈ parity p → ∀ (bk : A),
        e bk = can g → bk ∈ st.1 (w, p)) := by
  subst hB
  obtain ⟨st, h1, h2, h3, h4, h5⟩ :=
    abstractDegreewiseCompletionSuperGrading q parity π hπ_add hπ_idem hπ_parity hπ_G hπ_J
      hparity_alg hparity_mul hparity_comm e
  refine ⟨st, h1, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro w p x
    simpa only [hcomp, hlim] using h2 w p x
  · intro p x
    simpa only [hlim] using h3 p x
  · intro n x
    simpa only [hcomp] using h4 n x
  · intro w p g hg hp bk hbk
    exact h5 w p g hg hp bk ((congrArg id hbk).trans (hcan g))

private theorem qdata_comp_zero_iff
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg₁ alg₂ : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul₁ hmul₂ : ∀ u v (x : G u) (y : G v), (x : P) * (y : P) ∈ G (u + v)}
    (q₁ : QuotientComponentProductData G K J alg₁ hmul₁)
    (q₂ : QuotientComponentProductData G K J alg₂ hmul₂)
    (hq : HEq q₁ q₂)
    (B : AlgCat R)
    (hB₁ : B = degreewiseBulkCoordinateCompletion q₁)
    (hB₂ : B = degreewiseBulkCoordinateCompletion q₂)
    (comp₁ : B → ∀ u : ℤ, (q₁.quotientTower u).lim)
    (hcomp₁ : ∀ (y : B) (u : ℤ), comp₁ y u = degreewiseCompletionComponent q₁ (hB₁ ▸ y) u)
    (comp₂ : B → ∀ u : ℤ, (q₂.quotientTower u).lim)
    (hcomp₂ : ∀ (y : B) (u : ℤ), comp₂ y u = degreewiseCompletionComponent q₂ (hB₂ ▸ y) u)
    (y : B) (u : ℤ) :
    comp₁ y u = 0 ↔ comp₂ y u = 0 := by
  have h1 : alg₁ = alg₂ := rfl
  have h2 : hmul₁ = hmul₂ := rfl
  subst h1 h2
  cases eq_of_heq hq
  subst hB₁
  rw [hcomp₁, hcomp₂]

private theorem qdata_limπ_zero_iff
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg₁ alg₂ : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul₁ hmul₂ : ∀ u v (x : G u) (y : G v), (x : P) * (y : P) ∈ G (u + v)}
    (q₁ : QuotientComponentProductData G K J alg₁ hmul₁)
    (q₂ : QuotientComponentProductData G K J alg₂ hmul₂)
    (hq : HEq q₁ q₂)
    (B : AlgCat R)
    (hB₁ : B = degreewiseBulkCoordinateCompletion q₁)
    (hB₂ : B = degreewiseBulkCoordinateCompletion q₂)
    (comp₁ : B → ∀ u : ℤ, (q₁.quotientTower u).lim)
    (hcomp₁ : ∀ (y : B) (u : ℤ), comp₁ y u = degreewiseCompletionComponent q₁ (hB₁ ▸ y) u)
    (comp₂ : B → ∀ u : ℤ, (q₂.quotientTower u).lim)
    (hcomp₂ : ∀ (y : B) (u : ℤ), comp₂ y u = degreewiseCompletionComponent q₂ (hB₂ ▸ y) u)
    (y : B) (w : ℤ) (n : ℕ) :
    (q₁.quotientTower w).limπ n (comp₁ y w) = 0 ↔
      (q₂.quotientTower w).limπ n (comp₂ y w) = 0 := by
  have h1 : alg₁ = alg₂ := rfl
  have h2 : hmul₁ = hmul₂ := rfl
  subst h1 h2
  cases eq_of_heq hq
  subst hB₁
  rw [hcomp₁, hcomp₂]

/-- The raw tensor parity projections give the actual gradings and two-sided level ideals,
and the canonical map preserves bidegrees of homogeneous raw elements. -/
@[blueprint "actual_cone_bulk_raw_membership_transport"]
theorem actualConeBulkStructure_existsOfParity
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (split : type_of% ((coneBulkCompletion_parity_split data).1)) :
    ∃ (st : Σ (grading : ℤ × ZMod 2 → Submodule R A) (_ : GradedRing grading)
        (_ : @SupercommutativeAlgebra R _ A _ _ grading _)
        (𝒜 : ZMod 2 → Submodule R A) (_ : GradedAlgebra 𝒜),
        ℕ → Ideal A),
      (∀ n : ℕ, (st.2.2.2.2.2 n).IsTwoSided) ∧
      IsActualConeBulkStructure data e st.1 st.2.2.2.1 st.2.2.2.2.2 ∧
      let parity (p : ZMod 2) :=
        (coneBulkPureTensorSpan R S M d ⊤
          ((⨆ w : ℤ, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p)).map
            (bulkSuperParityEquiv R d).toLinearMap)).comap
          (TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
            (bulkSuperParityEquiv R d)).toLinearMap
      ∀ (w : ℤ) (p : ZMod 2) g, g ∈ data.grading w → g ∈ parity p →
        ∀ bk : A, e bk = degreewiseCompletionCanonicalMap data.quotData g →
          bk ∈ st.1 (w, p) := by
  let parity (p : ZMod 2) :=
    (coneBulkPureTensorSpan R S M d ⊤
      ((⨆ w : ℤ, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p)).map
        (bulkSuperParityEquiv R d).toLinearMap)).comap
      (TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
        (bulkSuperParityEquiv R d)).toLinearMap
  obtain ⟨π, hAdd, hIdem, hMem, hDegree, hIdeal, hScalar, hMul, hComm⟩ := split
  obtain ⟨st, hTwoSided, hAct, hRaw⟩ :=
    abstractDegreewiseCompletionSuperGrading_of_eq data.quotData parity π
      hAdd hIdem hMem hDegree hIdeal hScalar hMul hComm
      (coneBulkCompletedAlgebra data) rfl e
      (fun y u => degreewiseCompletionComponent data.quotData y u) (fun _ _ => rfl)
      (fun S y => degreewiseLimitIn data.quotData S y) (fun _ _ => Iff.rfl)
      (fun g => degreewiseCompletionCanonicalMap data.quotData g) (fun _ => rfl)
  refine ⟨st, hTwoSided, ?_, hRaw⟩
  apply (isActualConeBulkStructure_iff data e st.1 st.2.2.2.1 st.2.2.2.2.2).2
  refine ⟨?_, hAct.2.1, ?_⟩
  · intro w p x
    refine (hAct.1 w p x).trans (and_congr ?_ Iff.rfl)
    refine forall_congr' fun u => imp_congr_right fun _ => ?_
    refine qdata_comp_zero_iff data.quotData _ ?_ (coneBulkCompletedAlgebra data) rfl ?_
      (fun y u => degreewiseCompletionComponent data.quotData y u) (fun _ _ => rfl)
      _ ?_ (e x) u
    · exact HEq.rfl
    · rfl
    · exact fun _ _ => rfl
  · intro n x
    refine (hAct.2.2 n x).trans (forall_congr' fun w => ?_)
    refine qdata_limπ_zero_iff data.quotData _ ?_ (coneBulkCompletedAlgebra data) rfl ?_
      (fun y u => degreewiseCompletionComponent data.quotData y u) (fun _ _ => rfl)
      _ ?_ (e x) w n
    · exact HEq.rfl
    · rfl
    · exact fun _ _ => rfl

end HodgeAtoms.BlowupCoefficientRings
