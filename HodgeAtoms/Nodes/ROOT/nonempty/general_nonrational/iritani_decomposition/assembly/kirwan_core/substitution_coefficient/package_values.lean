module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.laurent_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.assembly_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api

/-!
The substitution map of the finite slice, read on coefficients, over a completed ring of Laurent
scalars. The hypotheses on the substitution map are stated on the named generators.
-/

public noncomputable section

open scoped BigOperators TensorProduct DirectSum
open TauCeti

set_option quotPrecheck false

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "Idx[" d "]" =>
  (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
local notation "𝒮(" p "," e "," A ")" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "Mon[" d "," τ "," n "]" =>
  ((Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n),
    Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τ n).support) : Idx[d])

/-- The same formula for two completed rings over equal monoids of curve classes. -/
theorem coneBulkSubstitution_restriction_coefficient_package
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA) {L : Type} [AddCommGroup L]
    (Q : AddSubmonoid L) (d dτ : {a : ℕ // 0 < a} → ℕ)
    {Q₁ Q₂ : AddSubmonoid L} (h₁ : Q₁ = Q) (h₂ : Q₂ = Q) (deg₁ : Q₁ →+ ℤ) (wt₁ : Q₁ →+ ℝ)
    (deg₂ : Q₂ →+ ℤ) (wt₂ : Q₂ →+ ℝ)
    (data₁ : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 Q₁
      inferInstance deg₁ wt₁ d)
    (data₂ : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 Q₂
      inferInstance deg₂ wt₂ dτ)
    (e : Q →+ ℝ) (hpos : ∀ β, β ≠ 0 → 0 < e β) (hfin : ∀ c : ℝ, {β | e β < c}.Finite)
    {K J : Type} [Fintype K] [LinearOrder K] [LinearOrder J] (p : K → ZMod 2)
    (τ : K ↪ {a : ℕ // 0 < a}) (hτ : StrictMono τ) (hp : ∀ i, p i = (dτ (τ i) : ZMod 2))
    (enum : {a : ℕ // 0 < a} ≃ J) (w : J → ℤ) (hw : ∀ n, (w (enum n) : ZMod 2) = (d n : ZMod 2))
    (coords : K → J →₀ ℂ) (hcoords : ∀ i a, coords i a ≠ 0 → (w a : ZMod 2) = p i)
    (hj : letI := laur.2.1
      letI := laur.2.2.1
      ∃ j : laur.1 →ₐ[ℂ] LaurentSeries (LaurentPolynomial ℂ),
      ∀ s k (z : ℤ), ((j s).coeff k).coeff z =
        if 0 ≤ z then laur.2.2.2.2.1.2.2 z.toNat k s else 0)
    (u : K → 𝒮(p,e,LaurentSeries ℂ)) (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (hpar : ∀ i d m, ((u i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i) :
    letI := laur.2.1
    letI := laur.2.2.1
    ∀ (v : K → coneBulkCompletedAlgebra data₂)
    (σ : coneBulkCompletedAlgebra data₁ →ₐ[ℂ] coneBulkCompletedAlgebra data₂),
    (∀ i (β : Q) (β' : Q₂), β'.val = β.val → ∀ n z k, OddSquarefree p n →
      laur.2.2.2.2.1.2.2 z k (coneBulkCoefficient data₂ β' Mon[dτ,τ,n] (v i)) =
      if z = 0 then (((u i).coeff β).coeff n).coeff k else 0) →
    (∀ s, σ (laurentConeBulkScalar degA laur Q₁ deg₁ wt₁ d data₁ s) =
      laurentConeBulkScalar degA laur Q₂ deg₂ wt₂ dτ data₂ s) →
    (∀ (β : Q₁) (β' : Q₂), β.val = β'.val →
      σ ((laurentConeBulkGenerators degA laur Q₁ deg₁ wt₁ d data₁).2.2.1 β) =
        (laurentConeBulkGenerators degA laur Q₂ deg₂ wt₂ dτ data₂).2.2.1 β') →
    (∀ a, σ ((laurentConeBulkGenerators degA laur Q₁ deg₁ wt₁ d data₁).2.2.2 a) =
      ∑ i, coords i (enum a) • v i) →
    (∀ n, ∃ m, ∀ x, ConeBulkTruncationZero data₁ m x → ConeBulkTruncationZero data₂ n (σ x)) →
    ∀ (x : coneBulkCompletedAlgebra data₁) (F G : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (c : Q → (J →₀ ℕ) → ℤ → ℕ → ℂ),
    (∀ (β : Q) (β' : Q₁), β'.val = β.val → ∀ (ν : Idx[d]) z k,
      laur.2.2.2.2.1.2.2 z k (coneBulkCoefficient data₁ β' ν x) =
        bulkKoszulSign w (ν.2.sort.map fun n => enum n.val).get •
          c β (ν.1.sum (fun n k => Finsupp.single (enum n.val) k) +
            ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1) k z) →
    (∀ β n k z, (((F.coeff β).coeff n).coeff k).coeff z =
      if 0 ≤ z then finiteSliceRestrictionCoefficient p coords (fun m => c β m k z.toNat) n else 0) →
    IsLoopBulkSubstitution p e u F G → ∀ (β : Q) (β' : Q₂), β'.val = β.val →
    ∀ (n : K →₀ ℕ) (z : ℕ) (k : ℤ), OddSquarefree p n →
    laur.2.2.2.2.1.2.2 z k (coneBulkCoefficient data₂ β' Mon[dτ,τ,n] (σ x)) =
      (((G.coeff β).coeff n).coeff k).coeff (z : ℤ) := by
  subst h₁
  subst h₂
  intro v σ hv hσs hσQ hσb htr x F G c hc hF hG β β' hβ n z k hn
  obtain rfl := Subtype.ext hβ
  exact coneBulkSubstitution_restriction_coefficient_laurent degA laur _ deg₁ deg₂ wt₁ wt₂ d dτ data₁
    data₂ e hpos hfin p τ hτ hp enum w hw coords hcoords hj u hu hpar v σ
    (fun i β => hv i β β rfl) hσs (fun β => hσQ β β rfl) hσb htr x F G c (fun β => hc β β rfl) hF hG
    β' n z k hn

end HodgeAtoms
