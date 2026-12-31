module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.matrix_entry

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.assembly_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api

public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.signed_ratio
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.cone_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.parity_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.slice_parity
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.unique_output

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

/-- Transport the entry formula across equality of the two packaged curve monoids. -/
theorem kirwanMatrixEntry_package
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA) {L : Type} [AddCommGroup L]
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
    (∀ i, v i ∈ finiteConeBulkCompletion data₂ (Finset.univ.map τ)) →
    let R := coneBulkCompletedAlgebra data₁
    let B := Pi.basisFun R K
    let L := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let cf (x : R) β ν z k := laur.presentation.coefficient z k (coneBulkCoefficient data₁ β ν x)
    let represents (x : R) (F : L) (i : K) : Prop :=
      ∃ (r : ℕ) (c : Q → (J →₀ ℕ) → ℤ → ℕ → ℂ), (r : ZMod 2) = p i ∧
        (∀ (β : Q) (β₁ : Q₁), β₁.val = β.val → ∀ (ν : Idx[d]) z k, cf x β₁ ν z k =
          bulkKoszulSign w (ν.2.sort.map fun n => enum n.val).get •
            c β (ν.1.sum (fun n k => Finsupp.single (enum n.val) k) +
              ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1) k z) ∧
        ∀ β n k z, (((F.coeff β).coeff n).coeff k).coeff z =
          if 0 ≤ z then (-1 : ℂ) ^ (oddDegree p n * r) *
            finiteSliceRestrictionCoefficient p coords (fun m => c β m k z.toNat) n else 0
    ∀ (Ψ : (K → R) ≃ₗ[R] (K → R)) (a φ : K → K → R)
      (A Φ W : Matrix K K L), (∀ j, Ψ (a j) = φ j) →
      (∀ j i β ν z k, cf (a j i) β ν z k ≠ 0 ∨ cf (φ j i) β ν z k ≠ 0 ∨
        cf (Ψ (B j) i) β ν z k ≠ 0 → (ν.2.card : ZMod 2) = p j + p i) →
      (∀ i j, represents (a j i) (A i j) i) → (∀ i j, represents (φ j i) (Φ i j) i) →
      IsUnit A → (∀ i j, IsLoopBulkSubstitution p e u ((Φ * Ring.inverse A) i j) (W i j)) →
      ∀ i j (β : Q) (β₂ : Q₂), β₂.val = β.val → ∀ n (z : ℕ) k, (∀ l, Odd (dτ (τ l)) → n l ≤ 1) →
        laur.presentation.coefficient z k (coneBulkCoefficient data₂ β₂ Mon[dτ,τ,n] (σ (Ψ (B j) i))) =
          (-1 : ℂ) ^ (oddDegree p n * (p i).val) *
            ((((W i j).coeff β).coeff n).coeff k).coeff (z : ℤ) := by
  subst h₁
  subst h₂
  intro v σ hv hσs hσQ hσb htr hvfin R B L cf represents Ψ a φ A Φ W hact hsupport hA hΦ hunit hW
  intro i j β β' hβ n z k hn
  obtain rfl := Subtype.ext hβ
  refine kirwanMatrixEntry_coeff degA hdegA laur _ deg₁ deg₂ wt₁ wt₂ d dτ data₁ data₂ e hpos hfin
    p τ hτ hp enum w hw coords hcoords hj u hu hpar v σ (fun i β => hv i β β rfl) hσs
    (fun β => hσQ β β rfl) hσb htr hvfin Ψ a φ A Φ W hact hsupport ?_ ?_ hunit hW i j β' n z k hn
  · intro i j
    obtain ⟨r,c,hr,hc,hF⟩ := hA i j
    exact ⟨r,c,hr,fun β => hc β β rfl,hF⟩
  · intro i j
    obtain ⟨r,c,hr,hc,hF⟩ := hΦ i j
    exact ⟨r,c,hr,fun β => hc β β rfl,hF⟩

end HodgeAtoms
