module

public meta import HodgeAtoms.Blueprint.Attr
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

/-- The substitution map of the finite slice, read on coefficients, over any completed ring of
Laurent scalars. -/
theorem coneBulkSubstitution_restriction_coefficient_laurent
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (M : Type) [AddCommMonoid M] (degM degMτ : M →+ ℤ) (wt wtτ : M →+ ℝ)
    (d dτ : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 M inferInstance degM wt d)
    (dataτ : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 M inferInstance degMτ wtτ dτ)
    (e : M →+ ℝ) (hpos : ∀ β, β ≠ 0 → 0 < e β) (hfin : ∀ c : ℝ, {β | e β < c}.Finite)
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
    ∀ (v : K → coneBulkCompletedAlgebra dataτ)
    (σ : coneBulkCompletedAlgebra data →ₐ[ℂ] coneBulkCompletedAlgebra dataτ),
    (∀ i β n z k, OddSquarefree p n →
      laur.2.2.2.2.1.2.2 z k (coneBulkCoefficient dataτ β Mon[dτ,τ,n] (v i)) =
      if z = 0 then (((u i).coeff β).coeff n).coeff k else 0) →
    (∀ s, σ (laurentConeBulkScalar degA laur M degM wt d data s) =
      laurentConeBulkScalar degA laur M degMτ wtτ dτ dataτ s) →
    (∀ β, σ ((laurentConeBulkGenerators degA laur M degM wt d data).2.2.1 β) =
      (laurentConeBulkGenerators degA laur M degMτ wtτ dτ dataτ).2.2.1 β) →
    (∀ a, σ ((laurentConeBulkGenerators degA laur M degM wt d data).2.2.2 a) =
      ∑ i, coords i (enum a) • v i) →
    (∀ n, ∃ m, ∀ x, ConeBulkTruncationZero data m x → ConeBulkTruncationZero dataτ n (σ x)) →
    ∀ (x : coneBulkCompletedAlgebra data) (F G : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (c : M → (J →₀ ℕ) → ℤ → ℕ → ℂ),
    (∀ β (ν : Idx[d]) z k, laur.2.2.2.2.1.2.2 z k (coneBulkCoefficient data β ν x) =
      bulkKoszulSign w (ν.2.sort.map fun n => enum n.val).get •
        c β (ν.1.sum (fun n k => Finsupp.single (enum n.val) k) +
          ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1) k z) →
    (∀ β n k z, (((F.coeff β).coeff n).coeff k).coeff z =
      if 0 ≤ z then finiteSliceRestrictionCoefficient p coords (fun m => c β m k z.toNat) n else 0) →
    IsLoopBulkSubstitution p e u F G → ∀ (β : M) (n : K →₀ ℕ) (z : ℕ) (k : ℤ),
    OddSquarefree p n →
    laur.2.2.2.2.1.2.2 z k (coneBulkCoefficient dataτ β Mon[dτ,τ,n] (σ x)) =
      (((G.coeff β).coeff n).coeff k).coeff (z : ℤ) := by
  let := laur.2.1
  let := laur.2.2.1
  obtain ⟨j, hj⟩ := hj
  intro v σ hv hσs hσQ hσb htr x F G c hc hF hG β n z k hn
  refine coneBulkSubstitution_restriction_coefficient_values data dataτ e hpos hfin p τ hτ hp
    enum w hw coords hcoords (fun z k s => laur.2.2.2.2.1.2.2 z k s) j hj u hu hpar v σ hv ?_ ?_ ?_
    htr x F G c hc hF hG β n z k hn
  · intro s
    exact ((congrArg σ (laurentConeBulkScalar_apply degA laur M degM wt d data s)).symm.trans
      (hσs s)).trans (laurentConeBulkScalar_apply degA laur M degMτ wtτ dτ dataτ s)
  · intro β
    exact ((congrArg σ (laurentConeBulkGenerators_curve degA laur M degM wt d data β)).symm.trans
      (hσQ β)).trans (laurentConeBulkGenerators_curve degA laur M degMτ wtτ dτ dataτ β)
  · intro a
    exact (congrArg σ (laurentConeBulkGenerators_bulk degA laur M degM wt d data a)).symm.trans
      (hσb a)

end HodgeAtoms
