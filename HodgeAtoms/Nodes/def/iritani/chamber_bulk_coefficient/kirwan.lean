module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.energy_completion_and_character_derivation.character_derivation_public.finiteDegreeSubalgebra
public import TauCeti.RingTheory.NovikovSeries.Topology
public import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.energy_completion_and_character_derivation.character_derivation_public.finiteDegreeSubalgebra.support.api
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.convolution
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.novikov
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.cone_embedding_novikov_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.weight_energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import Mathlib.Tactic

public noncomputable section
open scoped Classical
open Filter Topology
namespace HodgeAtoms.BlowupCoefficientRings
variable {M J : Type} [AddCommMonoid M] [LinearOrder J] {deg : M →+ ℤ} {wt : M →+ ℝ}
    (e : J ≃ {a : ℕ // 0 < a}) (d : J → ℕ)
    (data : ConeBulkCompletionData ℂ ℂ (TauCeti.trivialGrading ℂ ℂ) M deg wt (d ∘ e.symm))
local notation "D" => (d ∘ e.symm)
local notation "Idx" => (({a // Even (D a)} →₀ ℕ) × Finset {a // Odd (D a)})
local notation "E" => (fun ν : Idx => (Finsupp.sum (Prod.fst ν) (fun n k => Finsupp.single (e.symm (Subtype.val n)) k) +
  ∑ n ∈ Prod.snd ν, Finsupp.single (e.symm (Subtype.val n)) 1 : J →₀ ℕ))

theorem chamberBulkCoefficient_ext (x y : coneBulkCompletedAlgebra data)
    (h : ∀ c m, chamberBulkCoefficient e d data x c m = chamberBulkCoefficient e d data y c m) :
    x = y := by
  apply sub_eq_zero.mp
  refine coneBulkCoefficient_separation data (x-y) fun c ν => ?_
  have hh := h c (E ν)
  rw [chamberBulkCoefficient_enumerated, chamberBulkCoefficient_enumerated] at hh
  rw [map_sub, sub_eq_zero]
  refine mul_left_cancel₀ ?_ hh
  simp [bulkKoszulSign_pow_eq]

theorem chamberBulkCoefficient_of_curve (x : coneBulkCompletedAlgebra data)
    (a : M → ℂ) (hx : ∀ c (ν : Idx), coneBulkCoefficient data c ν x =
      if ν = (0,∅) then a c else 0) (c : M) (m : J →₀ ℕ) :
    chamberBulkCoefficient e d data x c m = if m = 0 then a c else 0 := by
  by_cases h : ∃ j, Odd (d j) ∧ 1 < m j
  · have hm : m ≠ 0 := by
      rintro rfl
      obtain ⟨j,_,hj⟩ := h
      simp at hj
    rw [chamberBulkCoefficient_def, ite_eq_left h, ite_eq_right hm]
  have hmem : m ∈ Set.range E := by
    rw [mem_range_enumerationExponent_iff]
    exact fun n hn => le_of_not_gt fun hgt => h ⟨e.symm n,hn,hgt⟩
  obtain ⟨ν,rfl⟩ := hmem
  rw [chamberBulkCoefficient_enumerated, hx]
  have hz : E (0,∅) = 0 := by simp
  by_cases hn : ν = (0,∅)
  · subst ν
    rw [hz]
    simp [bulkKoszulSign_pow_eq]
  · have hne : E ν ≠ 0 := fun h0 => hn (enumerationExponent_injective D e.symm (h0.trans hz.symm))
    rw [ite_eq_right hn, mul_zero, ite_eq_right hne]

theorem exists_chamberNovikovMap
    (hpos : ∀ c, c ≠ 0 → 0 < wt c) (hfin : ∀ B : ℝ, {c | wt c < B}.Finite)
    [TopologicalSpace (coneBulkCompletedAlgebra data)] [ContinuousAdd (coneBulkCompletedAlgebra data)]
    {G : ℤ × ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data)}
    {P : ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data)}
    {F : ℕ → Ideal (coneBulkCompletedAlgebra data)}
    (hG : IsActualConeBulkStructure data AlgEquiv.refl G P F)
    (hF : ∀ U ∈ 𝓝 (0 : coneBulkCompletedAlgebra data), ∃ n, (F n : Set _) ⊆ U)
    {N : Type} [AddCommMonoid N] (g : N →+ ℤ) (energy : N →+ ℝ)
    (j : N →+ M) (hj : Function.Injective j) (hd : ∀ a, deg (j a) = g a)
    (t : ℝ) (ht : 0 < t) (hb : ∀ a, t * energy a ≤ wt (j a)) :
    ∃! κ : ESeries.finiteDegreeSubalgebra (R := ℂ) g energy →ₐ[ℂ] coneBulkCompletedAlgebra data,
      Continuous κ ∧ (∀ w (r : ESeries.finiteDegreeSubalgebra (R := ℂ) g energy), (∀ a, r.val.coeff a ≠ 0 → g a = w) → κ r ∈ G (w,0)) ∧
      ∀ r c m, chamberBulkCoefficient e d data (κ r) c m =
        if m = 0 then ∑ᶠ a, if j a = c then r.val.coeff a else 0 else 0 := by
  let := (nonempty_hasAntidiagonal_of_weight wt hpos hfin).some
  obtain ⟨ψ,hψ,hon,hoff,hgr⟩ := coneEmbeddingNovikovMap (R := ℂ) g deg j hj hd energy wt t ht hb
  obtain ⟨ι,hι,hg,hc⟩ := exists_chamber_curve_map data hfin hG hF
    (ESeries.finiteDegreeSubalgebra (R := ℂ) deg wt) (ESeries.finiteDegreeSubalgebra_support deg wt)
  have he : ∀ (r : ESeries.finiteDegreeSubalgebra (R := ℂ) g energy) c,
      (ψ r).val.coeff c = ∑ᶠ a, if j a = c then r.val.coeff a else 0 := by
    intro r c
    by_cases hr : c ∈ Set.range j
    · obtain ⟨a,rfl⟩ := hr
      rw [hon, finsum_eq_single _ a, ite_eq_left rfl]
      exact fun b hne => ite_eq_right fun h => hne (hj h)
    · rw [hoff r c hr]
      have hn : ∀ a, j a ≠ c := fun a h => hr ⟨a,h⟩
      simp [hn]
  have hcoeff : ∀ r c m, chamberBulkCoefficient e d data ((ι.comp ψ) r) c m =
      if m = 0 then ∑ᶠ a, if j a = c then r.val.coeff a else 0 else 0 := by
    intro r c m
    rw [AlgHom.comp_apply, chamberBulkCoefficient_of_curve e d data (ι (ψ r))
      (ψ r).val.coeff (hc (ψ r)), he]
  refine ⟨ι.comp ψ, ⟨hι.comp hψ, fun w r hr => hg w (ψ r) (hgr w r hr), hcoeff⟩, ?_⟩
  intro κ hk
  exact AlgHom.ext fun r => chamberBulkCoefficient_ext e d data _ _
    fun c m => (hk.2.2 r c m).trans (hcoeff r c m).symm

end HodgeAtoms.BlowupCoefficientRings
