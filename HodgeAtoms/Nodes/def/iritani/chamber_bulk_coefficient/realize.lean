module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.bulk_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.coefficient_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.parity_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.cone_bulk_degree
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».bulk_monomial_parity

public section

namespace HodgeAtoms.BlowupCoefficientRings

open scoped Classical DirectSum
open CountableSuperPolynomialAlgebra

local notation "Pos" => {a : ℕ // 0 < a}

/-- Realize a homogeneous scalar family in the chamber completion, allowing infinitely
many bulk labels and restoring the sign for the original order on the labels. -/
theorem chamberBulk_realize {C J : Type} [AddCommMonoid C] [LinearOrder J]
    {deg : C →+ ℤ} {wt : C →+ ℝ} (e : J ≃ Pos) (d : J → ℕ)
    (data : ConeBulkCompletionData ℂ ℂ (TauCeti.trivialGrading ℂ ℂ) C deg wt (d ∘ e.symm))
    (hsub : ∀ B : ℝ, {l | wt l < B}.Finite) (heven : ∀ l, Even (deg l))
    {grading : ℤ × ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data)}
    {parity : ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data)}
    {F : ℕ → Ideal (coneBulkCompletedAlgebra data)}
    (hS : IsActualConeBulkStructure data AlgEquiv.refl grading parity F)
    (w : ℤ) (c : C → (J →₀ ℕ) → ℂ)
    (hodd : ∀ l m, (∃ a, Odd (d a) ∧ 1 < m a) → c l m = 0)
    (hdeg : ∀ l m, c l m ≠ 0 →
      deg l + m.sum (fun j n => (n : ℤ) * (2 - (d j : ℤ))) = w) :
    ∃ x ∈ grading (w, (w : ZMod 2)), ∀ l m, chamberBulkCoefficient e d data x l m = c l m := by
  let D := d ∘ e.symm
  let I := ({a : Pos // Even (D a)} →₀ ℕ) × Finset {a : Pos // Odd (D a)}
  let sign (m : J →₀ ℕ) : ℂ :=
    bulkKoszulSign (fun a => (D a : ℤ)) (e ∘ (m.toMultiset.sort (· ≤ ·)).get)
  choose decode good encode using bulkIndexEmbedSurjective e D
  let v (l : C) (ν : I) := sign (decode ν) * c l (decode ν)
  have hv (l : C) (ν : I) (hn : v l ν ≠ 0) :
      deg l + (monomialBidegree D ν).1 = w := by
    have hc : c l (decode ν) ≠ 0 := fun h => hn (by simp only [v, h, mul_zero])
    have hb := bulkIndexEmbedMonomialBidegree e D (good ν)
    rw [encode ν] at hb
    rw [hb]
    simpa only [D, Function.comp_apply, Equiv.symm_apply_apply] using hdeg l (decode ν) hc
  obtain ⟨y, hy⟩ := exists_coneBulkCoefficient data hsub w v (by
    intro l ν
    apply (TauCeti.mem_trivialGrading_iff ℂ ℂ).mpr
    by_cases h : v l ν = 0
    · exact Or.inr h
    · left
      have hh := hv l ν h
      change w - deg l - (monomialBidegree D ν).1 = 0
      omega)
  -- The actual membership tests determine the grading, hence its internal decomposition.
  have hs := (isActualConeBulkStructure_iff data AlgEquiv.refl grading parity F).mp hS
  obtain ⟨st, _, hst, _⟩ := actualConeBulkSuperGrading_exists data AlgEquiv.refl
  let : GradedRing grading := by
    have ht' := (isActualConeBulkStructure_iff data AlgEquiv.refl _ _ _).mp hst
    have heq : grading = st.1 := by
      funext i
      exact Submodule.ext fun x => (hs.1 i.1 i.2 x).trans (ht'.1 i.1 i.2 x).symm
    rw [heq]
    exact st.2.1
  let part (i : ℤ × ZMod 2) : coneBulkCompletedAlgebra data :=
    (DirectSum.decompose grading y i : grading i).val
  let idx (l : C) (ν : I) : ℤ × ZMod 2 :=
    (deg l + (monomialBidegree D ν).1, (ν.2.card : ZMod 2))
  have detect (l : C) (ν : I) (i : ℤ × ZMod 2)
      (hn : coneBulkCoefficient data l ν (part i) ≠ 0) : i = idx l ν := by
    have hi : part i ∈ grading (i.1, i.2) := (DirectSum.decompose grading y i).property
    obtain ⟨hz, hp⟩ := (hs.1 i.1 i.2 _).mp hi
    apply Prod.ext
    · have h := coneBulkCoefficient_mem_of_degree data i.1 (part i) hz l ν
      have h0 := ((TauCeti.mem_trivialGrading_iff ℂ ℂ).mp h).resolve_right hn
      change i.1 - deg l - (monomialBidegree D ν).1 = 0 at h0
      change i.1 = deg l + (monomialBidegree D ν).1
      omega
    · exact Eq.symm (of_not_not fun h => hn (coneBulkCoefficient_eq_zero_of_mem_parity
        data AlgEquiv.refl grading parity F hS ((hs.2.1 i.2 _).mpr hp) l ν h))
  let t : ℤ × ZMod 2 := (w, (w : ZMod 2))
  have hpart (l : C) (ν : I) : coneBulkCoefficient data l ν (part t) = v l ν := by
    by_cases ht : t = idx l ν
    · have hsum := DirectSum.sum_support_decompose grading y
      rw [← hy l ν]
      conv_rhs => rw [← hsum, map_sum]
      symm
      refine Finset.sum_eq_single t (fun i _ hi => ?_) ?_
      · exact of_not_not fun hn => hi ((detect l ν i hn).trans ht.symm)
      · intro h
        rw [DFinsupp.notMem_support_iff.mp h]
        exact map_zero _
    · have hzero : v l ν = 0 := by
        by_contra hn
        have hw := hv l ν hn
        apply ht
        refine Prod.ext hw.symm ?_
        change (w : ZMod 2) = (ν.2.card : ZMod 2)
        rw [← hw, Int.cast_add, (heven l).intCast_zmod_two, zero_add,
          monomialBidegree_parity D ν]
        exact congrArg Prod.snd (monomialBidegree_def D ν)
      rw [hzero]
      exact of_not_not fun hn => ht (detect l ν t hn)
  refine ⟨part t, (DirectSum.decompose grading y t).property, fun l m => ?_⟩
  rw [chamberBulkCoefficient_def]
  split_ifs with hm
  · exact (hodd l m hm).symm
  have hg : ∀ j, Odd (D (e j)) → m j ≤ 1 := by
    intro j hj
    exact le_of_not_gt fun h => hm ⟨j, by simpa [D] using hj, h⟩
  let ν := embedBulkIndex D e.toEmbedding m
  have hd : decode ν = m := bulkIndexEmbedInjectiveOnGood e D (good ν) hg (encode ν)
  have he : Finsupp.domCongr e m = Finsupp.mapDomain e.toEmbedding m :=
    Finsupp.equivMapDomain_eq_mapDomain e m
  rw [he, ← embedBulkIndex_eq]
  change sign m * coneBulkCoefficient data l ν (part t) = c l m
  have hsign : sign m * sign m = 1 := by
    unfold sign
    exact_mod_cast bulkKoszulSignEnumSortMulSelf e D m
  rw [hpart, show v l ν = sign m * c l m by unfold v; rw [hd], ← mul_assoc, hsign, one_mul]

end HodgeAtoms.BlowupCoefficientRings
