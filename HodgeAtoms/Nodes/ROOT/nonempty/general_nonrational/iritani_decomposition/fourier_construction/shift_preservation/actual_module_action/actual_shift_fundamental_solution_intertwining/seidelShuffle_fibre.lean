module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.two_torus_end_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.finite_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component.api
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_factor_units
public import HodgeAtoms.Nodes.change.complexify_fixed_borel_coefficients
public import HodgeAtoms.Nodes.change.localized_fixed_borel_integral
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso

public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api

import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj TensorProduct Manifold ContDiff BigOperators

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 2))
local notation "Space(" V ")" => (Over.post AlgSpace.ofScheme).obj V
local notation "An(" V ")" => complexAlgebraicSpaceRealization.obj (Space(V))

local notation "LocH(" V ")" => (HomogeneousParameterLocalization ℂ) ⊗[ℚ] OrdinaryCohomologyRing (An(V)) ℚ

local notation "Index" => {a : ℕ // 0 < a}

local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "A" => HomogeneousParameterLocalization ℂ

attribute [local instance] Classical.propDecidable

set_option linter.style.haveILetI false
/-- For two fixed multisets, summing over all distinct total words and choices of positions giving those two contents, divided by the total length factorial, is the iterated sum over distinct words of the two multisets divided by their respective length factorials. -/
theorem seidelShuffle_fibre (a b : Multiset Index)
    (value : List Index → List Index → A) :
    let words (m : Multiset Index) := m.toList.permutations.toFinset
    let fac (m : Multiset Index) := ((m.toList.length.factorial : ℚ)⁻¹)
    fac (a + b) • (∑ w ∈ words (a + b), ∑ U : Finset (Fin w.length),
      let u := (U.sort (· ≤ ·)).map w.get
      let v := (Uᶜ.sort (· ≤ ·)).map w.get
      if (u : Multiset Index) = a ∧ (v : Multiset Index) = b then value u v else 0) =
      fac a • ∑ u ∈ words a, fac b • ∑ v ∈ words b, value u v := by
  classical
  intro words fac
  have seidelInterleave {n : ℕ} (p : List (Fin n)) (hp : p.Nodup)
      (t : List Index) (ht : t.length = p.length) :
      ∃ f : Fin n → Index, p.map f = t := by
    let g := fun i => t.get (Fin.cast ht.symm i)
    let c : Fin n → Index := fun _ => ⟨1, by decide⟩
    let f := Function.extend p.get g c
    have hf : f ∘ p.get = g :=
      funext ((List.nodup_iff_injective_get.mp hp).extend_apply g c)
    refine ⟨f, ?_⟩
    calc
      p.map f = (List.ofFn p.get).map f := by rw [List.ofFn_get]
      _ = List.ofFn g := by rw [List.map_ofFn, hf]
      _ = t := (List.ofFn_congr ht t.get).symm.trans (List.ofFn_get t)

  have seidelShufflePositions {n : ℕ} (U : Finset (Fin n)) :
      (U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).Perm (List.finRange n) := by
    apply Multiset.coe_eq_coe.mp
    have hu : U.val + Uᶜ.val = Finset.univ.val := by
      change (U.disjUnion Uᶜ disjoint_compl_right).val = _
      rw [Finset.disjUnion_eq_union, Finset.union_compl]
    rw [← Multiset.coe_add, Finset.sort_eq, Finset.sort_eq, hu]
    simpa [List.ofFn_id] using (Fin.univ_val_map (id : Fin n → Fin n))

  let N := a.card + b.card
  let pull (n : ℕ) (w : List Index) (i : Fin n) : Index :=
    if h : w.length = n then w.get (Fin.cast h.symm i) else ⟨1, by decide⟩
  let sub (n : ℕ) (w : List Index) (U : Finset (Fin n)) :=
    (U.sort (· ≤ ·)).map (pull n w)
  let term (n : ℕ) (w : List Index) (U : Finset (Fin n)) :=
    if (sub n w U : Multiset Index) = a ∧ (sub n w Uᶜ : Multiset Index) = b then
      value (sub n w U) (sub n w Uᶜ) else 0
  have mem (w : List Index) (m : Multiset Index) : w ∈ words m ↔ (w : Multiset Index) = m := by
    unfold words
    rw [List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe, Multiset.coe_toList]
  have len (w : List Index) (m : Multiset Index) (h : w ∈ words m) : w.length = m.card := by
    rw [← (mem w m).mp h, Multiset.coe_card]
  have total (w : List Index) (h : w ∈ words (a + b)) : w.length = N :=
    (len _ _ h).trans (Multiset.card_add _ _)
  have recov (w : List Index) (n : ℕ) (h : w.length = n) : List.ofFn (pull n w) = w := by
    subst n
    simp [pull]
  have back (f : Fin N → Index) : pull N (List.ofFn f) = f := by
    funext i
    simp [pull]
  let P := Finset.powersetCard a.card (Finset.univ : Finset (Fin N))
  have row (w : List Index) (h : w ∈ words (a + b)) :
      (∑ U : Finset (Fin w.length),
        let u := (U.sort (· ≤ ·)).map w.get
        let v := (Uᶜ.sort (· ≤ ·)).map w.get
        if (u : Multiset Index) = a ∧ (v : Multiset Index) = b then value u v else 0) =
        ∑ U ∈ P, term N w U := by
    trans ∑ U : Finset (Fin N), term N w U
    · have move (n : ℕ) (hn : w.length = n) :
          (∑ U : Finset (Fin w.length), term w.length w U) =
          ∑ U : Finset (Fin n), term n w U := by subst n; rfl
      rw [← move N (total w h)]
      have ep : pull w.length w = w.get := by funext i; simp [pull]
      simp only [term, sub, ep]
    · symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro U _ hn
      unfold term
      apply ite_eq_right
      intro hh
      apply hn
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        simpa [sub] using congrArg Multiset.card hh.1⟩
  let V := ∑ u ∈ words a, ∑ v ∈ words b, value u v
  have col (U : Finset (Fin N)) (h : U ∈ P) :
      (∑ w ∈ words (a + b), term N w U) = V := by
    let l := U.sort (· ≤ ·)
    let r := Uᶜ.sort (· ≤ ·)
    have perm : (l ++ r).Perm (List.finRange N) := seidelShufflePositions U
    have hl : l.length = a.card := by simp [l, (Finset.mem_powersetCard.mp h).2]
    let splitWord := fun w => (sub N w U, sub N w Uᶜ)
    unfold term V
    rw [← Finset.sum_filter, ← Finset.sum_product']
    refine Finset.sum_bij (fun w _ => splitWord w) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro w hw
      have hg := (Finset.mem_filter.mp hw).2
      exact Finset.mem_product.mpr ⟨(mem _ _).mpr hg.1, (mem _ _).mpr hg.2⟩
    · intro w hw z hz he
      have heq : (l ++ r).map (pull N w) = (l ++ r).map (pull N z) := by
        rw [List.map_append, List.map_append]
        exact congrArg (fun p : List Index × List Index => p.1 ++ p.2) he
      have eq : pull N w = pull N z :=
        funext fun i => List.map_inj_left.mp heq i (perm.mem_iff.mpr (List.mem_finRange i))
      exact (recov w N (total _ (Finset.mem_filter.mp hw).1)).symm.trans
        ((congrArg List.ofFn eq).trans (recov z N (total _ (Finset.mem_filter.mp hz).1)))
    · rintro ⟨u,v⟩ huv
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
      have hlen : (u ++ v).length = (l ++ r).length := by
        rw [List.length_append, len _ _ hu, len _ _ hv, perm.length_eq, List.length_finRange]
      obtain ⟨f,hf⟩ := seidelInterleave _ (perm.nodup_iff.mpr (List.nodup_finRange _)) _ hlen
      have hw := perm.map f
      rw [hf, ← List.ofFn_id, List.map_ofFn, Function.comp_id] at hw
      have hw' : List.ofFn f ∈ words (a + b) := by
        rw [mem, Multiset.coe_eq_coe.mpr hw.symm, ← Multiset.coe_add, (mem _ _).mp hu, (mem _ _).mp hv]
      rw [List.map_append] at hf
      have he : splitWord (List.ofFn f) = (u,v) := by
        dsimp only [splitWord, sub]
        rw [back]
        have e := List.append_inj hf (by rw [List.length_map, hl, len _ _ hu])
        exact Prod.ext e.1 e.2
      refine ⟨List.ofFn f, Finset.mem_filter.mpr ⟨hw', ?_⟩, he⟩
      change ((splitWord (List.ofFn f)).1 : Multiset Index) = a ∧
        ((splitWord (List.ofFn f)).2 : Multiset Index) = b
      rw [he]
      exact ⟨(mem _ _).mp hu, (mem _ _).mp hv⟩
  rw [Finset.sum_congr rfl row, Finset.sum_comm, Finset.sum_congr rfl col, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← Finset.smul_sum, smul_smul]
  suffices fac (a + b) * (P.card : ℚ) = fac a * fac b by rw [this]
  simp only [P, fac, Multiset.length_toList, Multiset.card_add, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, N]
  rw [Nat.cast_choose ℚ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  field_simp

end HodgeAtoms
