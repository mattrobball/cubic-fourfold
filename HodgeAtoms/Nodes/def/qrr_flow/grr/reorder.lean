module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.diagonal_pairing
public import HodgeAtoms.Nodes.«def».qrr_flow.koszul_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.correlator_perm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.change_coeff
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import Mathlib.Data.List.OfFn
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology
open scoped DirectSum
namespace HodgeAtoms
open QRR

theorem qrrFlowGRRReorder {X Z : TopCat.{0}} {n : ℕ} (S : Finset (Fin n))
    (f : Fin n → (Z ⟶ X)) (d : Fin n → ℕ) (a : Fin n → OrdinaryCohomologyRing X ℚ)
    (ha : ∀ i, a i ∈ DirectSum.summand ℚ
      (fun r => ↥(X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) (d i)) :
    externalCupProduct ℚ S.card (fun i => f (S.orderEmbOfFin rfl i))
      (fun i => a (S.orderEmbOfFin rfl i)) *
      externalCupProduct ℚ Sᶜ.card (fun i => f (Sᶜ.orderEmbOfFin rfl i))
        (fun i => a (Sᶜ.orderEmbOfFin rfl i)) =
    (-1 : ℤ) ^ inversionCount (fun i => (d i : ℤ)) S Sᶜ • externalCupProduct ℚ n f a := by
  classical
  have hex : ∀ i, ∃ γ : ↥(X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (d i)),
      a i = DirectSum.of
        (fun r => ↥(X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) (d i) γ := by
    intro i
    obtain ⟨γ, hγ⟩ := DirectSum.mem_summand.mp (ha i)
    exact ⟨γ, hγ.symm⟩
  choose γ hγ using hex
  let H : ℕ → Type := fun r => ↥(X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
  have hcard : S.card + Sᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have he : n = S.card + Sᶜ.card := hcard.symm
  set τ : Fin n → Fin n := fun p : Fin n =>
    if hp : (p : ℕ) < S.card then
      S.orderEmbOfFin rfl ⟨p, hp⟩
    else
      Sᶜ.orderEmbOfFin rfl ⟨(p : ℕ) - S.card, by
        have hc : Sᶜ.card = n - S.card := by
          rw [Finset.card_compl, Fintype.card_fin]
        omega⟩ with hτdef
  let blocks : Fin S.card ⊕ Fin Sᶜ.card ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hcard)
  have hblocks_inl : ∀ i : Fin S.card, (blocks (Sum.inl i) : ℕ) = i.val := by
    intro i
    simp [blocks, finSumFinEquiv_apply_left]
  have hblocks_inr : ∀ j : Fin Sᶜ.card, (blocks (Sum.inr j) : ℕ) = S.card + j.val := by
    intro j
    simp [blocks, finSumFinEquiv_apply_right]
  have hτl : ∀ i : Fin S.card, τ (blocks (Sum.inl i)) = S.orderEmbOfFin rfl i := by
    intro i
    rw [hτdef]
    have hlt : (blocks (Sum.inl i) : ℕ) < S.card := by
      rw [hblocks_inl]
      exact i.isLt
    simp only [dite_eq_left hlt]
    apply congrArg (S.orderEmbOfFin rfl)
    exact Fin.ext (by show (blocks (Sum.inl i) : ℕ) = i.val; exact hblocks_inl i)
  have hτr : ∀ j : Fin Sᶜ.card, τ (blocks (Sum.inr j)) = Sᶜ.orderEmbOfFin rfl j := by
    intro j
    rw [hτdef]
    have hnot : ¬ (blocks (Sum.inr j) : ℕ) < S.card := by
      rw [hblocks_inr]
      omega
    simp only [dite_eq_right hnot]
    apply congrArg (Sᶜ.orderEmbOfFin rfl)
    exact Fin.ext (by
      show (blocks (Sum.inr j) : ℕ) - S.card = j.val
      rw [hblocks_inr]
      omega)
  have hτinj : Function.Injective τ := by
    intro p q hpq
    obtain ⟨x, rfl⟩ := blocks.surjective p
    obtain ⟨y, rfl⟩ := blocks.surjective q
    cases x with
    | inl i =>
      cases y with
      | inl i' =>
        rw [hτl i, hτl i'] at hpq
        have hi : i = i' := by
          rcases lt_trichotomy i i' with h | h | h
          · exact absurd ((S.orderEmbOfFin rfl).lt_iff_lt.mpr h) (by rw [hpq]; exact lt_irrefl _)
          · exact h
          · exact absurd ((S.orderEmbOfFin rfl).lt_iff_lt.mpr h) (by rw [hpq]; exact lt_irrefl _)
        subst hi
        rfl
      | inr j =>
        rw [hτl i, hτr j] at hpq
        exfalso
        have hmem : S.orderEmbOfFin rfl i ∈ S := Finset.orderEmbOfFin_mem S rfl i
        rw [hpq] at hmem
        exact (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ rfl j)) hmem
    | inr j =>
      cases y with
      | inl i =>
        rw [hτr j, hτl i] at hpq
        exfalso
        have hmem : Sᶜ.orderEmbOfFin rfl j ∈ Sᶜ := Finset.orderEmbOfFin_mem Sᶜ rfl j
        rw [hpq] at hmem
        exact (Finset.mem_compl.mp hmem) (Finset.orderEmbOfFin_mem S rfl i)
      | inr j' =>
        rw [hτr j, hτr j'] at hpq
        have hj : j = j' := by
          rcases lt_trichotomy j j' with h | h | h
          · exact absurd ((Sᶜ.orderEmbOfFin rfl).lt_iff_lt.mpr h) (by rw [hpq]; exact lt_irrefl _)
          · exact h
          · exact absurd ((Sᶜ.orderEmbOfFin rfl).lt_iff_lt.mpr h) (by rw [hpq]; exact lt_irrefl _)
        subst hj
        rfl
  have hτbij : Function.Bijective τ := Finite.injective_iff_bijective.mp hτinj
  set σ : Equiv.Perm (Fin n) := Equiv.ofBijective τ hτbij with hσdef
  have hσcoe : ⇑σ = τ := by
    rw [hσdef]
    exact Equiv.coe_ofBijective τ hτbij
  have hp := externalCupProduct_perm_koszul ℚ n f d γ σ
  have hperm : externalCupProduct ℚ n (fun i => f (σ i))
        (fun i => a (σ i)) =
      bulkKoszulSign (fun i => (d i : ℤ)) σ • externalCupProduct ℚ n f a := by
    rw [show a = fun i => DirectSum.of H (d i) (γ i) from funext hγ]
    exact hp
  have hsign : bulkKoszulSign (fun i => (d i : ℤ)) τ =
      (-1 : ℤ) ^ inversionCount (fun i => (d i : ℤ)) S Sᶜ := by
    rw [hτdef]
    exact bulkKoszulSign_subsetSplit _ _
  rw [hσcoe, hsign] at hperm
  have hτl' : ∀ i : Fin S.card,
      τ (Fin.cast he.symm (i.castLE (Nat.le_add_right S.card Sᶜ.card))) =
        S.orderEmbOfFin rfl i := by
    intro i
    have hcast : Fin.cast he.symm (i.castLE (Nat.le_add_right S.card Sᶜ.card)) =
        blocks (Sum.inl i) := by
      apply Fin.ext
      simp [hblocks_inl i]
    rw [hcast]
    exact hτl i
  have hτr' : ∀ j : Fin Sᶜ.card,
      τ (Fin.cast he.symm (j.natAdd S.card)) =
        Sᶜ.orderEmbOfFin rfl j := by
    intro j
    have hcast : Fin.cast he.symm (j.natAdd S.card) = blocks (Sum.inr j) := by
      apply Fin.ext
      simp [hblocks_inr j]
    rw [hcast]
    exact hτr j
  rw [← hperm]
  simp only [externalCupProduct_eq_list_prod]
  rw [List.ofFn_congr he, List.ofFn_add, List.prod_append]
  congr 1
  · apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    rw [hτl' i]
  · apply congrArg List.prod
    apply congrArg List.ofFn
    funext j
    rw [hτr' j]

end HodgeAtoms
