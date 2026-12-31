module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.primitive_11_weil_identity.real_11_unitary_diagonalization
import TauCeti.Order.Hom.PowersetCard
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Coordinates
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic
import TauCeti.Data.Finset.Sort

public section

open TauCeti ContinuousAlternatingMap
open scoped RealInnerProductSpace

namespace HodgeAtoms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The partner index of `j : Fin 8` in the interleaved unitary frame: `2i ↔ 2i + 1`. -/
def partnerFin8 (j : Fin 8) : Fin 8 :=
  ⟨if j.val % 2 = 0 then j.val + 1 else j.val - 1, by have h := j.isLt; split <;> omega⟩

/-- The sign of `J` applied to a frame vector: `J B_{2i} = B_{2i+1}`, `J B_{2i+1} = -B_{2i}`. -/
def slotSignFin8 (j : Fin 8) : ℝ := if j.val % 2 = 0 then 1 else -1

/-- Unfolding equation for `slotSignFin8`. -/
theorem slotSignFin8_def (j : Fin 8) : slotSignFin8 j = if j.val % 2 = 0 then 1 else -1 := by rfl

/-- The partner pair of the `i`-th complex line in the interleaved frame. -/
def pairFinset (i : Fin 4) : Finset (Fin 8) :=
  {⟨2 * i.val, by have h := i.isLt; omega⟩, ⟨2 * i.val + 1, by have h := i.isLt; omega⟩}

/-- Unfolding equation for `pairFinset`. -/
lemma pairFinset_def (i : Fin 4) : pairFinset i =
    {⟨2 * i.val, by have h := i.isLt; omega⟩, ⟨2 * i.val + 1, by have h := i.isLt; omega⟩} := by
  rfl

lemma partnerFin8_val (j : Fin 8) :
    (partnerFin8 j).val = if j.val % 2 = 0 then j.val + 1 else j.val - 1 := by rfl

lemma partnerFin8_ne_self (j : Fin 8) : partnerFin8 j ≠ j := by
  fin_cases j <;> decide

lemma slotSignFin8_even (i : Fin 4) :
    slotSignFin8 ⟨2 * i.val, by have h := i.isLt; omega⟩ = 1 := by
  have hm : (2 * i.val) % 2 = 0 := by omega
  simp only [slotSignFin8, hm, ite_true]

lemma partnerFin8_even (i : Fin 4) :
    partnerFin8 ⟨2 * i.val, by have h := i.isLt; omega⟩ =
      ⟨2 * i.val + 1, by have h := i.isLt; omega⟩ := by
  apply Fin.ext
  show (partnerFin8 ⟨2 * i.val, by have h := i.isLt; omega⟩).val = 2 * i.val + 1
  rw [partnerFin8_val]
  have hm : (2 * i.val) % 2 = 0 := by omega
  rw [ite_eq_left hm]

lemma partnerFin8_odd (i : Fin 4) :
    partnerFin8 ⟨2 * i.val + 1, by have h := i.isLt; omega⟩ =
      ⟨2 * i.val, by have h := i.isLt; omega⟩ := by
  apply Fin.ext
  show (partnerFin8 ⟨2 * i.val + 1, by have h := i.isLt; omega⟩).val = 2 * i.val
  rw [partnerFin8_val]
  have hm : ¬ ((2 * i.val + 1) % 2 = 0) := by omega
  rw [ite_eq_right hm]
  show (2 * i.val + 1) - 1 = 2 * i.val
  omega

lemma mem_pairFinset {i : Fin 4} {x : Fin 8} :
    x ∈ pairFinset i ↔ x = ⟨2 * i.val, by have h := i.isLt; omega⟩ ∨
      x = ⟨2 * i.val + 1, by have h := i.isLt; omega⟩ := by
  simp [pairFinset]

lemma card_pairFinset (i : Fin 4) : (pairFinset i).card = 2 := by
  show ({⟨2 * i.val, by have h := i.isLt; omega⟩,
    ⟨2 * i.val + 1, by have h := i.isLt; omega⟩} : Finset (Fin 8)).card = 2
  exact Finset.card_pair (Fin.ne_of_val_ne (show (2 * i.val : ℕ) ≠ 2 * i.val + 1 by omega))

/-- The shuffle permutation of a subset and its complement, on the left block. -/
theorem permOfDisjoint_castAdd_compl {k l : ℕ} (s : Set.powersetCard (Fin (k + l)) k)
    (hm : l + k = Fintype.card (Fin (k + l)))
    (h : Disjoint s.val (Set.powersetCard.compl hm s).val) (i : Fin k) :
    (Set.powersetCard.permOfDisjoint h) (Fin.castAdd l i) = s.1.orderEmbOfFin s.2 i := by
  have hunion : (Set.powersetCard.disjUnion h).val = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Set.powersetCard.coe_disjUnion, Finset.card_disjUnion, Set.powersetCard.coe_compl,
      Finset.card_compl, s.2]
    simp
  have hsymm : ∀ x : Fin (k + l), ∀ hx : x ∈ (Set.powersetCard.disjUnion h).val,
      (Set.powersetCard.orderIsoOfFin (Set.powersetCard.disjUnion h)).symm ⟨x, hx⟩ = x := by
    intro x hx
    rw [OrderIso.symm_apply_eq]
    apply Subtype.ext
    have hcard : (Set.powersetCard.disjUnion h).val.card = k + l := by
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    have hid : (id : Fin (k + l) → Fin (k + l)) =
        (Set.powersetCard.disjUnion h).val.orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard
        (fun y => by rw [hunion]; exact Finset.mem_univ y) strictMono_id
    exact congrFun hid x
  have step1 : finSumFinEquiv.symm (Fin.castAdd l i) = Sum.inl i := by
    rw [Equiv.symm_apply_eq]; exact finSumFinEquiv_apply_left i
  show (Set.powersetCard.orderIsoOfFin (Set.powersetCard.disjUnion h)).symm
    ((Equiv.Finset.disjUnionEquiv s.val (Set.powersetCard.compl hm s).val h)
      (((Set.powersetCard.orderIsoOfFin s).sumCongr
        (Set.powersetCard.orderIsoOfFin (Set.powersetCard.compl hm s)))
        (finSumFinEquiv.symm (Fin.castAdd l i)))) = s.1.orderEmbOfFin s.2 i
  rw [step1]
  show (Set.powersetCard.orderIsoOfFin (Set.powersetCard.disjUnion h)).symm
      ⟨s.1.orderEmbOfFin s.2 i,
        Set.powersetCard.mem_disjUnion.mpr (Or.inl (Finset.orderEmbOfFin_mem _ _ i))⟩ =
    s.1.orderEmbOfFin s.2 i
  exact hsymm _ _

/-- The shuffle permutation of a subset and its complement, on the right block. -/
theorem permOfDisjoint_natAdd_compl {k l : ℕ} (s : Set.powersetCard (Fin (k + l)) k)
    (hm : l + k = Fintype.card (Fin (k + l)))
    (h : Disjoint s.val (Set.powersetCard.compl hm s).val) (j : Fin l) :
    (Set.powersetCard.permOfDisjoint h) (Fin.natAdd k j) =
      (Set.powersetCard.compl hm s).1.orderEmbOfFin (Set.powersetCard.compl hm s).2 j := by
  have hunion : (Set.powersetCard.disjUnion h).val = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Set.powersetCard.coe_disjUnion, Finset.card_disjUnion, Set.powersetCard.coe_compl,
      Finset.card_compl, s.2]
    simp
  have hsymm : ∀ x : Fin (k + l), ∀ hx : x ∈ (Set.powersetCard.disjUnion h).val,
      (Set.powersetCard.orderIsoOfFin (Set.powersetCard.disjUnion h)).symm ⟨x, hx⟩ = x := by
    intro x hx
    rw [OrderIso.symm_apply_eq]
    apply Subtype.ext
    have hcard : (Set.powersetCard.disjUnion h).val.card = k + l := by
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    have hid : (id : Fin (k + l) → Fin (k + l)) =
        (Set.powersetCard.disjUnion h).val.orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard
        (fun y => by rw [hunion]; exact Finset.mem_univ y) strictMono_id
    exact congrFun hid x
  have step1 : finSumFinEquiv.symm (Fin.natAdd k j) = Sum.inr j := by
    rw [Equiv.symm_apply_eq]; exact finSumFinEquiv_apply_right j
  show (Set.powersetCard.orderIsoOfFin (Set.powersetCard.disjUnion h)).symm
    ((Equiv.Finset.disjUnionEquiv s.val (Set.powersetCard.compl hm s).val h)
      (((Set.powersetCard.orderIsoOfFin s).sumCongr
        (Set.powersetCard.orderIsoOfFin (Set.powersetCard.compl hm s)))
        (finSumFinEquiv.symm (Fin.natAdd k j)))) =
      (Set.powersetCard.compl hm s).1.orderEmbOfFin (Set.powersetCard.compl hm s).2 j
  rw [step1]
  show (Set.powersetCard.orderIsoOfFin (Set.powersetCard.disjUnion h)).symm
      ⟨(Set.powersetCard.compl hm s).1.orderEmbOfFin (Set.powersetCard.compl hm s).2 j,
        Set.powersetCard.mem_disjUnion.mpr (Or.inr (Finset.orderEmbOfFin_mem _ _ j))⟩ =
    (Set.powersetCard.compl hm s).1.orderEmbOfFin (Set.powersetCard.compl hm s).2 j
  exact hsymm _ _

/-- The shuffle expansion of a paired wedge evaluated on a frame tuple. -/
theorem pairedWedge_apply_eq_sum {k l : ℕ} {ι : Type*}
    (B : ι → V) (w : Fin (k + l) → ι)
    (φ : V [⋀^Fin k]→L[ℝ] ℝ) (ψ : V [⋀^Fin l]→L[ℝ] ℝ) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ φ ψ
        (B ∘ w) =
      ∑ s : Set.powersetCard (Fin (k + l)) k,
        ((Set.powersetCard.sign s).val : ℝ) *
          φ (B ∘ w ∘ s.1.orderEmbOfFin s.2) *
          ψ (B ∘ w ∘ (Set.powersetCard.compl
            (show l + k = Fintype.card (Fin (k + l)) by simp [Nat.add_comm]) s).1.orderEmbOfFin
            (Set.powersetCard.compl
              (show l + k = Fintype.card (Fin (k + l)) by simp [Nat.add_comm]) s).2) := by
  have hm : l + k = Fintype.card (Fin (k + l)) := by simp [Nat.add_comm]
  have hdisj : ∀ s : Set.powersetCard (Fin (k + l)) k,
      Disjoint s.val (Set.powersetCard.compl hm s).val := by
    intro s
    rw [Set.powersetCard.coe_compl, Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.mem_compl.mp hx2 hx1
  have hcast : ∀ {u t : Set (Fin (k + l))} (h : u = t) (y : ↥u),
      ((Equiv.cast (congrArg (fun v : Set (Fin (k + l)) => ↥v) h)) y : Fin (k + l)) = y := by
    intro u t h y
    cases h
    rfl
  have hdecomp : ∀ (σ : Equiv.Perm (Fin (k + l))) (s : Set.powersetCard (Fin (k + l)) k),
      Finset.univ.image (fun i => σ (Fin.castAdd l i)) = s.val →
      ∃ τ : Equiv.Perm (Fin k), ∃ ρ : Equiv.Perm (Fin l),
        (∀ i, σ (Fin.castAdd l i) = s.val.orderEmbOfFin s.prop (τ i)) ∧
        (∀ j, σ (Fin.natAdd k j) = (Set.powersetCard.compl hm s).val.orderEmbOfFin
          (Set.powersetCard.compl hm s).prop (ρ j)) := by
    intro σ s hs
    have hrange1 : Set.range (fun i => σ (Fin.castAdd l i)) = ↑s.val := by
      rw [← hs, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    have hrange2 : Set.range (fun j => σ (Fin.natAdd k j)) =
        ↑(Set.powersetCard.compl hm s).val := by
      rw [Set.powersetCard.coe_compl, Finset.coe_compl]
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        show σ (Fin.natAdd k j) ∉ ↑s.val
        intro hx
        rw [← hs] at hx
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        have hij : Fin.castAdd l i = Fin.natAdd k j := σ.injective hi
        have h2 : (i.val : ℕ) = k + j.val := congrArg Fin.val hij
        have h3 := i.isLt
        omega
      · intro hx
        have hx' : x ∉ ↑s.val := hx
        obtain ⟨j, hj⟩ : ∃ j, σ.symm x = Fin.natAdd k j := by
          rcases finSumFinEquiv.surjective (σ.symm x) with ⟨i | j, hi⟩
          · exfalso
            apply hx'
            have hxeq : x = σ (Fin.castAdd l i) := by
              rw [finSumFinEquiv_apply_left] at hi
              rw [hi]
              exact (σ.apply_symm_apply x).symm
            rw [hxeq, ← hs]
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
          · rw [finSumFinEquiv_apply_right] at hi
            exact ⟨j, hi.symm⟩
        exact ⟨j, by show σ (Fin.natAdd k j) = x; rw [← hj]; exact σ.apply_symm_apply x⟩
    let E1 : Fin k ≃ ↥s.val := (s.val.orderIsoOfFin s.prop).toEquiv
    let E2 : Fin k ≃ ↥s.val :=
      (Equiv.ofInjective (fun i => σ (Fin.castAdd l i))
        (σ.injective.comp (Fin.castAdd_injective k l))).trans
        (Equiv.cast (congrArg (fun u : Set (Fin (k + l)) => ↥u) hrange1))
    let τ : Equiv.Perm (Fin k) := E2.trans E1.symm
    have hτ : ∀ i, σ (Fin.castAdd l i) = s.val.orderEmbOfFin s.prop (τ i) := by
      intro i
      have hE : E1 (τ i) = E2 i := by
        show E1 ((E2.trans E1.symm) i) = E2 i
        rw [Equiv.trans_apply, Equiv.apply_symm_apply]
      have hcoe := congrArg Subtype.val hE
      simp only [E2, Equiv.trans_apply, Equiv.ofInjective_apply] at hcoe
      rw [hcast hrange1] at hcoe
      exact hcoe.symm
    let E1' : Fin l ≃ ↥(Set.powersetCard.compl hm s).val :=
      ((Set.powersetCard.compl hm s).val.orderIsoOfFin (Set.powersetCard.compl hm s).prop).toEquiv
    let E2' : Fin l ≃ ↥(Set.powersetCard.compl hm s).val :=
      (Equiv.ofInjective (fun j => σ (Fin.natAdd k j))
        (σ.injective.comp (Fin.natAdd_injective l k))).trans
        (Equiv.cast (congrArg (fun u : Set (Fin (k + l)) => ↥u) hrange2))
    let ρ : Equiv.Perm (Fin l) := E2'.trans E1'.symm
    have hρ : ∀ j, σ (Fin.natAdd k j) =
        (Set.powersetCard.compl hm s).val.orderEmbOfFin (Set.powersetCard.compl hm s).prop
          (ρ j) := by
      intro j
      have hE : E1' (ρ j) = E2' j := by
        show E1' ((E2'.trans E1'.symm) j) = E2' j
        rw [Equiv.trans_apply, Equiv.apply_symm_apply]
      have hcoe := congrArg Subtype.val hE
      simp only [E2', Equiv.trans_apply, Equiv.ofInjective_apply] at hcoe
      rw [hcast hrange2] at hcoe
      exact hcoe.symm
    exact ⟨τ, ρ, hτ, hρ⟩
  have hconj1 : ∀ (τ : Equiv.Perm (Fin k)) (ρ : Equiv.Perm (Fin l)) (i : Fin k),
      (finSumFinEquiv.symm.trans ((τ.sumCongr ρ).trans finSumFinEquiv)) (Fin.castAdd l i) =
        Fin.castAdd l (τ i) := by
    intro τ ρ i
    have h1 : finSumFinEquiv.symm (Fin.castAdd l i) = Sum.inl i := by
      rw [Equiv.symm_apply_eq]; exact finSumFinEquiv_apply_left i
    simp only [Equiv.trans_apply, h1]
    exact finSumFinEquiv_apply_left (τ i)
  have hconj2 : ∀ (τ : Equiv.Perm (Fin k)) (ρ : Equiv.Perm (Fin l)) (j : Fin l),
      (finSumFinEquiv.symm.trans ((τ.sumCongr ρ).trans finSumFinEquiv)) (Fin.natAdd k j) =
        Fin.natAdd k (ρ j) := by
    intro τ ρ j
    have h1 : finSumFinEquiv.symm (Fin.natAdd k j) = Sum.inr j := by
      rw [Equiv.symm_apply_eq]; exact finSumFinEquiv_apply_right j
    simp only [Equiv.trans_apply, h1]
    exact finSumFinEquiv_apply_right (ρ j)
  have hterm : ∀ (σ : Equiv.Perm (Fin (k + l))) (s : Set.powersetCard (Fin (k + l)) k),
      Finset.univ.image (fun i => σ (Fin.castAdd l i)) = s.val →
      ((Equiv.Perm.sign σ).val : ℝ) *
          (φ (fun i => B (w (σ (Fin.castAdd l i)))) *
            ψ (fun j => B (w (σ (Fin.natAdd k j))))) =
        ((Set.powersetCard.sign s).val : ℝ) *
          (φ (B ∘ w ∘ s.val.orderEmbOfFin s.prop) *
            ψ (B ∘ w ∘ (Set.powersetCard.compl hm s).val.orderEmbOfFin
              (Set.powersetCard.compl hm s).prop)) := by
    intro σ s hs
    obtain ⟨τ, ρ, hτ, hρ⟩ := hdecomp σ s hs
    set σs := Set.powersetCard.permOfDisjoint (hdisj s) with hσsdef
    have hσdecomp : σ =
        (finSumFinEquiv.symm.trans ((τ.sumCongr ρ).trans finSumFinEquiv)).trans σs := by
      apply Equiv.ext
      intro x
      induction x using Fin.addCases <;> [rename_i i; rename_i j]
      · simp only [Equiv.trans_apply, hconj1]
        rw [show σs (Fin.castAdd l (τ i)) = s.val.orderEmbOfFin s.prop (τ i) from
          permOfDisjoint_castAdd_compl s hm (hdisj s) (τ i)]
        exact hτ i
      · simp only [Equiv.trans_apply, hconj2]
        rw [show σs (Fin.natAdd k (ρ j)) =
            (Set.powersetCard.compl hm s).val.orderEmbOfFin
              (Set.powersetCard.compl hm s).prop (ρ j) from
          permOfDisjoint_natAdd_compl s hm (hdisj s) (ρ j)]
        exact hρ j
    have hsign : ((Equiv.Perm.sign σ).val : ℝ) =
        ((Set.powersetCard.sign s).val : ℝ) * ((Equiv.Perm.sign τ).val : ℝ) *
          ((Equiv.Perm.sign ρ).val : ℝ) := by
      have h1 : Equiv.Perm.sign σ =
          Equiv.Perm.sign σs * (Equiv.Perm.sign τ * Equiv.Perm.sign ρ) := by
        rw [hσdecomp, Equiv.Perm.sign_trans, ← Equiv.trans_assoc,
          Equiv.Perm.sign_symm_trans_trans, Equiv.Perm.sign_sumCongr]
      rw [h1]
      rw [show Equiv.Perm.sign σs = Set.powersetCard.sign s from
        (Set.powersetCard.sign_eq_permOfDisjoint_sign (by simp) s
          (Set.powersetCard.compl hm s) (hdisj s)).symm]
      simp [Units.val_mul, mul_assoc]
    have hφ : φ (fun i => B (w (σ (Fin.castAdd l i)))) =
        ((Equiv.Perm.sign τ).val : ℝ) * φ (B ∘ w ∘ s.val.orderEmbOfFin s.prop) := by
      have hfun : (fun i => B (w (σ (Fin.castAdd l i)))) =
          (B ∘ w ∘ s.val.orderEmbOfFin s.prop) ∘ τ := by
        funext i
        simp only [Function.comp_apply, hτ i]
      rw [hfun]
      have h2 := AlternatingMap.map_perm φ.toAlternatingMap
        (B ∘ w ∘ s.val.orderEmbOfFin s.prop) τ
      rw [show φ ((B ∘ w ∘ s.val.orderEmbOfFin s.prop) ∘ τ) =
          φ.toAlternatingMap ((B ∘ w ∘ s.val.orderEmbOfFin s.prop) ∘ τ) from rfl, h2]
      simp [Units.smul_def]
    have hψ : ψ (fun j => B (w (σ (Fin.natAdd k j)))) =
        ((Equiv.Perm.sign ρ).val : ℝ) *
          ψ (B ∘ w ∘ (Set.powersetCard.compl hm s).val.orderEmbOfFin
            (Set.powersetCard.compl hm s).prop) := by
      have hfun : (fun j => B (w (σ (Fin.natAdd k j)))) =
          (B ∘ w ∘ (Set.powersetCard.compl hm s).val.orderEmbOfFin
            (Set.powersetCard.compl hm s).prop) ∘ ρ := by
        funext j
        simp only [Function.comp_apply, hρ j]
      rw [hfun]
      have h2 := AlternatingMap.map_perm ψ.toAlternatingMap
        (B ∘ w ∘ (Set.powersetCard.compl hm s).val.orderEmbOfFin
          (Set.powersetCard.compl hm s).prop) ρ
      rw [show ψ ((B ∘ w ∘ (Set.powersetCard.compl hm s).val.orderEmbOfFin
            (Set.powersetCard.compl hm s).prop) ∘ ρ) =
          ψ.toAlternatingMap ((B ∘ w ∘ (Set.powersetCard.compl hm s).val.orderEmbOfFin
            (Set.powersetCard.compl hm s).prop) ∘ ρ) from rfl, h2]
      simp [Units.smul_def]
    rw [hφ, hψ, hsign]
    have hτ2 : ((Equiv.Perm.sign τ).val : ℝ) * ((Equiv.Perm.sign τ).val : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have hρ2 : ((Equiv.Perm.sign ρ).val : ℝ) * ((Equiv.Perm.sign ρ).val : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    calc ((Set.powersetCard.sign s).val : ℝ) * ((Equiv.Perm.sign τ).val : ℝ) *
            ((Equiv.Perm.sign ρ).val : ℝ) *
            (((Equiv.Perm.sign τ).val : ℝ) * φ (B ∘ w ∘ s.val.orderEmbOfFin s.prop) *
              (((Equiv.Perm.sign ρ).val : ℝ) *
                ψ (B ∘ w ∘ (Set.powersetCard.compl hm s).val.orderEmbOfFin
                  (Set.powersetCard.compl hm s).prop)))
        = ((Set.powersetCard.sign s).val : ℝ) *
            (((Equiv.Perm.sign τ).val : ℝ) * ((Equiv.Perm.sign τ).val : ℝ)) *
            (((Equiv.Perm.sign ρ).val : ℝ) * ((Equiv.Perm.sign ρ).val : ℝ)) *
            (φ (B ∘ w ∘ s.val.orderEmbOfFin s.prop) *
              ψ (B ∘ w ∘ (Set.powersetCard.compl hm s).val.orderEmbOfFin
                (Set.powersetCard.compl hm s).prop)) := by ring
      _ = ((Set.powersetCard.sign s).val : ℝ) *
            (φ (B ∘ w ∘ s.val.orderEmbOfFin s.prop) *
              ψ (B ∘ w ∘ (Set.powersetCard.compl hm s).val.orderEmbOfFin
                (Set.powersetCard.compl hm s).prop)) := by rw [hτ2, hρ2]; ring
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + l)))),
      Finset.univ.image (fun i => σ (Fin.castAdd l i)) ∈
        Finset.powersetCard k Finset.univ := by
    intro σ _
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _
      (fun a b hab => (Fin.castAdd_injective k l) (σ.injective hab))]
    simp
  have hsub : ∀ x : Finset (Fin (k + l)),
      x ∈ Finset.powersetCard k Finset.univ ↔ x ∈ Set.powersetCard (Fin (k + l)) k := by
    intro x
    simp [Finset.mem_powersetCard, Set.powersetCard]
  rw [pairedWedge_apply]
  simp only [ContinuousLinearMap.mul_apply', Units.smul_def, zsmul_eq_mul, smul_eq_mul,
    Function.comp_def]
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps,
    Finset.sum_subtype _ hsub]
  apply Finset.sum_congr rfl
  intro s _
  set σs := Set.powersetCard.permOfDisjoint (hdisj s) with hσsdef
  set τOf : Equiv.Perm (Fin (k + l)) → Fin k → Fin k :=
    fun π i => Sum.elim id (fun _ => i)
      ((finSumFinEquiv (m := k) (n := l)).symm (π (Fin.castAdd l i))) with hτOfdef
  set ρOf : Equiv.Perm (Fin (k + l)) → Fin l → Fin l :=
    fun π j => Sum.elim (fun _ => j) id
      ((finSumFinEquiv (m := k) (n := l)).symm (π (Fin.natAdd k j))) with hρOfdef
  choose τf ρf hτf hρf using fun (σ : Equiv.Perm (Fin (k + l)))
      (hs : Finset.univ.image (fun i => σ (Fin.castAdd l i)) = s.val) => hdecomp σ s hs
  have hdecomp' : ∀ (σ : Equiv.Perm (Fin (k + l)))
      (hs : Finset.univ.image (fun i => σ (Fin.castAdd l i)) = s.val),
      σ = (finSumFinEquiv.symm.trans (((τf σ hs).sumCongr (ρf σ hs)).trans
        finSumFinEquiv)).trans σs := by
    intro σ hs
    apply Equiv.ext
    intro x
    induction x using Fin.addCases <;> [rename_i i; rename_i j]
    · simp only [Equiv.trans_apply, hconj1]
      rw [show σs (Fin.castAdd l ((τf σ hs) i)) = s.val.orderEmbOfFin s.prop ((τf σ hs) i)
        from permOfDisjoint_castAdd_compl s hm (hdisj s) _]
      exact hτf σ hs i
    · simp only [Equiv.trans_apply, hconj2]
      rw [show σs (Fin.natAdd k ((ρf σ hs) j)) =
          (Set.powersetCard.compl hm s).val.orderEmbOfFin
            (Set.powersetCard.compl hm s).prop ((ρf σ hs) j) from
        permOfDisjoint_natAdd_compl s hm (hdisj s) _]
      exact hρf σ hs j
  have hconjEq : ∀ (σ : Equiv.Perm (Fin (k + l)))
      (hs : Finset.univ.image (fun i => σ (Fin.castAdd l i)) = s.val),
      σ.trans σs.symm =
        finSumFinEquiv.symm.trans (((τf σ hs).sumCongr (ρf σ hs)).trans finSumFinEquiv) := by
    intro σ hs
    rw [show σ.trans σs.symm =
        ((finSumFinEquiv.symm.trans (((τf σ hs).sumCongr (ρf σ hs)).trans finSumFinEquiv)).trans
          σs).trans σs.symm from
      congrArg (fun τ' => τ'.trans σs.symm) (hdecomp' σ hs)]
    ext x
    simp [Equiv.trans_apply, Equiv.symm_apply_apply]
  have hτOfGen : ∀ (τ : Equiv.Perm (Fin k)) (ρ : Equiv.Perm (Fin l)),
      τOf (finSumFinEquiv.symm.trans ((τ.sumCongr ρ).trans finSumFinEquiv)) = ⇑τ := by
    intro τ ρ
    funext i
    show Sum.elim id (fun _ => i) ((finSumFinEquiv (m := k) (n := l)).symm
      ((finSumFinEquiv.symm.trans ((τ.sumCongr ρ).trans finSumFinEquiv))
        (Fin.castAdd l i))) = τ i
    rw [hconj1]
    have h1 : (finSumFinEquiv (m := k) (n := l)).symm (Fin.castAdd l (τ i)) =
        Sum.inl (τ i) := by
      rw [Equiv.symm_apply_eq]; exact finSumFinEquiv_apply_left _
    simp only [h1, Sum.elim_inl, id_eq]
  have hρOfGen : ∀ (τ : Equiv.Perm (Fin k)) (ρ : Equiv.Perm (Fin l)),
      ρOf (finSumFinEquiv.symm.trans ((τ.sumCongr ρ).trans finSumFinEquiv)) = ⇑ρ := by
    intro τ ρ
    funext j
    show Sum.elim (fun _ => j) id ((finSumFinEquiv (m := k) (n := l)).symm
      ((finSumFinEquiv.symm.trans ((τ.sumCongr ρ).trans finSumFinEquiv))
        (Fin.natAdd k j))) = ρ j
    rw [hconj2]
    have h1 : (finSumFinEquiv (m := k) (n := l)).symm (Fin.natAdd k (ρ j)) =
        Sum.inr (ρ j) := by
      rw [Equiv.symm_apply_eq]; exact finSumFinEquiv_apply_right _
    simp only [h1, Sum.elim_inr, id_eq]
  have hτOf : ∀ (σ : Equiv.Perm (Fin (k + l)))
      (hs : Finset.univ.image (fun i => σ (Fin.castAdd l i)) = s.val),
      τOf (σ.trans σs.symm) = ⇑(τf σ hs) := by
    intro σ hs
    rw [hconjEq σ hs]
    exact hτOfGen _ _
  have hρOf : ∀ (σ : Equiv.Perm (Fin (k + l)))
      (hs : Finset.univ.image (fun i => σ (Fin.castAdd l i)) = s.val),
      ρOf (σ.trans σs.symm) = ⇑(ρf σ hs) := by
    intro σ hs
    rw [hconjEq σ hs]
    exact hρOfGen _ _
  have hτbij : ∀ (σ : Equiv.Perm (Fin (k + l)))
      (hs : Finset.univ.image (fun i => σ (Fin.castAdd l i)) = s.val),
      Function.Bijective (τOf (σ.trans σs.symm)) := by
    intro σ hs
    rw [hτOf σ hs]
    exact (τf σ hs).bijective
  have hρbij : ∀ (σ : Equiv.Perm (Fin (k + l)))
      (hs : Finset.univ.image (fun i => σ (Fin.castAdd l i)) = s.val),
      Function.Bijective (ρOf (σ.trans σs.symm)) := by
    intro σ hs
    rw [hρOf σ hs]
    exact (ρf σ hs).bijective
  have himage_univ : ∀ π : Equiv.Perm (Fin k), Finset.univ.image ⇑π = Finset.univ := by
    intro π
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := π.surjective x
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  have himage : ∀ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin l),
      Finset.univ.image (fun i =>
        ((finSumFinEquiv.symm.trans ((p.1.sumCongr p.2).trans finSumFinEquiv)).trans σs)
          (Fin.castAdd l i)) = s.val := by
    intro p
    have hfun : (fun i =>
        ((finSumFinEquiv.symm.trans ((p.1.sumCongr p.2).trans finSumFinEquiv)).trans σs)
          (Fin.castAdd l i)) =
        (fun i => s.val.orderEmbOfFin s.prop (p.1 i)) := by
      funext i
      simp only [Equiv.trans_apply, hconj1]
      exact permOfDisjoint_castAdd_compl s hm (hdisj s) (p.1 i)
    have hcard' : s.val.card = k := s.prop
    rw [hfun]
    show Finset.univ.image (s.val.orderEmbOfFin hcard' ∘ p.1) = s.val
    rw [Finset.image_comp, himage_univ p.1, Finset.image_orderEmbOfFin_univ]
  have hcardEq : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + l)) =>
      Finset.univ.image (fun i => σ (Fin.castAdd l i)) = s.val)).card =
      ((Finset.univ : Finset (Equiv.Perm (Fin k))) ×ˢ
        (Finset.univ : Finset (Equiv.Perm (Fin l)))).card := by
    apply Finset.card_bij'
      (i := fun σ hσ => (Equiv.ofBijective (τOf (σ.trans σs.symm))
          (hτbij σ (Finset.mem_filter.mp hσ).2),
        Equiv.ofBijective (ρOf (σ.trans σs.symm))
          (hρbij σ (Finset.mem_filter.mp hσ).2)))
      (j := fun p _ => (finSumFinEquiv.symm.trans ((p.1.sumCongr p.2).trans
        finSumFinEquiv)).trans σs)
    · intro σ hσ
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · intro σ hσ
      have hτeq : Equiv.ofBijective (τOf (σ.trans σs.symm))
          (hτbij σ (Finset.mem_filter.mp hσ).2) = τf σ (Finset.mem_filter.mp hσ).2 := by
        apply Equiv.ext
        intro i
        rw [Equiv.ofBijective_apply, hτOf σ (Finset.mem_filter.mp hσ).2]
      have hρeq : Equiv.ofBijective (ρOf (σ.trans σs.symm))
          (hρbij σ (Finset.mem_filter.mp hσ).2) = ρf σ (Finset.mem_filter.mp hσ).2 := by
        apply Equiv.ext
        intro j
        rw [Equiv.ofBijective_apply, hρOf σ (Finset.mem_filter.mp hσ).2]
      change (finSumFinEquiv.symm.trans
          (((Equiv.ofBijective (τOf (σ.trans σs.symm))
              (hτbij σ (Finset.mem_filter.mp hσ).2)).sumCongr
            (Equiv.ofBijective (ρOf (σ.trans σs.symm))
              (hρbij σ (Finset.mem_filter.mp hσ).2))).trans finSumFinEquiv)).trans σs = σ
      rw [hτeq, hρeq]
      exact (hdecomp' σ (Finset.mem_filter.mp hσ).2).symm
    · intro p _
      have hcancel : ((finSumFinEquiv.symm.trans ((p.1.sumCongr p.2).trans
            finSumFinEquiv)).trans σs).trans σs.symm =
          finSumFinEquiv.symm.trans ((p.1.sumCongr p.2).trans finSumFinEquiv) := by
        ext x
        simp [Equiv.trans_apply, Equiv.symm_apply_apply]
      apply Prod.ext
      · apply Equiv.ext
        intro i
        change Equiv.ofBijective
          (τOf (((finSumFinEquiv.symm.trans ((p.1.sumCongr p.2).trans finSumFinEquiv)).trans
            σs).trans σs.symm)) (hτbij _ (himage p)) i = p.1 i
        rw [Equiv.ofBijective_apply, hcancel, hτOfGen]
      · apply Equiv.ext
        intro j
        change Equiv.ofBijective
          (ρOf (((finSumFinEquiv.symm.trans ((p.1.sumCongr p.2).trans finSumFinEquiv)).trans
            σs).trans σs.symm)) (hρbij _ (himage p)) j = p.2 j
        rw [Equiv.ofBijective_apply, hcancel, hρOfGen]
    · intro p _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, himage p⟩
  have hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + l)) =>
      Finset.univ.image (fun i => σ (Fin.castAdd l i)) = s.val)).card =
      k.factorial * l.factorial := by
    rw [hcardEq, Finset.card_product]
    simp [Fintype.card_perm]
  have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + l)) =>
        Finset.univ.image (fun i => σ (Fin.castAdd l i)) = s.val),
      ((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹ *
          (((Equiv.Perm.sign σ).val : ℝ) *
            (φ (fun i => B (w (σ (Fin.castAdd l i)))) *
              ψ (fun j => B (w (σ (Fin.natAdd k j)))))) =
        ((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹ *
          (((Set.powersetCard.sign s).val : ℝ) *
            (φ (B ∘ w ∘ s.val.orderEmbOfFin s.prop) *
              ψ (B ∘ w ∘ (Set.powersetCard.compl hm s).val.orderEmbOfFin
                (Set.powersetCard.compl hm s).prop))) := by
    intro σ hσ
    rw [hterm σ s (Finset.mem_filter.mp hσ).2]
  rw [Finset.sum_eq_card_nsmul hconst, hcard, nsmul_eq_mul, Nat.cast_mul,
    mul_inv_cancel_left₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne')
      (Nat.cast_ne_zero.mpr (Nat.factorial_pos l).ne')), mul_assoc]
  rfl

/-- The type `(2,2)` condition in frame components: signed partner-flip sums vanish. -/
private theorem theta_rel [FiniteDimensional ℝ V] (B : OrthonormalBasis (Fin 8) ℝ V) (J : AlmostComplexStructure V)
    (hJb : ∀ j : Fin 8, J (B j) = slotSignFin8 j • B (partnerFin8 j))
    (a : V [⋀^Fin 4]→L[ℝ] ℝ)
    (hΘ : ∀ v : Fin 4 → V, ∑ i, a (Function.update v i (J (v i))) = 0) :
    ∀ (s : Finset (Fin 8)) (_hs : s.card = 4),
      ∑ j ∈ s, slotSignFin8 j * (B.alternatingFormCoeffs 4) a (insert (partnerFin8 j) (s.erase j)) = 0 := by
    intro s hs
    have hA : ∀ (t : Finset (Fin 8)) (ht : t.card = 4),
        (B.alternatingFormCoeffs 4) a t = a (B ∘ t.orderEmbOfFin ht) := by
      intro t ht
      exact B.alternatingFormCoeffs_apply _ ⟨t, ht⟩
    have hterm : ∀ i : Fin 4, slotSignFin8 (s.orderEmbOfFin hs i) *
        (B.alternatingFormCoeffs 4) a (insert (partnerFin8 (s.orderEmbOfFin hs i)) (s.erase (s.orderEmbOfFin hs i))) =
        a (Function.update (B ∘ s.orderEmbOfFin hs) i (J (B (s.orderEmbOfFin hs i)))) := by
      intro i
      set j := s.orderEmbOfFin hs i with hjdef
      have hupd : Function.update (B ∘ s.orderEmbOfFin hs) i (B (partnerFin8 j)) =
          B ∘ Function.update (s.orderEmbOfFin hs) i (partnerFin8 j) := by
        funext k
        by_cases hk : k = i
        · subst hk
          simp [Function.update_self]
        · simp [Function.update_of_ne hk]
      have hsmul : a (Function.update (B ∘ s.orderEmbOfFin hs) i (J (B j))) =
          slotSignFin8 j *
            a (Function.update (B ∘ s.orderEmbOfFin hs) i (B (partnerFin8 j))) := by
        rw [hJb j]
        rw [show a (Function.update (B ∘ s.orderEmbOfFin hs) i
              (slotSignFin8 j • B (partnerFin8 j))) =
            a.toAlternatingMap (Function.update (B ∘ s.orderEmbOfFin hs) i
              (slotSignFin8 j • B (partnerFin8 j))) from rfl,
          AlternatingMap.map_update_smul]
        simp [smul_eq_mul]
      rw [hsmul, hupd]
      by_cases hpmem : partnerFin8 j ∈ s
      · obtain ⟨i', hi'⟩ : ∃ i', s.orderEmbOfFin hs i' = partnerFin8 j := by
          have hrange : partnerFin8 j ∈ Set.range (s.orderEmbOfFin hs) := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_coe.mpr hpmem
          obtain ⟨i', hi'⟩ := hrange
          exact ⟨i', hi'⟩
        have hii' : i' ≠ i := by
          intro h
          subst h
          rw [hjdef] at hi'
          exact partnerFin8_ne_self j hi'.symm
        have hzero1 : a (B ∘ Function.update (s.orderEmbOfFin hs) i (partnerFin8 j)) = 0 := by
          apply ContinuousAlternatingMap.map_eq_zero_of_eq a _ (i := i) (j := i') ?_ (fun h => hii' h.symm)
          show B (Function.update (s.orderEmbOfFin hs) i (partnerFin8 j) i) =
            B (Function.update (s.orderEmbOfFin hs) i (partnerFin8 j) i')
          rw [Function.update_self, Function.update_of_ne hii', hi']
        have hzero2 : (B.alternatingFormCoeffs 4) a (insert (partnerFin8 j) (s.erase j)) = 0 := by
          refine B.alternatingFormCoeffs_apply_of_card_ne _ ?_
          rw [Finset.insert_eq_self.mpr (Finset.mem_erase.mpr
            ⟨partnerFin8_ne_self j, hpmem⟩),
            Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s hs i), hs]
          norm_num
        rw [hzero1, hzero2]
      · have hcard : (insert (partnerFin8 j) (s.erase j)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by
            intro hmem
            exact hpmem (Finset.mem_erase.mp hmem).2),
            Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s hs i), hs]
        have hupd2 : Function.update (s.orderEmbOfFin hs) i (partnerFin8 j) =
            (insert (partnerFin8 j) (s.erase j)).orderEmbOfFin hcard := by
          apply Finset.orderEmbOfFin_unique
          · intro x
            by_cases hx : x = i
            · subst hx
              simp only [Function.update_self]
              exact Finset.mem_insert_self _ _
            · rw [Function.update_of_ne hx]
              exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨fun h => hx ((s.orderEmbOfFin hs).strictMono.injective (h.trans hjdef)),
                  Finset.orderEmbOfFin_mem s hs x⟩)
          · intro a1 b1 hab
            by_cases ha : a1 = i
            · rw [ha] at hab ⊢
              have hb : b1 ≠ i := fun h => by rw [h] at hab; exact lt_irrefl _ hab
              rw [Function.update_self, Function.update_of_ne hb]
              have hlt1 : j.val < (s.orderEmbOfFin hs b1).val := by
                have h2 := (s.orderEmbOfFin hs).strictMono hab
                exact h2
              have hne : s.orderEmbOfFin hs b1 ≠ partnerFin8 j := by
                intro h
                apply hpmem
                rw [← h]
                exact Finset.orderEmbOfFin_mem s hs b1
              have hlt2 : (partnerFin8 j).val < (s.orderEmbOfFin hs b1).val := by
                have hne2 : (s.orderEmbOfFin hs b1).val ≠ (partnerFin8 j).val :=
                  fun h => hne (Fin.ext h)
                rw [partnerFin8_val] at hne2 ⊢
                by_cases he : j.val % 2 = 0
                · rw [ite_eq_left he] at hne2 ⊢; omega
                · rw [ite_eq_right he] at hne2 ⊢; omega
              exact hlt2
            · by_cases hb : b1 = i
              · rw [hb] at hab ⊢
                rw [Function.update_of_ne ha, Function.update_self]
                have hlt1 : (s.orderEmbOfFin hs a1).val < j.val := by
                  have h2 := (s.orderEmbOfFin hs).strictMono hab
                  exact h2
                have hne : s.orderEmbOfFin hs a1 ≠ partnerFin8 j := by
                  intro h
                  apply hpmem
                  rw [← h]
                  exact Finset.orderEmbOfFin_mem s hs a1
                have hlt2 : (s.orderEmbOfFin hs a1).val < (partnerFin8 j).val := by
                  have hne2 : (s.orderEmbOfFin hs a1).val ≠ (partnerFin8 j).val :=
                    fun h => hne (Fin.ext h)
                  rw [partnerFin8_val] at hne2 ⊢
                  by_cases he : j.val % 2 = 0
                  · rw [ite_eq_left he] at hne2 ⊢; omega
                  · rw [ite_eq_right he] at hne2 ⊢; omega
                exact hlt2
              · rw [Function.update_of_ne ha, Function.update_of_ne hb]
                exact (s.orderEmbOfFin hs).strictMono hab
        rw [hupd2, ← hA _ hcard]
    calc ∑ j ∈ s, slotSignFin8 j * (B.alternatingFormCoeffs 4) a (insert (partnerFin8 j) (s.erase j))
        = ∑ j ∈ Finset.univ.image (s.orderEmbOfFin hs),
            slotSignFin8 j * (B.alternatingFormCoeffs 4) a (insert (partnerFin8 j) (s.erase j)) := by
          rw [Finset.image_orderEmbOfFin_univ]
      _ = ∑ i : Fin 4, slotSignFin8 (s.orderEmbOfFin hs i) *
            (B.alternatingFormCoeffs 4) a (insert (partnerFin8 (s.orderEmbOfFin hs i)) (s.erase (s.orderEmbOfFin hs i))) :=
          Finset.sum_image (fun a _ b _ hab => (s.orderEmbOfFin hs).strictMono.injective hab)
      _ = ∑ i : Fin 4, a (Function.update (B ∘ s.orderEmbOfFin hs) i
            (J (B (s.orderEmbOfFin hs i)))) :=
          Finset.sum_congr rfl (fun i _ => hterm i)
      _ = 0 := hΘ _

/-- Primitivity in frame components: delete-a-partner-pair sums vanish. -/
theorem prim_rel [FiniteDimensional ℝ V] (B : OrthonormalBasis (Fin 8) ℝ V) (J : AlmostComplexStructure V)
    (hJ : ∀ u w : V, ⟪J u, J w⟫ = ⟪u, w⟫)
    (hJb : ∀ j : Fin 8, J (B j) = slotSignFin8 j • B (partnerFin8 j))
    (a : V [⋀^Fin 4]→L[ℝ] ℝ)
    (hprim : pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (alternatingFormEquiv V 2 J.kahlerForm) a = 0) :
    ∀ (S : Finset (Fin 8)) (_hS : S.card = 6),
      ∑ i ∈ Finset.univ.filter (fun i => pairFinset i ⊆ S),
        (B.alternatingFormCoeffs 4) a (S \ pairFinset i) = 0 := by
    set A : Finset (Fin 8) → ℝ := (B.alternatingFormCoeffs 4) a with hAdef
    have hA : ∀ (t : Finset (Fin 8)) (ht : t.card = 4),
        A t = a (B ∘ t.orderEmbOfFin ht) := by
      intro t ht
      exact B.alternatingFormCoeffs_apply _ ⟨t, ht⟩
    set ω := alternatingFormEquiv V 2 J.kahlerForm with hωdef
    have hωval : ∀ u w : V, ω ![u, w] = ⟪J u, w⟫ := by
      intro u w
      rw [hωdef, alternatingFormEquiv_apply, AlmostComplexStructure.inner_kahlerForm_ιMulti hJ]
    have henum_image : ∀ {m k : ℕ} (S : Finset (Fin 8)) (hS : S.card = m)
        (t : Finset (Fin m)) (ht : t.card = k),
        (S.orderEmbOfFin hS) ∘ (t.orderEmbOfFin ht) =
          (t.image (S.orderEmbOfFin hS)).orderEmbOfFin
            (by rw [Finset.card_image_of_injective _
              (S.orderEmbOfFin hS).strictMono.injective, ht]) := by
      intro m k S hS t ht
      apply Finset.orderEmbOfFin_unique
      · intro x
        exact Finset.mem_image.mpr ⟨t.orderEmbOfFin ht x, Finset.orderEmbOfFin_mem _ _ x, rfl⟩
      · exact (S.orderEmbOfFin hS).strictMono.comp (t.orderEmbOfFin ht).strictMono
    have htuple2 : ∀ (J' : Finset (Fin 8)) (hJ' : J'.card = 2) (φ : V [⋀^Fin 2]→L[ℝ] ℝ),
        φ (B ∘ J'.orderEmbOfFin hJ') =
          φ ![B (J'.orderEmbOfFin hJ' 0), B (J'.orderEmbOfFin hJ' 1)] := by
      intro J' hJ' φ
      congr 1
      funext i
      fin_cases i <;> rfl
    have hωenum2 : ∀ (J' : Finset (Fin 8)) (hJ' : J'.card = 2),
        ω (B ∘ J'.orderEmbOfFin hJ') =
          slotSignFin8 (J'.orderEmbOfFin hJ' 0) *
            (if partnerFin8 (J'.orderEmbOfFin hJ' 0) = J'.orderEmbOfFin hJ' 1 then 1 else 0) := by
      intro J' hJ'
      rw [htuple2 J' hJ' ω, hωval, hJb]
      simp [inner_smul_left, orthonormal_iff_ite.mp B.orthonormal]
    have hdiv : ∀ (i : Fin 4) (x : Fin 8), x ∈ pairFinset i → x.val / 2 = i.val := by
      intro i x hx
      rw [mem_pairFinset] at hx
      rcases hx with rfl | rfl
      · show (2 * i.val) / 2 = i.val; omega
      · show (2 * i.val + 1) / 2 = i.val; omega
    have hpairdisj : ∀ {a b : Fin 4}, a ≠ b → Disjoint (pairFinset a) (pairFinset b) := by
      intro a b hab
      rw [Finset.disjoint_left]
      intro x hxa hxb
      exact hab (Fin.ext ((hdiv a x hxa).symm.trans (hdiv b x hxb)))
    have hmem_pair : ∀ (i : Fin 4) (x : Fin 8), x ∈ pairFinset i ↔ x.val / 2 = i.val := by
      intro i x
      constructor
      · exact hdiv i x
      · intro h
        rw [mem_pairFinset]
        by_cases hx2 : x.val % 2 = 0
        · refine Or.inl (Fin.ext ?_)
          show x.val = 2 * i.val
          omega
        · refine Or.inr (Fin.ext ?_)
          show x.val = 2 * i.val + 1
          omega
    have hslot : ∀ (i : Fin 4) (h : 2 * i.val < 8), slotSignFin8 ⟨2 * i.val, h⟩ = 1 := by
      intro i h
      exact slotSignFin8_even i
    have hpartner : ∀ (i : Fin 4) (h : 2 * i.val < 8) (h' : 2 * i.val + 1 < 8),
        partnerFin8 ⟨2 * i.val, h⟩ = ⟨2 * i.val + 1, h'⟩ := by
      intro i h h'
      exact partnerFin8_even i
    have h0pair : ∀ (i : Fin 4) (hJ : (pairFinset i).card = 2),
        (pairFinset i).orderEmbOfFin hJ 0 = ⟨2 * i.val, by have h := i.isLt; omega⟩ := by
      intro i hJ
      apply (Finset.orderEmbOfFin_eq_iff _ _ 0 _).mpr
      refine ⟨Finset.mem_insert_self _ _, ?_⟩
      show (Finset.filter (fun y => y < ⟨2 * i.val, by have h := i.isLt; omega⟩)
        (pairFinset i)).card = 0
      rw [Finset.card_eq_zero]
      ext y
      constructor
      · intro hy
        obtain ⟨hymem, hylt⟩ := Finset.mem_filter.mp hy
        rw [mem_pairFinset] at hymem
        rcases hymem with rfl | rfl
        · exact absurd hylt (lt_irrefl _)
        · have hv : (2 * i.val + 1) < 2 * i.val := hylt
          exact absurd hv (by omega)
      · intro hy
        exact absurd hy (Finset.notMem_empty y)
    have h1pair : ∀ (i : Fin 4) (hJ : (pairFinset i).card = 2),
        (pairFinset i).orderEmbOfFin hJ 1 = ⟨2 * i.val + 1, by have h := i.isLt; omega⟩ := by
      intro i hJ
      apply (Finset.orderEmbOfFin_eq_iff _ _ 1 _).mpr
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      show (Finset.filter (fun y => y < ⟨2 * i.val + 1, by have h := i.isLt; omega⟩)
        (pairFinset i)).card = 1
      have hset : Finset.filter (fun y => y < ⟨2 * i.val + 1, by have h := i.isLt; omega⟩)
          (pairFinset i) = {⟨2 * i.val, by have h := i.isLt; omega⟩} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_singleton]
        rw [mem_pairFinset]
        constructor
        · rintro ⟨rfl | rfl, hlt⟩
          · rfl
          · have hv : (2 * i.val + 1) < 2 * i.val + 1 := hlt
            exact absurd hv (by omega)
        · intro hy
          subst hy
          refine ⟨?_, ?_⟩
          · exact Or.inl rfl
          · show 2 * i.val < 2 * i.val + 1
            omega
      rw [hset, Finset.card_singleton]
    have hωpair1 : ∀ (i : Fin 4) (hJ : (pairFinset i).card = 2),
        ω (B ∘ (pairFinset i).orderEmbOfFin hJ) = 1 := by
      intro i hJ
      rw [htuple2 _ hJ ω, hωval, hJb, h0pair i hJ, h1pair i hJ, hslot,
        hpartner i _ (by have h := i.isLt; omega)]
      simp
    have hJpair : ∀ (J' : Finset (Fin 8)) (hJ' : J'.card = 2),
        partnerFin8 (J'.orderEmbOfFin hJ' 0) = J'.orderEmbOfFin hJ' 1 →
        ∃ i : Fin 4, J' = pairFinset i := by
      intro J' hJ' hpar
      set j0 := J'.orderEmbOfFin hJ' 0 with hj0def
      set j1 := J'.orderEmbOfFin hJ' 1 with hj1def
      have hlt : j0 < j1 := (J'.orderEmbOfFin hJ').strictMono (by decide)
      have heven : j0.val % 2 = 0 := by
        by_contra hodd
        have hv := congrArg Fin.val hpar
        rw [partnerFin8_val, ite_eq_right hodd] at hv
        have hltv : j0.val < j1.val := hlt
        omega
      obtain ⟨i0, hi0⟩ : ∃ i : Fin 4, j0 = ⟨2 * i.val, by have h := i.isLt; omega⟩ :=
        ⟨⟨j0.val / 2, by have h := j0.isLt; omega⟩, Fin.ext (by
          show j0.val = 2 * (j0.val / 2); omega)⟩
      have hj1 : j1 = ⟨2 * i0.val + 1, by have h := i0.isLt; omega⟩ := by
        have e1 : partnerFin8 j0 = ⟨2 * i0.val + 1, by have h := i0.isLt; omega⟩ := by
          rw [hi0]; exact partnerFin8_even i0
        rw [← hpar]; exact e1
      refine ⟨i0, ?_⟩
      have h1 : Finset.univ.image (J'.orderEmbOfFin hJ') = J' :=
        Finset.image_orderEmbOfFin_univ J' hJ'
      have h2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [h2] at h1
      have hJ2 : J' = {j0, j1} := by
        simpa [Finset.image_insert, Finset.image_singleton, ← hj0def, ← hj1def] using h1.symm
      ext x
      simp only [hJ2, Finset.mem_insert, Finset.mem_singleton, hi0, hj1, mem_pairFinset]
    intro S hS
    set enumS := S.orderEmbOfFin hS with henumSdef
    have hinjS : Function.Injective enumS := (S.orderEmbOfFin hS).strictMono.injective
    have hexp := pairedWedge_apply_eq_sum (B := B) (w := enumS) ω a
    set F2 : Finset (Fin 6) → ℝ := fun t =>
      if h : t.card = 2 then
        ((Set.powersetCard.sign ⟨t, h⟩).val : ℝ) *
          ω (B ∘ enumS ∘ t.orderEmbOfFin h) *
          a (B ∘ enumS ∘ tᶜ.orderEmbOfFin
            (by simp [Finset.card_compl, h])) else 0 with hF2def
    have hm2 : 4 + 2 = Fintype.card (Fin 6) := by simp
    have hsumconv2 : (∑ t : Set.powersetCard (Fin 6) 2,
        ((Set.powersetCard.sign t).val : ℝ) *
          ω (B ∘ enumS ∘ t.val.orderEmbOfFin t.prop) *
          a (B ∘ enumS ∘ (Set.powersetCard.compl hm2 t).val.orderEmbOfFin
            (Set.powersetCard.compl hm2 t).prop)) =
        ∑ t ∈ Finset.powersetCard 2 Finset.univ, F2 t := by
      have hbij : (∑ t ∈ Finset.powersetCard 2 Finset.univ, F2 t) =
          ∑ t : Set.powersetCard (Fin 6) 2, F2 t.val :=
        Finset.sum_bij' (i := fun t ht => (⟨t, (Finset.mem_powersetCard.mp ht).2⟩ :
            Set.powersetCard (Fin 6) 2))
          (j := fun t _ => t.val)
          (fun t ht => Finset.mem_univ _)
          (fun t _ => by
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, t.prop⟩)
          (fun t ht => rfl) (fun t _ => rfl) (fun t ht => rfl)
      rw [hbij]
      apply Finset.sum_congr rfl
      intro t _
      simp only [hF2def]
      rw [dite_eq_left (show (t.val).card = 2 from t.prop)]
      have hΩeq : (Set.powersetCard.compl hm2 t).val.orderEmbOfFin
            (Set.powersetCard.compl hm2 t).prop =
          (t.val)ᶜ.orderEmbOfFin
            (by simp [Finset.card_compl, show (t.val).card = 2 from t.prop]) :=
        Finset.orderEmbOfFin.congr_simp _ _ (Set.powersetCard.coe_compl) _
      rw [hΩeq]
    set tOf2 : Fin 4 → Finset (Fin 6) :=
      fun i => Finset.univ.filter (fun pos => enumS pos ∈ pairFinset i) with htOf2def
    have himage_pair2 : ∀ i : Fin 4, pairFinset i ⊆ S →
        (tOf2 i).image enumS = pairFinset i := by
      intro i hi
      ext y
      constructor
      · intro hy
        obtain ⟨pos, hpos, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hpos).2
      · intro hy
        have hyS : y ∈ S := hi hy
        have hrange : y ∈ Set.range enumS := by
          rw [henumSdef, Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr hyS
        obtain ⟨pos, hpos⟩ := hrange
        exact Finset.mem_image.mpr ⟨pos,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpos]; exact hy⟩, hpos⟩
    have himage_sdiff2 : ∀ i : Fin 4, pairFinset i ⊆ S →
        ((tOf2 i)ᶜ).image enumS = S \ pairFinset i := by
      intro i hi
      ext y
      constructor
      · intro hy
        obtain ⟨pos, hpos, rfl⟩ := Finset.mem_image.mp hy
        rw [Finset.mem_sdiff]
        refine ⟨Finset.orderEmbOfFin_mem S hS pos, fun hmem => ?_⟩
        have hpos2 : pos ∉ tOf2 i := Finset.mem_compl.mp hpos
        exact hpos2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      · intro hy
        rw [Finset.mem_sdiff] at hy
        have hrange : y ∈ Set.range enumS := by
          rw [henumSdef, Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr hy.1
        obtain ⟨pos, hpos⟩ := hrange
        refine Finset.mem_image.mpr ⟨pos, ?_, hpos⟩
        rw [Finset.mem_compl]
        intro hmem
        exact hy.2 (by rw [← hpos]; exact (Finset.mem_filter.mp hmem).2)
    have hfiltercard2 : ∀ i : Fin 4, pairFinset i ⊆ S → (tOf2 i).card = 2 := by
      intro i hi
      have hcard1 : (tOf2 i).card = ((tOf2 i).image enumS).card :=
        (Finset.card_image_of_injective _ hinjS).symm
      rw [hcard1, himage_pair2 i hi, card_pairFinset]
    have hcard_sdiff2 : ∀ i : Fin 4, pairFinset i ⊆ S → (S \ pairFinset i).card = 4 := by
      intro i hi
      have hcs := Finset.card_sdiff (s := pairFinset i) (t := S)
      rw [Finset.inter_eq_left.mpr hi, card_pairFinset, hS] at hcs
      omega
    have henum_pair2 : ∀ (i : Fin 4) (hi : pairFinset i ⊆ S)
        (ht : (tOf2 i).card = 2),
        enumS ∘ (tOf2 i).orderEmbOfFin ht =
          (pairFinset i).orderEmbOfFin (card_pairFinset i) := by
      intro i hi ht
      calc enumS ∘ (tOf2 i).orderEmbOfFin ht
          = ((tOf2 i).image enumS).orderEmbOfFin
              (by rw [Finset.card_image_of_injective _ hinjS, ht]) :=
            henum_image S hS _ ht
        _ = (pairFinset i).orderEmbOfFin (card_pairFinset i) :=
            congrArg DFunLike.coe (Finset.orderEmbOfFin.congr_simp _ _ (himage_pair2 i hi) _)
    have henum_sdiff2 : ∀ (i : Fin 4) (hi : pairFinset i ⊆ S)
        (ht : ((tOf2 i)ᶜ).card = 4),
        enumS ∘ ((tOf2 i)ᶜ).orderEmbOfFin ht =
          (S \ pairFinset i).orderEmbOfFin (hcard_sdiff2 i hi) := by
      intro i hi ht
      calc enumS ∘ ((tOf2 i)ᶜ).orderEmbOfFin ht
          = (((tOf2 i)ᶜ).image enumS).orderEmbOfFin
              (by rw [Finset.card_image_of_injective _ hinjS, ht]) :=
            henum_image S hS _ ht
        _ = (S \ pairFinset i).orderEmbOfFin (hcard_sdiff2 i hi) :=
            congrArg DFunLike.coe (Finset.orderEmbOfFin.congr_simp _ _ (himage_sdiff2 i hi) _)
    have hε2 : ∀ (i : Fin 4) (hi : pairFinset i ⊆ S)
        (ht : (tOf2 i).card = 2),
        ((Set.powersetCard.sign ⟨tOf2 i, ht⟩).val : ℝ) = 1 := by
      intro i hi ht
      set b : Fin 8 := ⟨2 * i.val, by have h := i.isLt; omega⟩ with hbdef
      set a1 : Fin 8 := ⟨2 * i.val + 1, by have h := i.isLt; omega⟩ with ha1def
      have hbmem : b ∈ S := hi (by rw [mem_pairFinset]; exact Or.inl rfl)
      have hamem : a1 ∈ S := hi (by rw [mem_pairFinset]; exact Or.inr rfl)
      obtain ⟨p0, hp0⟩ : ∃ p0 : Fin 6, enumS p0 = b := by
        have hrange : b ∈ Set.range enumS := by
          rw [henumSdef, Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr hbmem
        obtain ⟨p0, hp0⟩ := hrange
        exact ⟨p0, hp0⟩
      have hcard0 : (S.filter (fun y => y < b)).card = p0.val := by
        have h := Finset.card_filter_lt_orderEmbOfFin S hS p0
        rw [show S.orderEmbOfFin hS p0 = b from hp0] at h
        exact h
      have hcardlt : (S.filter (fun y => y < a1)).card = p0.val + 1 := by
        have hset : S.filter (fun y => y < a1) = insert b (S.filter (fun y => y < b)) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_insert]
          have hbv : b.val = 2 * i.val := rfl
          have hav : a1.val = 2 * i.val + 1 := rfl
          constructor
          · rintro ⟨hy1, hy2⟩
            have hyv : y.val < 2 * i.val + 1 := by
              have h2 : y.val < a1.val := hy2
              rw [hav] at h2
              exact h2
            by_cases hy3 : y.val = 2 * i.val
            · exact Or.inl (Fin.ext hy3)
            · exact Or.inr ⟨hy1, by omega⟩
          · rintro (rfl | ⟨hy1, hy2⟩)
            · exact ⟨hbmem, by
                show b.val < a1.val
                rw [hbv, hav]; omega⟩
            · exact ⟨hy1, by
                have h2 : y.val < b.val := hy2
                rw [hbv] at h2
                show y.val < a1.val
                rw [hav]; omega⟩
        rw [hset, Finset.card_insert_of_notMem (by
          intro hb1
          exact lt_irrefl _ (Finset.mem_filter.mp hb1).2), hcard0]
      have hp1lt : p0.val + 1 < 6 := by
        have hle : (S.filter (fun y => y < a1)).card ≤ 5 := by
          have hsub2 : S.filter (fun y => y < a1) ⊆ S.erase a1 := by
            intro y hy
            rw [Finset.mem_erase]
            refine ⟨fun hyv => ?_, (Finset.mem_filter.mp hy).1⟩
            have h2 := (Finset.mem_filter.mp hy).2
            rw [hyv] at h2
            exact lt_irrefl _ h2
          calc (S.filter (fun y => y < a1)).card ≤ (S.erase a1).card :=
                Finset.card_le_card hsub2
            _ = 5 := by
                have h3 := Finset.card_erase_of_mem hamem
                rw [hS] at h3
                omega
        omega
      set p1 : Fin 6 := ⟨p0.val + 1, hp1lt⟩ with hp1def
      have hp1 : enumS p1 = a1 := by
        have h := (Finset.orderEmbOfFin_eq_iff S hS p1 a1).mpr ⟨hamem, hcardlt⟩
        exact h
      have hfiltereq : tOf2 i = {p0, p1} := by
        ext x
        simp only [htOf2def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hx
          rw [mem_pairFinset] at hx
          rcases hx with hx | hx
          · exact Or.inl (hinjS (hx.trans hp0.symm))
          · exact Or.inr (hinjS (hx.trans hp1.symm))
        · rintro (rfl | rfl)
          · rw [hp0]; exact mem_pairFinset.mpr (Or.inl rfl)
          · rw [hp1]; exact mem_pairFinset.mpr (Or.inr rfl)
      have hSumFilter2 : (∑ x ∈ tOf2 i, x.val) = 2 * p0.val + 1 := by
        have hsum2 : (∑ x ∈ ({p0, p1} : Finset (Fin 6)), x.val) =
            p0.val + p1.val :=
          Finset.sum_pair (f := fun x : Fin 6 => x.val) (Fin.ne_of_val_ne (by
            intro h
            have hv : p0.val = p0.val + 1 := h
            omega))
        rw [hfiltereq]
        exact hsum2.trans (by
          show p0.val + (p0.val + 1) = 2 * p0.val + 1
          omega)
      have hSumP : (∑ x ∈ (⟨tOf2 i, ht⟩ : Set.powersetCard (Fin 6) 2).val, (↑x : ℕ)) =
          2 * p0.val + 1 := hSumFilter2
      have hEeven : Even ((∑ x ∈ (⟨tOf2 i, ht⟩ : Set.powersetCard (Fin 6) 2).val,
          (↑x : ℕ)) - 2 * (2 - 1) / 2) := by
        refine ⟨p0.val, ?_⟩
        omega
      rw [Set.powersetCard.sign_fin]
      calc (((-1 : ℤˣ) ^ ((∑ x ∈ tOf2 i, x.val) - 2 * (2 - 1) / 2)).val : ℝ)
          = (-1 : ℝ) ^ ((∑ x ∈ tOf2 i, x.val) - 2 * (2 - 1) / 2) := by
            simp [Units.val_pow_eq_pow_val]
        _ = 1 := Even.neg_one_pow hEeven
    have htermval2 : ∀ i ∈ Finset.univ.filter (fun i => pairFinset i ⊆ S),
        F2 (tOf2 i) = A (S \ pairFinset i) := by
      intro i hi
      have hi2 : pairFinset i ⊆ S := (Finset.mem_filter.mp hi).2
      have hW : ω (B ∘ enumS ∘ (tOf2 i).orderEmbOfFin (hfiltercard2 i hi2)) = 1 := by
        show ω (B ∘ (enumS ∘ (tOf2 i).orderEmbOfFin (hfiltercard2 i hi2))) = 1
        rw [henum_pair2 i hi2 (hfiltercard2 i hi2)]
        exact hωpair1 i _
      have hA2 : ∀ ht : ((tOf2 i)ᶜ).card = 4,
          a (B ∘ enumS ∘ ((tOf2 i)ᶜ).orderEmbOfFin ht) = A (S \ pairFinset i) := by
        intro ht
        show a (B ∘ (enumS ∘ ((tOf2 i)ᶜ).orderEmbOfFin ht)) = A (S \ pairFinset i)
        rw [henum_sdiff2 i hi2 ht, ← hA _ (hcard_sdiff2 i hi2)]
      simp only [hF2def]
      rw [dite_eq_left (hfiltercard2 i hi2), hε2 i hi2 (hfiltercard2 i hi2), hW, hA2]
      simp
    have hzero2 : ∀ t ∈ Finset.powersetCard 2 Finset.univ,
        t ∉ (Finset.univ.filter (fun i => pairFinset i ⊆ S)).image tOf2 → F2 t = 0 := by
      intro t ht htmem
      simp only [hF2def]
      rw [dite_eq_left (Finset.mem_powersetCard.mp ht).2]
      have hΩ0 : ∀ hp : t.card = 2, ω (B ∘ enumS ∘ t.orderEmbOfFin hp) = 0 := by
        intro hp
        show ω (B ∘ (enumS ∘ t.orderEmbOfFin hp)) = 0
        rw [henum_image S hS t hp, hωenum2 _ (by
          rw [Finset.card_image_of_injective _ hinjS, hp])]
        rw [ite_eq_right (by
          intro hpar
          obtain ⟨i, hiJ⟩ := hJpair _ _ hpar
          apply htmem
          have hpairsub : pairFinset i ⊆ S := by
            rw [← hiJ]
            intro y hy
            obtain ⟨pos, hposmem, rfl⟩ := Finset.mem_image.mp hy
            exact Finset.orderEmbOfFin_mem S hS pos
          have hteq : t = tOf2 i := by
            ext pos
            simp only [htOf2def, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hpos
              have himg : enumS pos ∈ t.image enumS :=
                Finset.mem_image.mpr ⟨pos, hpos, rfl⟩
              rwa [hiJ] at himg
            · intro hpos
              have himg : enumS pos ∈ t.image enumS := by
                rw [hiJ]; exact hpos
              obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp himg
              have hqp : q = pos := hinjS hqeq
              rwa [hqp] at hq
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpairsub⟩,
            hteq.symm⟩)]
        rw [mul_zero]
      rw [hΩ0]
      simp
    have hinj_tOf2 : ∀ i ∈ Finset.univ.filter (fun i => pairFinset i ⊆ S),
        ∀ j ∈ Finset.univ.filter (fun i => pairFinset i ⊆ S),
        tOf2 i = tOf2 j → i = j := by
      intro i hi j hj hij
      have hpaireq : pairFinset i = pairFinset j := by
        rw [← himage_pair2 i (Finset.mem_filter.mp hi).2,
          ← himage_pair2 j (Finset.mem_filter.mp hj).2, hij]
      have hmem : (⟨2 * i.val, by have h := i.isLt; omega⟩ : Fin 8) ∈ pairFinset j := by
        rw [← hpaireq]
        exact mem_pairFinset.mpr (Or.inl rfl)
      rw [mem_pairFinset] at hmem
      rcases hmem with h | h
      · exact Fin.ext (by
          have hv : 2 * i.val = 2 * j.val := congrArg Fin.val h
          omega)
      · have hv : 2 * i.val = 2 * j.val + 1 := congrArg Fin.val h
        exact absurd hv (by omega)
    symm
    calc (0 : ℝ) = pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ω a (B ∘ enumS) := by
          rw [hprim]
          simp
      _ = ∑ t ∈ Finset.powersetCard 2 Finset.univ, F2 t := hexp.trans hsumconv2
      _ = ∑ t ∈ (Finset.univ.filter (fun i => pairFinset i ⊆ S)).image tOf2, F2 t :=
          (Finset.sum_subset (fun t ht => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, hfiltercard2 i (Finset.mem_filter.mp hi).2⟩)
            (fun t ht ht2 => hzero2 t ht ht2)).symm
      _ = ∑ i ∈ Finset.univ.filter (fun i => pairFinset i ⊆ S), F2 (tOf2 i) :=
          Finset.sum_image (fun i hi j hj hij => hinj_tOf2 i hi j hj hij)
      _ = ∑ i ∈ Finset.univ.filter (fun i => pairFinset i ⊆ S), A (S \ pairFinset i) :=
          Finset.sum_congr rfl (fun i hi => htermval2 i hi)

/-- Flip one coordinate of a `Bool^4` transversal. -/
def bool4Flip (α : Fin 4 → Bool) (i : Fin 4) : Fin 4 → Bool :=
  Function.update α i (!α i)

/-- The theta operator on functions of a `Bool^4` transversal, weighted by `σ`. -/
def bool4T (σ : Fin 4 → Bool → ℝ) (g : (Fin 4 → Bool) → ℝ) :
    (Fin 4 → Bool) → ℝ :=
  fun α => ∑ i, σ i (α i) * g (bool4Flip α i)

/-- The ordered two-flip theta operator on functions of a `Bool^4` transversal. -/
def bool4E2 (σ : Fin 4 → Bool → ℝ) (g : (Fin 4 → Bool) → ℝ) :
    (Fin 4 → Bool) → ℝ :=
  fun α => ∑ i, ∑ j, (if j ≠ i then
    σ i (α i) * σ j (α j) * g (bool4Flip (bool4Flip α i) j) else 0)

/-- Unfolding equation for `bool4T`. -/
theorem bool4T_apply (σ : Fin 4 → Bool → ℝ) (g : (Fin 4 → Bool) → ℝ) (α : Fin 4 → Bool) :
    bool4T σ g α = ∑ i, σ i (α i) * g (bool4Flip α i) := by rfl

/-- Unfolding equation for `bool4E2`. -/
theorem bool4E2_apply (σ : Fin 4 → Bool → ℝ) (g : (Fin 4 → Bool) → ℝ) (α : Fin 4 → Bool) :
    bool4E2 σ g α = ∑ i, ∑ j, (if j ≠ i then
      σ i (α i) * σ j (α j) * g (bool4Flip (bool4Flip α i) j) else 0) := by rfl

/-- The complement operator on functions of a `Bool^4` transversal, weighted by the
product of the sign weights. -/
def bool4P (σ : Fin 4 → Bool → ℝ) (g : (Fin 4 → Bool) → ℝ) :
    (Fin 4 → Bool) → ℝ :=
  fun α => (∏ i, σ i (α i)) * g (fun i => !α i)

/-- Unfolding equation for `bool4P`. -/
theorem bool4P_apply (σ : Fin 4 → Bool → ℝ) (g : (Fin 4 → Bool) → ℝ) (α : Fin 4 → Bool) :
    bool4P σ g α = (∏ i, σ i (α i)) * g (fun i => !α i) := by rfl

lemma bool4Flip_apply_self (α : Fin 4 → Bool) (i : Fin 4) :
    bool4Flip α i i = !α i := by
  show Function.update α i (!α i) i = !α i
  exact Function.update_self i (!α i) α

lemma bool4Flip_apply_of_ne {α : Fin 4 → Bool} {i j : Fin 4} (h : j ≠ i) :
    bool4Flip α i j = α j := by
  show Function.update α i (!α i) j = α j
  exact Function.update_of_ne h (!α i) α

lemma bool4Flip_bool4Flip_self (α : Fin 4 → Bool) (i : Fin 4) :
    bool4Flip (bool4Flip α i) i = α := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [bool4Flip_apply_self, bool4Flip_apply_self, Bool.not_not]
  · rw [bool4Flip_apply_of_ne hj, bool4Flip_apply_of_ne hj]

lemma bool4Flip_comm {α : Fin 4 → Bool} {i j : Fin 4} (hij : i ≠ j) :
    bool4Flip (bool4Flip α i) j = bool4Flip (bool4Flip α j) i := by
  funext k
  by_cases hkj : k = j <;> by_cases hki : k = i
  · exact absurd (hkj.symm.trans hki).symm hij
  · simp [bool4Flip, Function.update_apply, hkj, Ne.symm hij]
  · simp [bool4Flip, Function.update_apply, hki, hij]
  · simp [bool4Flip, Function.update_apply, hkj, hki]

/-- The square of the theta operator is `-4` plus the two-flip operator. -/
theorem bool4T_sq (σ : Fin 4 → Bool → ℝ)
    (hσnot : ∀ i b, σ i (!b) = -σ i b) (hσsq : ∀ i b, σ i b * σ i b = 1)
    (g : (Fin 4 → Bool) → ℝ) (α : Fin 4 → Bool) :
    bool4T σ (bool4T σ g) α = -4 * g α + bool4E2 σ g α := by
  have herase : ∀ i : Fin 4,
      (∑ j ∈ Finset.univ.erase i, σ j (bool4Flip α i j) *
        g (bool4Flip (bool4Flip α i) j))
      = ∑ j, (if j ≠ i then σ j (α j) * g (bool4Flip (bool4Flip α i) j) else 0) := by
    intro i
    rw [← Finset.filter_ne', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j = i
    · subst hji
      simp
    · rw [ite_eq_left hji, ite_eq_left hji, bool4Flip_apply_of_ne hji]
  have hinner : ∀ i : Fin 4, (∑ j, σ j (bool4Flip α i j) *
        g (bool4Flip (bool4Flip α i) j))
      = -σ i (α i) * g α + ∑ j, (if j ≠ i then
          σ j (α j) * g (bool4Flip (bool4Flip α i) j) else 0) := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), herase i]
    congr 1
    rw [bool4Flip_apply_self, hσnot, bool4Flip_bool4Flip_self]
  have hdiag : ∀ i : Fin 4, σ i (α i) * (-σ i (α i) * g α) = -g α := by
    intro i
    rw [← mul_assoc, mul_neg, neg_mul, hσsq i (α i), one_mul]
  calc bool4T σ (bool4T σ g) α
      = ∑ i, σ i (α i) * (∑ j, σ j (bool4Flip α i j) *
          g (bool4Flip (bool4Flip α i) j)) := rfl
    _ = ∑ i, σ i (α i) * (-σ i (α i) * g α + ∑ j, (if j ≠ i then
          σ j (α j) * g (bool4Flip (bool4Flip α i) j) else 0)) :=
        Finset.sum_congr rfl (fun i _ => by rw [hinner i])
    _ = (∑ i, σ i (α i) * (-σ i (α i) * g α)) + ∑ i, ∑ j, (if j ≠ i then
          σ i (α i) * σ j (α j) * g (bool4Flip (bool4Flip α i) j) else 0) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_zero,
          mul_assoc]
    _ = -4 * g α + bool4E2 σ g α := by
        congr 1
        simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-- The square of the two-flip operator is `24 - 8 E2 + 24 P`. -/
theorem bool4E2_sq (σ : Fin 4 → Bool → ℝ)
    (hσnot : ∀ i b, σ i (!b) = -σ i b) (hσsq : ∀ i b, σ i b * σ i b = 1)
    (g : (Fin 4 → Bool) → ℝ) (α : Fin 4 → Bool) :
    bool4E2 σ (bool4E2 σ g) α
      = 24 * g α - 8 * bool4E2 σ g α + 24 * bool4P σ g α := by
  have hσsq' : ∀ i : Fin 4, σ i (α i) ^ 2 = 1 := fun i => by
    rw [sq]
    exact hσsq i (α i)
  have hσflip : ∀ (β : Fin 4 → Bool) (i j : Fin 4),
      σ j (bool4Flip β i j) = if j = i then -σ j (β j) else σ j (β j) := by
    intro β i j
    by_cases h : j = i
    · subst h
      rw [ite_eq_left rfl, bool4Flip_apply_self, hσnot]
    · rw [ite_eq_right h, bool4Flip_apply_of_ne h]
  have hcompl : (fun i => !α i)
      = bool4Flip (bool4Flip (bool4Flip (bool4Flip α 0) 1) 2) 3 := by
    funext k
    fin_cases k <;> simp [bool4Flip]
  have hcomm01 : ∀ β : Fin 4 → Bool,
      bool4Flip (bool4Flip β 0) 1 = bool4Flip (bool4Flip β 1) 0 :=
    fun β => bool4Flip_comm (by decide)
  have hcomm02 : ∀ β : Fin 4 → Bool,
      bool4Flip (bool4Flip β 0) 2 = bool4Flip (bool4Flip β 2) 0 :=
    fun β => bool4Flip_comm (by decide)
  have hcomm03 : ∀ β : Fin 4 → Bool,
      bool4Flip (bool4Flip β 0) 3 = bool4Flip (bool4Flip β 3) 0 :=
    fun β => bool4Flip_comm (by decide)
  have hcomm12 : ∀ β : Fin 4 → Bool,
      bool4Flip (bool4Flip β 1) 2 = bool4Flip (bool4Flip β 2) 1 :=
    fun β => bool4Flip_comm (by decide)
  have hcomm13 : ∀ β : Fin 4 → Bool,
      bool4Flip (bool4Flip β 1) 3 = bool4Flip (bool4Flip β 3) 1 :=
    fun β => bool4Flip_comm (by decide)
  have hcomm23 : ∀ β : Fin 4 → Bool,
      bool4Flip (bool4Flip β 2) 3 = bool4Flip (bool4Flip β 3) 2 :=
    fun β => bool4Flip_comm (by decide)
  have hidem0 : ∀ β : Fin 4 → Bool, bool4Flip (bool4Flip β 0) 0 = β :=
    fun β => bool4Flip_bool4Flip_self β 0
  have hidem1 : ∀ β : Fin 4 → Bool, bool4Flip (bool4Flip β 1) 1 = β :=
    fun β => bool4Flip_bool4Flip_self β 1
  have hidem2 : ∀ β : Fin 4 → Bool, bool4Flip (bool4Flip β 2) 2 = β :=
    fun β => bool4Flip_bool4Flip_self β 2
  have hidem3 : ∀ β : Fin 4 → Bool, bool4Flip (bool4Flip β 3) 3 = β :=
    fun β => bool4Flip_bool4Flip_self β 3
  simp [bool4E2, bool4P, Fin.sum_univ_four, Fin.prod_univ_four, hσflip, hcompl,
    hcomm01, hcomm02, hcomm03, hcomm12, hcomm13, hcomm23, hidem0, hidem1, hidem2,
    hidem3]
  ring_nf
  simp only [hσsq']
  ring

/-- **The complement relation for `Bool^4` transversals.** If `f` satisfies the theta
equations for all transversals, then `f` at the complementary transversal is the product
of the sign weights times `f` at the transversal. -/
private theorem bool4_theta_complement (f : (Fin 4 → Bool) → ℝ) (σ : Fin 4 → Bool → ℝ)
    (hσnot : ∀ i b, σ i (!b) = -σ i b) (hσsq : ∀ i b, σ i b * σ i b = 1)
    (hE : ∀ α : Fin 4 → Bool, ∑ i, σ i (α i) * f (bool4Flip α i) = 0)
    (α : Fin 4 → Bool) :
    f (fun i => !α i) = (∏ i, σ i (α i)) * f α := by
  have hTT0 : ∀ β : Fin 4 → Bool, bool4T σ (bool4T σ f) β = 0 := by
    intro β
    show (∑ i, σ i (β i) * bool4T σ f (bool4Flip β i)) = 0
    simp [bool4T, hE]
  have hE2 : ∀ β : Fin 4 → Bool, bool4E2 σ f β = 4 * f β := by
    intro β
    have h := bool4T_sq σ hσnot hσsq f β
    rw [hTT0 β] at h
    linarith
  have hE2E2 : bool4E2 σ (bool4E2 σ f) α = 4 * bool4E2 σ f α := by
    show (∑ i, ∑ j, (if j ≠ i then σ i (α i) * σ j (α j) *
      bool4E2 σ f (bool4Flip (bool4Flip α i) j) else 0))
      = 4 * ∑ i, ∑ j, (if j ≠ i then σ i (α i) * σ j (α j) *
          f (bool4Flip (bool4Flip α i) j) else 0)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : j ≠ i
    · rw [ite_eq_left hij, ite_eq_left hij, hE2]
      ring
    · rw [ite_eq_right hij, ite_eq_right hij, mul_zero]
  have hP : bool4P σ f α = f α := by
    have h := bool4E2_sq σ hσnot hσsq f α
    rw [hE2E2, hE2 α] at h
    linarith
  have hprodsq : (∏ i, σ i (α i)) * (∏ i, σ i (α i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp [hσsq]
  calc f (fun i => !α i) = (∏ i, σ i (α i)) * ((∏ i, σ i (α i)) * f (fun i => !α i)) := by
        rw [← mul_assoc, hprodsq, one_mul]
    _ = (∏ i, σ i (α i)) * f α := by
        rw [← hP]
        rfl

/-- The 1-pair complement relation for frame components of a primitive (2,2) form. -/
private theorem primitive22_compl1 [FiniteDimensional ℝ V] (B : OrthonormalBasis (Fin 8) ℝ V)
    (a : V [⋀^Fin 4]→L[ℝ] ℝ) (cf : Fin 4 → Bool → Fin 8)
    (hcfval : ∀ i b, (cf i b).val = 2 * i.val + (if b then 1 else 0))
    (hcfdiv : ∀ (i : Fin 4) (b : Bool), (cf i b).val / 2 = i.val)
    (hpartner_cf : ∀ (i : Fin 4) (b : Bool), partnerFin8 (cf i b) = cf i (!b))
    (hslotcf : ∀ (i : Fin 4) (b : Bool), slotSignFin8 (cf i b) = (if b then -1 else 1))
    (hdiv : ∀ (i : Fin 4) (x : Fin 8), x ∈ pairFinset i → x.val / 2 = i.val)
    (hmem_pair : ∀ (i : Fin 4) (x : Fin 8), x ∈ pairFinset i ↔ x.val / 2 = i.val)
    (hΘrel : ∀ (s : Finset (Fin 8)) (_hs : s.card = 4),
      ∑ j ∈ s, slotSignFin8 j * (B.alternatingFormCoeffs 4) a (insert (partnerFin8 j) (s.erase j)) = 0)
    (hPb : ∀ {p q r s' : Fin 4}, p ≠ q → p ≠ r → p ≠ s' → q ≠ r → q ≠ s' → r ≠ s' →
      ∀ α β : Bool, (B.alternatingFormCoeffs 4) a (pairFinset q ∪ {cf r α, cf s' β})
        + (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}) = 0)
    (hSumP2pair : ∀ i : Fin 4, (∑ x ∈ pairFinset i, x.val) = 4 * i.val + 1) :
    ∀ {p q r s' : Fin 4}, p ≠ q → p ≠ r → p ≠ s' → q ≠ r → q ≠ s' → r ≠ s' →
      ∀ (α β : Bool) (hs : (pairFinset p ∪ {cf r α, cf s' β}).card = 4),
      (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β})ᶜ
        = ((Set.powersetCard.sign ⟨pairFinset p ∪ {cf r α, cf s' β}, hs⟩).val : ℝ)
          * (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}) := by
  have hcfvalf : ∀ i : Fin 4, (cf i false).val = 2 * i.val := fun i => by
    rw [hcfval]
    simp
  have hcfvalt : ∀ i : Fin 4, (cf i true).val = 2 * i.val + 1 := fun i => by
    rw [hcfval]
    simp
  have hcf_bool_ne : ∀ (i : Fin 4) (b : Bool), cf i b ≠ cf i (!b) := by
    intro i b h
    have hv := congrArg Fin.val h
    rw [hcfval, hcfval] at hv
    cases b <;> simp at hv
  have hcf_pair_ne : ∀ {i j : Fin 4} {b c : Bool}, i ≠ j → cf i b ≠ cf j c := by
    intro i j b c hij h
    have hv := congrArg (fun x : Fin 8 => x.val / 2) h
    rw [hcfdiv, hcfdiv] at hv
    exact hij (Fin.ext hv)
  have hcf_notmem_pair : ∀ {i j : Fin 4} {b : Bool}, i ≠ j → cf i b ∉ pairFinset j := by
    intro i j b hij hmem
    exact hij (Fin.ext ((hcfdiv i b).symm.trans (hdiv j _ hmem)))
  have hcf_of : ∀ x : Fin 8, ∃ b : Bool,
      x = cf (⟨x.val / 2, by have h := x.isLt; omega⟩ : Fin 4) b := by
    intro x
    refine ⟨decide (x.val % 2 = 1), Fin.ext ?_⟩
    rw [hcfval]
    show x.val = 2 * (x.val / 2) + (if decide (x.val % 2 = 1) then 1 else 0)
    by_cases hpar : x.val % 2 = 1 <;> simp [hpar] <;> omega
  have hcf_of' : ∀ x : Fin 8, ∃ (i : Fin 4) (b : Bool),
      x = cf i b ∧ i.val = x.val / 2 := by
    intro x
    obtain ⟨b, hb⟩ := hcf_of x
    exact ⟨⟨x.val / 2, by have h := x.isLt; omega⟩, b, hb, rfl⟩
  have hpair_cf : ∀ i : Fin 4, pairFinset i = {cf i false, cf i true} := by
    intro i
    ext x
    rw [mem_pairFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl (Fin.ext (by rw [hcfvalf]))
      · exact Or.inr (Fin.ext (by rw [hcfvalt]))
    · rintro (rfl | rfl)
      · exact Or.inl (Fin.ext (by rw [hcfvalf]))
      · exact Or.inr (Fin.ext (by rw [hcfvalt]))
  have hinsert_erase_pair : ∀ {p : Fin 4} {u v u' : Fin 8},
      u' ∉ pairFinset p → v ≠ u' →
      insert u ((pairFinset p ∪ {u', v}).erase u') = pairFinset p ∪ {u, v} := by
    intro p u v u' hu'P hvne
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨hxne, (hxP | rfl | rfl)⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hxP
      · exact absurd rfl hxne
      · exact Or.inr (Or.inr rfl)
    · rintro (hxP | rfl | rfl)
      · exact Or.inr ⟨fun h => hu'P (h ▸ hxP), Or.inl hxP⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hvne, Or.inr (Or.inr rfl)⟩
  have hslotnot : ∀ (i : Fin 4) (b : Bool),
      slotSignFin8 (cf i (!b)) = -slotSignFin8 (cf i b) := by
    intro i b
    cases b <;> simp [hslotcf]
  have hsignCast : ∀ (s : Finset (Fin 8)) (hs : s.card = 4),
      ((Set.powersetCard.sign ⟨s, hs⟩).val : ℝ)
        = (-1 : ℝ) ^ ((∑ x ∈ s, x.val) - 6) := by
    intro s hs
    rw [Set.powersetCard.sign_fin]
    simp [Units.val_pow_eq_pow_val]
  intro p q r s' hpq hpr hps' hqr hqs' hrs' α β hs
  have hdisjPgen : ∀ a b : Bool, Disjoint (pairFinset p) {cf r a, cf s' b} := by
    intro a b
    rw [Finset.disjoint_left]
    intro x hxP hx
    have h1 := hdiv p x hxP
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h, hcfdiv] at h1
      exact hpr (Fin.ext h1).symm
    · rw [Finset.mem_singleton] at h
      rw [h, hcfdiv] at h1
      exact hps' (Fin.ext h1).symm
  have hAll4 : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s' := by
    intro i
    have hcard4 : ({p, q, r, s'} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hpq, hpr, hps']),
        Finset.card_insert_of_notMem (by simp [hqr, hqs']),
        Finset.card_insert_of_notMem (by simp [hrs']), Finset.card_singleton]
    have huniv : ({p, q, r, s'} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard4]; simp)
    have hi : i ∈ ({p, q, r, s'} : Finset (Fin 4)) := by
      rw [huniv]
      exact Finset.mem_univ i
    simpa using hi
  have hcompl1 : (pairFinset p ∪ {cf r α, cf s' β})ᶜ
      = pairFinset q ∪ {cf r (!α), cf s' (!β)} := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, hmem_pair]
    obtain ⟨i, b, hx, hiv⟩ := hcf_of' x
    rcases hAll4 i with hi | hi | hi | hi
    · rw [hi] at hx hiv
      have hdivx : x.val / 2 = p.val := hiv.symm
      constructor
      · intro h
        exact (h (Or.inl hdivx)).elim
      · rintro (h | h | h)
        · exact (hpq (Fin.ext (hdivx.symm.trans h))).elim
        · exact absurd (hx.symm.trans h) (hcf_pair_ne hpr)
        · exact absurd (hx.symm.trans h) (hcf_pair_ne hps')
    · rw [hi] at hx hiv
      have hdivx : x.val / 2 = q.val := hiv.symm
      constructor
      · intro _
        exact Or.inl hdivx
      · intro _
        rintro (h | h | h)
        · exact hpq (Fin.ext (h.symm.trans hdivx))
        · have hv := congrArg (fun y : Fin 8 => y.val / 2) h
          rw [hcfdiv] at hv
          exact hqr (Fin.ext (hdivx.symm.trans hv))
        · have hv := congrArg (fun y : Fin 8 => y.val / 2) h
          rw [hcfdiv] at hv
          exact hqs' (Fin.ext (hdivx.symm.trans hv))
    · rw [hi] at hx hiv
      have hdivx : x.val / 2 = r.val := hiv.symm
      have hbα : b = α ∨ b = !α := by cases b <;> cases α <;> simp
      constructor
      · intro hnot
        refine Or.inr (Or.inl ?_)
        rw [hx]
        rcases hbα with hb | hb
        · exact (hnot (Or.inr (Or.inl (hx.trans (by rw [hb]))))).elim
        · rw [hb]
      · rintro (h | h | h)
        · exact (hqr (Fin.ext (h.symm.trans hdivx))).elim
        · intro h'
          have hne := hcf_bool_ne r (!α)
          rw [Bool.not_not] at hne
          rcases h' with h1 | h1 | h1
          · have hv := congrArg (fun y : Fin 8 => y.val / 2) hx
            rw [hcfdiv] at hv
            exact hpr (Fin.ext (hv.symm.trans h1)).symm
          · exact hne (h.symm.trans h1)
          · have hv := congrArg (fun y : Fin 8 => y.val / 2) h1
            rw [hcfdiv] at hv
            exact hrs' (Fin.ext (hdivx.symm.trans hv))
        · intro h'
          have hne := hcf_bool_ne s' (!β)
          rw [Bool.not_not] at hne
          rcases h' with h1 | h1 | h1
          · have hv := congrArg (fun y : Fin 8 => y.val / 2) hx
            rw [hcfdiv] at hv
            exact hpr (Fin.ext (hv.symm.trans h1)).symm
          · exact (hcf_pair_ne hrs') (h1.symm.trans h)
          · exact hne (h.symm.trans h1)
    · rw [hi] at hx hiv
      have hdivx : x.val / 2 = s'.val := hiv.symm
      have hbβ : b = β ∨ b = !β := by cases b <;> cases β <;> simp
      constructor
      · intro hnot
        refine Or.inr (Or.inr ?_)
        rw [hx]
        rcases hbβ with hb | hb
        · exact (hnot (Or.inr (Or.inr (hx.trans (by rw [hb]))))).elim
        · rw [hb]
      · rintro (h | h | h)
        · exact (hqs' (Fin.ext (h.symm.trans hdivx))).elim
        · intro h'
          have hne := hcf_bool_ne r (!α)
          rw [Bool.not_not] at hne
          rcases h' with h1 | h1 | h1
          · have hv := congrArg (fun y : Fin 8 => y.val / 2) hx
            rw [hcfdiv] at hv
            exact hps' (Fin.ext (hv.symm.trans h1)).symm
          · exact hne (h.symm.trans h1)
          · have hv := congrArg (fun y : Fin 8 => y.val / 2) h
            rw [hcfdiv] at hv
            have hv1 := congrArg (fun y : Fin 8 => y.val / 2) h1
            rw [hcfdiv] at hv1
            exact (Ne.symm hrs') (Fin.ext (hv1.symm.trans hv))
        · intro h'
          have hne := hcf_bool_ne s' (!β)
          rw [Bool.not_not] at hne
          rcases h' with h1 | h1 | h1
          · have hv := congrArg (fun y : Fin 8 => y.val / 2) hx
            rw [hcfdiv] at hv
            exact hps' (Fin.ext (hv.symm.trans h1)).symm
          · exact (hcf_pair_ne hrs') (h1.symm.trans h)
          · exact hne (h.symm.trans h1)
  have hs1eq : ({cf p false, cf p true, cf r (!α), cf s' β} : Finset (Fin 8))
      = pairFinset p ∪ {cf r (!α), cf s' β} := by
    ext x
    simp only [hpair_cf, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    tauto
  have hs1card : ({cf p false, cf p true, cf r (!α), cf s' β} : Finset (Fin 8)).card
      = 4 := by
    rw [hs1eq, Finset.card_union_of_disjoint (hdisjPgen (!α) β), card_pairFinset,
      Finset.card_pair (hcf_pair_ne hrs')]
  have hsum1 := hΘrel _ hs1card
  rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hcf_bool_ne p false, hcf_pair_ne hpr, hcf_pair_ne hps'⟩),
    Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hcf_pair_ne hpr, hcf_pair_ne hps'⟩),
    Finset.sum_insert (by
        simp only [Finset.mem_singleton]
        exact hcf_pair_ne hrs'), Finset.sum_singleton] at hsum1
  have hterm0 : ∀ b : Bool, slotSignFin8 (cf p b)
      * (B.alternatingFormCoeffs 4) a (insert (partnerFin8 (cf p b))
          (({cf p false, cf p true, cf r (!α), cf s' β} : Finset (Fin 8)).erase
            (cf p b))) = 0 := by
    intro b
    have hmem1 : cf p (!b) ∈ ({cf p false, cf p true, cf r (!α), cf s' β} :
        Finset (Fin 8)) := by
      cases b <;> simp
    have hmem2 : cf p b ∈ ({cf p false, cf p true, cf r (!α), cf s' β} :
        Finset (Fin 8)) := by
      cases b <;> simp
    have hcard3 : (({cf p false, cf p true, cf r (!α), cf s' β} :
        Finset (Fin 8)).erase (cf p b)).card = 3 := by
      rw [Finset.card_erase_of_mem hmem2, hs1card]
    have hins : insert (partnerFin8 (cf p b))
        (({cf p false, cf p true, cf r (!α), cf s' β} : Finset (Fin 8)).erase
          (cf p b))
        = ({cf p false, cf p true, cf r (!α), cf s' β} : Finset (Fin 8)).erase
          (cf p b) := by
      rw [hpartner_cf]
      apply Finset.insert_eq_self.mpr
      apply Finset.mem_erase.mpr
      exact ⟨by have h := hcf_bool_ne p (!b); rwa [Bool.not_not] at h, hmem1⟩
    rw [hins]
    have hfc0 : (B.alternatingFormCoeffs 4) a (({cf p false, cf p true, cf r (!α), cf s' β} :
        Finset (Fin 8)).erase (cf p b)) = 0 := by
      exact B.alternatingFormCoeffs_apply_of_card_ne _ (show (({cf p false, cf p true, cf r (!α),
        cf s' β} : Finset (Fin 8)).erase (cf p b)).card ≠ 4 by
        rw [hcard3]; norm_num)
    rw [hfc0, mul_zero]
  have ht3 : insert (partnerFin8 (cf r (!α)))
      (({cf p false, cf p true, cf r (!α), cf s' β} : Finset (Fin 8)).erase
        (cf r (!α)))
      = pairFinset p ∪ {cf r α, cf s' β} := by
    rw [hpartner_cf, Bool.not_not, hs1eq]
    exact hinsert_erase_pair (hcf_notmem_pair (Ne.symm hpr)) (hcf_pair_ne (Ne.symm hrs'))
  have ht4 : insert (partnerFin8 (cf s' β))
      (({cf p false, cf p true, cf r (!α), cf s' β} : Finset (Fin 8)).erase
        (cf s' β))
      = pairFinset p ∪ {cf r (!α), cf s' (!β)} := by
    rw [hpartner_cf, hs1eq, Finset.pair_comm (cf r (!α)) (cf s' β),
      hinsert_erase_pair (hcf_notmem_pair (Ne.symm hps')) (hcf_pair_ne hrs'),
      Finset.pair_comm (cf s' (!β)) (cf r (!α))]
  simp only [hterm0, ht3, ht4, zero_add] at hsum1
  have hσpow : ∀ (i : Fin 4) (b : Bool),
      slotSignFin8 (cf i b) = (-1 : ℝ) ^ (if b then 1 else 0) := by
    intro i b
    cases b <;> simp [hslotcf]
  have hsign1 : ((Set.powersetCard.sign
        ⟨pairFinset p ∪ {cf r α, cf s' β}, hs⟩).val : ℝ)
      = -(slotSignFin8 (cf r α) * slotSignFin8 (cf s' β)) := by
    rw [hsignCast]
    have hsum : ∑ x ∈ (pairFinset p ∪ {cf r α, cf s' β}), x.val
        = (4 * p.val + 1) + (2 * r.val + (if α then 1 else 0))
          + (2 * s'.val + (if β then 1 else 0)) := by
      rw [Finset.sum_union (hdisjPgen α β), hSumP2pair p,
        Finset.sum_pair (hcf_pair_ne hrs'), hcfval, hcfval]
      ring
    rw [hsum]
    have hprv : p.val ≠ r.val := fun h => hpr (Fin.ext h)
    have hpsv : p.val ≠ s'.val := fun h => hps' (Fin.ext h)
    have hrsv : r.val ≠ s'.val := fun h => hrs' (Fin.ext h)
    have hexp : (4 * p.val + 1) + (2 * r.val + (if α then 1 else 0))
          + (2 * s'.val + (if β then 1 else 0)) - 6
        = (2 * (2 * p.val + r.val + s'.val - 3) + 1) + (if α then 1 else 0)
          + (if β then 1 else 0) := by
      cases α <;> cases β <;> norm_num <;> omega
    rw [hexp, pow_add, pow_add, ← hσpow r α, ← hσpow s' β,
      Odd.neg_one_pow ⟨2 * p.val + r.val + s'.val - 3, rfl⟩]
    ring
  have hP2 := hPb hpq hpr hps' hqr hqs' hrs' (!α) (!β)
  have hZ : slotSignFin8 (cf s' β)
      * (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r (!α), cf s' (!β)})
      = slotSignFin8 (cf r α)
        * (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}) := by
    have h2 := hsum1
    rw [hslotnot] at h2
    linarith
  have hsb2 : slotSignFin8 (cf s' β) * slotSignFin8 (cf s' β) = 1 := by
    cases β <;> simp [hslotcf]
  have hZ2 : (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r (!α), cf s' (!β)})
      = slotSignFin8 (cf r α) * slotSignFin8 (cf s' β)
        * (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}) := by
    calc (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r (!α), cf s' (!β)})
        = (slotSignFin8 (cf s' β) * slotSignFin8 (cf s' β))
          * (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r (!α), cf s' (!β)}) := by
          rw [hsb2, one_mul]
      _ = slotSignFin8 (cf s' β)
          * (slotSignFin8 (cf s' β)
            * (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r (!α), cf s' (!β)})) := by ring
      _ = slotSignFin8 (cf s' β)
          * (slotSignFin8 (cf r α)
            * (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β})) := by rw [hZ]
      _ = slotSignFin8 (cf r α) * slotSignFin8 (cf s' β)
          * (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}) := by ring
  rw [hcompl1, hsign1]
  have hfcq : (B.alternatingFormCoeffs 4) a (pairFinset q ∪ {cf r (!α), cf s' (!β)})
      = -(B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r (!α), cf s' (!β)}) := by linarith
  rw [hfcq, hZ2]
  ring

/-- The transversal (0-pair) complement relation for frame components. -/
private theorem primitive22_transversal [FiniteDimensional ℝ V] (B : OrthonormalBasis (Fin 8) ℝ V)
    (a : V [⋀^Fin 4]→L[ℝ] ℝ) (cf : Fin 4 → Bool → Fin 8)
    (hcfval : ∀ i b, (cf i b).val = 2 * i.val + (if b then 1 else 0))
    (hcfdiv : ∀ (i : Fin 4) (b : Bool), (cf i b).val / 2 = i.val)
    (hpartner_cf : ∀ (i : Fin 4) (b : Bool), partnerFin8 (cf i b) = cf i (!b))
    (hslotcf : ∀ (i : Fin 4) (b : Bool), slotSignFin8 (cf i b) = (if b then -1 else 1))
    (hΘrel : ∀ (s : Finset (Fin 8)) (_hs : s.card = 4),
      ∑ j ∈ s, slotSignFin8 j * (B.alternatingFormCoeffs 4) a (insert (partnerFin8 j) (s.erase j)) = 0) :
    ∀ (γ : Fin 4 → Bool) (hγ : (Finset.univ.image (fun j => cf j (γ j))).card = 4),
      (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j ((fun i => !γ i) j)))
        = ((Set.powersetCard.sign ⟨Finset.univ.image (fun j => cf j (γ j)), hγ⟩).val : ℝ)
          * (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j (γ j))) := by
  have hslotnot : ∀ (i : Fin 4) (b : Bool),
      slotSignFin8 (cf i (!b)) = -slotSignFin8 (cf i b) := by
    intro i b
    cases b <;> simp [hslotcf]
  have hsignCast : ∀ (s : Finset (Fin 8)) (hs : s.card = 4),
      ((Set.powersetCard.sign ⟨s, hs⟩).val : ℝ)
        = (-1 : ℝ) ^ ((∑ x ∈ s, x.val) - 6) := by
    intro s hs
    rw [Set.powersetCard.sign_fin]
    simp [Units.val_pow_eq_pow_val]
  have htrans_mem : ∀ (γ : Fin 4 → Bool) (x : Fin 8),
      x ∈ Finset.univ.image (fun j => cf j (γ j)) ↔ ∃ j, cf j (γ j) = x := by
    intro γ x
    simp [Finset.mem_image]
  have htrans_inj : ∀ γ : Fin 4 → Bool, Function.Injective (fun j => cf j (γ j)) := by
    intro γ i j hij
    have hv := congrArg (fun x : Fin 8 => x.val / 2) hij
    rw [hcfdiv, hcfdiv] at hv
    exact Fin.ext hv
  have htrans_card : ∀ γ : Fin 4 → Bool,
      (Finset.univ.image (fun j => cf j (γ j))).card = 4 := by
    intro γ
    rw [Finset.card_image_of_injective _ (htrans_inj γ), Finset.card_univ, Fintype.card_fin]
  have hflip_trans : ∀ (γ : Fin 4 → Bool) (i : Fin 4),
      insert (partnerFin8 (cf i (γ i)))
        ((Finset.univ.image (fun j => cf j (γ j))).erase (cf i (γ i)))
      = Finset.univ.image (fun j => cf j ((bool4Flip γ i) j)) := by
    intro γ i
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
      true_and]
    rw [hpartner_cf]
    constructor
    · rintro (rfl | ⟨hxne, j, rfl⟩)
      · exact ⟨i, by rw [bool4Flip_apply_self]⟩
      · have hji : j ≠ i := fun h => hxne (by rw [h])
        exact ⟨j, by rw [bool4Flip_apply_of_ne hji]⟩
    · rintro ⟨j, rfl⟩
      by_cases hji : j = i
      · subst hji
        exact Or.inl (by rw [bool4Flip_apply_self])
      · refine Or.inr ⟨?_, j, ?_⟩
        · rw [bool4Flip_apply_of_ne hji]
          intro h
          have hv := congrArg (fun y : Fin 8 => y.val / 2) h
          rw [hcfdiv, hcfdiv] at hv
          exact hji (Fin.ext hv)
        · rw [bool4Flip_apply_of_ne hji]
  have hThetaTrans : ∀ γ : Fin 4 → Bool,
      ∑ i, slotSignFin8 (cf i (γ i))
        * (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j ((bool4Flip γ i) j))) = 0 := by
    intro γ
    have hsum := hΘrel _ (htrans_card γ)
    rw [Finset.sum_image (fun i _ j _ hij => htrans_inj γ hij)] at hsum
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hflip_trans]
  have hFcTrans : ∀ γ : Fin 4 → Bool,
      (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j ((fun i => !γ i) j)))
        = (∏ i, slotSignFin8 (cf i (γ i)))
          * (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j (γ j))) := by
    intro γ
    have h := bool4_theta_complement
      (fun γ => (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j (γ j))))
      (fun i b => slotSignFin8 (cf i b)) (fun i b => hslotnot i b)
      (by intro i b; cases b <;> simp [hslotcf]) (fun γ' => hThetaTrans γ') γ
    exact h
  have hσpow : ∀ (i : Fin 4) (b : Bool),
      slotSignFin8 (cf i b) = (-1 : ℝ) ^ (if b then 1 else 0) := by
    intro i b
    cases b <;> simp [hslotcf]
  have hsignTrans : ∀ (γ : Fin 4 → Bool)
      (hγ : (Finset.univ.image (fun j => cf j (γ j))).card = 4),
      ((Set.powersetCard.sign ⟨Finset.univ.image (fun j => cf j (γ j)), hγ⟩).val : ℝ)
        = ∏ i, slotSignFin8 (cf i (γ i)) := by
    intro γ hγ
    rw [hsignCast]
    have hsum : ∑ x ∈ (Finset.univ.image (fun j => cf j (γ j))), x.val
        = 12 + ∑ i, (if γ i then 1 else 0) := by
      calc ∑ x ∈ (Finset.univ.image (fun j => cf j (γ j))), x.val
          = ∑ i, (cf i (γ i)).val :=
            Finset.sum_image (fun i _ j _ hij => htrans_inj γ hij)
        _ = ∑ i, (2 * i.val + (if γ i then 1 else 0)) :=
            Finset.sum_congr rfl (fun i _ => hcfval i (γ i))
        _ = 12 + ∑ i, (if γ i then 1 else 0) := by
            simp [Finset.sum_add_distrib, Fin.sum_univ_four]
    rw [hsum]
    have hexp : (12 + ∑ i, (if γ i then 1 else 0)) - 6
        = (∑ i, (if γ i then 1 else 0)) + 6 := by omega
    rw [hexp, pow_add]
    have h16 : ((-1 : ℝ) ^ 6) = 1 := by norm_num
    rw [h16, mul_one, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl (fun i _ => (hσpow i (γ i)).symm)
  intro γ hγ
  rw [hsignTrans γ hγ]
  exact hFcTrans γ

/-- The complement relation for frame components of a primitive (2,2) form, all cases. -/
private theorem primitive22_compl_relation [FiniteDimensional ℝ V] (B : OrthonormalBasis (Fin 8) ℝ V)
    (a : V [⋀^Fin 4]→L[ℝ] ℝ) (cf : Fin 4 → Bool → Fin 8)
    (hcfval : ∀ i b, (cf i b).val = 2 * i.val + (if b then 1 else 0))
    (hcfdiv : ∀ (i : Fin 4) (b : Bool), (cf i b).val / 2 = i.val)
    (hpartner_cf : ∀ (i : Fin 4) (b : Bool), partnerFin8 (cf i b) = cf i (!b))
    (hslotcf : ∀ (i : Fin 4) (b : Bool), slotSignFin8 (cf i b) = (if b then -1 else 1))
    (hdiv : ∀ (i : Fin 4) (x : Fin 8), x ∈ pairFinset i → x.val / 2 = i.val)
    (hpairdisj : ∀ {i j : Fin 4}, i ≠ j → Disjoint (pairFinset i) (pairFinset j))
    (hmem_pair : ∀ (i : Fin 4) (x : Fin 8), x ∈ pairFinset i ↔ x.val / 2 = i.val)
    (hcompl_pair : ∀ {i j k l : Fin 4}, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      (pairFinset i ∪ pairFinset j)ᶜ = pairFinset k ∪ pairFinset l)
    (hΘrel : ∀ (s : Finset (Fin 8)) (_hs : s.card = 4),
      ∑ j ∈ s, slotSignFin8 j * (B.alternatingFormCoeffs 4) a (insert (partnerFin8 j) (s.erase j)) = 0)
    (hPb : ∀ {p q r s' : Fin 4}, p ≠ q → p ≠ r → p ≠ s' → q ≠ r → q ≠ s' → r ≠ s' →
      ∀ α β : Bool, (B.alternatingFormCoeffs 4) a (pairFinset q ∪ {cf r α, cf s' β})
        + (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}) = 0)
    (hPa : ∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k →
      (B.alternatingFormCoeffs 4) a (pairFinset j ∪ pairFinset k)
        + (B.alternatingFormCoeffs 4) a (pairFinset i ∪ pairFinset k)
        + (B.alternatingFormCoeffs 4) a (pairFinset i ∪ pairFinset j) = 0)
    (hε_pair2 : ∀ {i j : Fin 4}, i ≠ j → ∀ (hI : (pairFinset i ∪ pairFinset j).card = 4),
      ((Set.powersetCard.sign ⟨pairFinset i ∪ pairFinset j, hI⟩).val : ℝ) = 1)
    (hSumP2pair : ∀ i : Fin 4, (∑ x ∈ pairFinset i, x.val) = 4 * i.val + 1) :
    ∀ (s : Finset (Fin 8)) (hs : s.card = 4),
      (B.alternatingFormCoeffs 4) a sᶜ
        = ((Set.powersetCard.sign ⟨s, hs⟩).val : ℝ) * (B.alternatingFormCoeffs 4) a s := by
  have hcfvalf : ∀ i : Fin 4, (cf i false).val = 2 * i.val := fun i => by
    rw [hcfval]
    simp
  have hcfvalt : ∀ i : Fin 4, (cf i true).val = 2 * i.val + 1 := fun i => by
    rw [hcfval]
    simp
  have hcf_bool_ne : ∀ (i : Fin 4) (b : Bool), cf i b ≠ cf i (!b) := by
    intro i b h
    have hv := congrArg Fin.val h
    rw [hcfval, hcfval] at hv
    cases b <;> simp at hv
  have hcf_of : ∀ x : Fin 8, ∃ b : Bool,
      x = cf (⟨x.val / 2, by have h := x.isLt; omega⟩ : Fin 4) b := by
    intro x
    refine ⟨decide (x.val % 2 = 1), Fin.ext ?_⟩
    rw [hcfval]
    show x.val = 2 * (x.val / 2) + (if decide (x.val % 2 = 1) then 1 else 0)
    by_cases hpar : x.val % 2 = 1 <;> simp [hpar] <;> omega
  have hcf_of' : ∀ x : Fin 8, ∃ (i : Fin 4) (b : Bool),
      x = cf i b ∧ i.val = x.val / 2 := by
    intro x
    obtain ⟨b, hb⟩ := hcf_of x
    exact ⟨⟨x.val / 2, by have h := x.isLt; omega⟩, b, hb, rfl⟩
  have hpair_cf : ∀ i : Fin 4, pairFinset i = {cf i false, cf i true} := by
    intro i
    ext x
    rw [mem_pairFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl (Fin.ext (by rw [hcfvalf]))
      · exact Or.inr (Fin.ext (by rw [hcfvalt]))
    · rintro (rfl | rfl)
      · exact Or.inl (Fin.ext (by rw [hcfvalf]))
      · exact Or.inr (Fin.ext (by rw [hcfvalt]))
  have hFcPair : ∀ {i j k l : Fin 4}, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      k ≠ l → (B.alternatingFormCoeffs 4) a (pairFinset i ∪ pairFinset j)
        = (B.alternatingFormCoeffs 4) a (pairFinset k ∪ pairFinset l) := by
    intro i j k l hij hik hil hjk hjl hkl
    have e1 := hPa hij hik hjk
    have e2 := hPa hij hil hjl
    have e3 := hPa hik hil hkl
    have e4 := hPa hjk hjl hkl
    linarith
  have htrans_mem : ∀ (γ : Fin 4 → Bool) (x : Fin 8),
      x ∈ Finset.univ.image (fun j => cf j (γ j)) ↔ ∃ j, cf j (γ j) = x := by
    intro γ x
    simp [Finset.mem_image]
  have htrans_inj : ∀ γ : Fin 4 → Bool, Function.Injective (fun j => cf j (γ j)) := by
    intro γ i j hij
    have hv := congrArg (fun x : Fin 8 => x.val / 2) hij
    rw [hcfdiv, hcfdiv] at hv
    exact Fin.ext hv
  have htrans_card : ∀ γ : Fin 4 → Bool,
      (Finset.univ.image (fun j => cf j (γ j))).card = 4 := by
    intro γ
    rw [Finset.card_image_of_injective _ (htrans_inj γ), Finset.card_univ, Fintype.card_fin]
  intro s hs
  have hFle : (Finset.univ.filter (fun i => pairFinset i ⊆ s)).card ≤ 2 := by
    have hdisj : ((Finset.univ.filter (fun i => pairFinset i ⊆ s)) : Set (Fin 4)).PairwiseDisjoint
        pairFinset := by
      intro i _ j _ hij
      exact hpairdisj hij
    have hsub : (Finset.univ.filter (fun i => pairFinset i ⊆ s)).biUnion pairFinset
        ⊆ s := by
      rw [Finset.biUnion_subset]
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at hcard
    simp only [card_pairFinset, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hcard
    omega
  have hFfilter : ∀ i : Fin 4,
      i ∈ Finset.univ.filter (fun i => pairFinset i ⊆ s) ↔ pairFinset i ⊆ s := by
    intro i
    simp
  rcases (show (Finset.univ.filter (fun i => pairFinset i ⊆ s)).card = 0
      ∨ (Finset.univ.filter (fun i => pairFinset i ⊆ s)).card = 1
      ∨ (Finset.univ.filter (fun i => pairFinset i ⊆ s)).card = 2 by omega) with
    h0 | h1 | h2
  · have hFempty : Finset.univ.filter (fun i => pairFinset i ⊆ s) = ∅ :=
      Finset.card_eq_zero.mp h0
    have hnotfull : ∀ i : Fin 4, ¬ pairFinset i ⊆ s := by
      intro i hi
      have hmem : i ∈ Finset.univ.filter (fun i => pairFinset i ⊆ s) :=
        (hFfilter i).mpr hi
      rw [hFempty] at hmem
      exact Finset.notMem_empty i hmem
    have hcard_inter : ∀ i : Fin 4, (s ∩ pairFinset i).card = 1 := by
      have hle : ∀ i : Fin 4, (s ∩ pairFinset i).card ≤ 1 := by
        intro i
        by_contra hgt
        push Not at hgt
        have hle2 : (s ∩ pairFinset i).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_pairFinset i)
        have heq2 : (s ∩ pairFinset i).card = 2 := by omega
        have hEq : s ∩ pairFinset i = pairFinset i :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [heq2, card_pairFinset])
        apply hnotfull i
        intro x hx
        have hx2 : x ∈ s ∩ pairFinset i := hEq.symm ▸ hx
        exact (Finset.mem_inter.mp hx2).1
      have hsum : ∑ i : Fin 4, (s ∩ pairFinset i).card = 4 := by
        have hfiber := Finset.card_eq_sum_card_fiberwise (s := s) (t := Finset.univ)
          (f := fun x : Fin 8 => (⟨x.val / 2, by have h := x.isLt; omega⟩ : Fin 4))
          (fun x _ => Finset.mem_univ _)
        rw [hs] at hfiber
        refine (hfiber.trans (Finset.sum_congr rfl (fun i _ => ?_))).symm
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_inter, hmem_pair]
        constructor <;> rintro ⟨h1x, h2x⟩
        · exact ⟨h1x, congrArg Fin.val h2x⟩
        · exact ⟨h1x, Fin.ext h2x⟩
      have hle0 := hle 0
      have hle1 := hle 1
      have hle2 := hle 2
      have hle3 := hle 3
      rw [Fin.sum_univ_four] at hsum
      intro i
      have hc0 : (s ∩ pairFinset (0 : Fin 4)).card = 1 := by omega
      have hc1 : (s ∩ pairFinset (1 : Fin 4)).card = 1 := by omega
      have hc2 : (s ∩ pairFinset (2 : Fin 4)).card = 1 := by omega
      have hc3 : (s ∩ pairFinset (3 : Fin 4)).card = 1 := by omega
      fin_cases i <;> assumption
    set γ : Fin 4 → Bool := fun i => if cf i true ∈ s then true else false with hγdef
    have hγmem : ∀ i : Fin 4, cf i (γ i) ∈ s := by
      intro i
      by_cases h : cf i true ∈ s
      · have hγi : γ i = true := by simp [hγdef, h]
        rw [hγi]
        exact h
      · have hγi : γ i = false := by simp [hγdef, h]
        rw [hγi]
        by_contra hfalse
        have hempty : s ∩ pairFinset i = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          rw [Finset.mem_inter] at hx
          obtain ⟨hx1, hx2⟩ := hx
          rw [hpair_cf] at hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
          rcases hx2 with rfl | rfl
          · exact hfalse hx1
          · exact h hx1
        have hci := hcard_inter i
        rw [hempty] at hci
        simp at hci
    have hboth : ∀ (i : Fin 4) (b : Bool), cf i b ∈ s → cf i (!b) ∉ s := by
      intro i b hb hmem
      have hsub : ({cf i b, cf i (!b)} : Finset (Fin 8)) ⊆ s ∩ pairFinset i := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [hpair_cf, Finset.mem_inter]
        rcases hx with rfl | rfl
        · exact ⟨hb, by cases b <;> simp⟩
        · exact ⟨hmem, by cases b <;> simp⟩
      have hcardlt := Finset.card_le_card hsub
      rw [hcard_inter i, Finset.card_pair (hcf_bool_ne i b)] at hcardlt
      omega
    have htrans_eq : Finset.univ.image (fun j => cf j (γ j)) = s := by
      ext x
      simp only [htrans_mem]
      constructor
      · rintro ⟨j, rfl⟩
        exact hγmem j
      · intro hx
        obtain ⟨i, b, rfl, hiv⟩ := hcf_of' x
        refine ⟨i, ?_⟩
        have hγb : γ i = b := by
          by_contra hne
          have hγnot : γ i = !b := by
            cases h1 : γ i <;> cases h2 : b <;> simp [h1, h2] at hne ⊢
          exact hboth i b hx (hγnot ▸ hγmem i)
        rw [hγb]
    have hcompl_trans : sᶜ
        = Finset.univ.image (fun j => cf j ((fun i => !γ i) j)) := by
      ext x
      simp only [Finset.mem_compl, htrans_mem]
      constructor
      · intro hx
        obtain ⟨i, b, rfl, hiv⟩ := hcf_of' x
        refine ⟨i, ?_⟩
        have hne : γ i ≠ b := fun h => hx (h ▸ hγmem i)
        have hbeq : (!γ i) = b := by
          cases h1 : γ i <;> cases h2 : b <;> simp [h1, h2] at hne ⊢
        rw [hbeq]
      · rintro ⟨j, rfl⟩
        exact hboth j (γ j) (hγmem j)
    rw [hcompl_trans]
    convert primitive22_transversal B a cf hcfval hcfdiv hpartner_cf hslotcf hΘrel γ (htrans_card γ) using 2
    · congr 3
      exact Subtype.ext htrans_eq.symm
    · rw [htrans_eq]
  · obtain ⟨p, hpF⟩ := Finset.card_eq_one.mp h1
    have hpst : pairFinset p ⊆ s := (hFfilter p).mp (by rw [hpF]; simp)
    have hTcard : (s \ pairFinset p).card = 2 := by
      rw [Finset.card_sdiff, hs, Finset.inter_eq_left.mpr hpst, card_pairFinset]
    obtain ⟨u, v, huv, hT⟩ := Finset.card_eq_two.mp hTcard
    have huT : u ∈ s \ pairFinset p := by rw [hT]; simp
    have hvT : v ∈ s \ pairFinset p := by rw [hT]; simp
    have hu_s : u ∈ s := Finset.sdiff_subset huT
    have hv_s : v ∈ s := Finset.sdiff_subset hvT
    have huP : u ∉ pairFinset p := (Finset.mem_sdiff.mp huT).2
    have hvP : v ∉ pairFinset p := (Finset.mem_sdiff.mp hvT).2
    obtain ⟨r, α, huα, hrval⟩ := hcf_of' u
    obtain ⟨s', β, hvβ, hs'val⟩ := hcf_of' v
    have hpr : r ≠ p := by
      intro h
      apply huP
      rw [huα, h, hpair_cf]
      cases α <;> simp
    have hps' : s' ≠ p := by
      intro h
      apply hvP
      rw [hvβ, h, hpair_cf]
      cases β <;> simp
    have hrpart : partnerFin8 u ∉ s := by
      intro hmem
      have hpart : partnerFin8 u = cf r (!α) := by rw [huα, hpartner_cf]
      have hPr : pairFinset r ⊆ s := by
        rw [hpair_cf]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · cases α
          · rw [← huα]
            exact hu_s
          · exact hpart ▸ hmem
        · cases α
          · exact hpart ▸ hmem
          · rw [← huα]
            exact hu_s
      have hrF : r ∈ Finset.univ.filter (fun i => pairFinset i ⊆ s) :=
        (hFfilter r).mpr hPr
      rw [hpF] at hrF
      simp at hrF
      exact hpr hrF
    have hvpart : partnerFin8 v ∉ s := by
      intro hmem
      have hpart : partnerFin8 v = cf s' (!β) := by rw [hvβ, hpartner_cf]
      have hPs : pairFinset s' ⊆ s := by
        rw [hpair_cf]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · cases β
          · rw [← hvβ]
            exact hv_s
          · exact hpart ▸ hmem
        · cases β
          · exact hpart ▸ hmem
          · rw [← hvβ]
            exact hv_s
      have hsF : s' ∈ Finset.univ.filter (fun i => pairFinset i ⊆ s) :=
        (hFfilter s').mpr hPs
      rw [hpF] at hsF
      simp at hsF
      exact hps' hsF
    have hrs' : r ≠ s' := by
      intro h
      have hβα : β = α ∨ β = !α := by cases β <;> cases α <;> simp
      rcases hβα with hβα | hβα
      · apply huv
        rw [huα, hvβ, ← h, hβα]
      · apply hrpart
        have hpart : partnerFin8 u = cf r (!α) := by rw [huα, hpartner_cf]
        rw [hpart, ← hβα, h, ← hvβ]
        exact hv_s
    obtain ⟨q, hqp, hqr2, hqs'2, hAll⟩ :
        ∃ q : Fin 4, q ≠ p ∧ q ≠ r ∧ q ≠ s'
          ∧ ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s' := by
      have hcard : (Finset.univ \ {p, r, s'}).card = 1 := by
        rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin, Finset.inter_univ,
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨Ne.symm hpr, Ne.symm hps'⟩),
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_singleton]
            exact hrs'), Finset.card_singleton]
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
      have hqmem : q ∈ Finset.univ \ {p, r, s'} := by rw [hq]; simp
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or] at hqmem
      refine ⟨q, hqmem.1, hqmem.2.1, hqmem.2.2, ?_⟩
      intro i
      by_cases hi : i ∈ ({p, r, s'} : Finset (Fin 4))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with hi | hi | hi
        · exact Or.inl hi
        · exact Or.inr (Or.inr (Or.inl hi))
        · exact Or.inr (Or.inr (Or.inr hi))
      · have himem : i ∈ Finset.univ \ {p, r, s'} :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hq] at himem
        exact Or.inr (Or.inl (Finset.mem_singleton.mp himem))
    have hseq : s = pairFinset p ∪ {cf r α, cf s' β} := by
      have h1s : s = pairFinset p ∪ (s \ pairFinset p) :=
        (Finset.union_sdiff_of_subset hpst).symm
      rw [h1s, hT, huα, hvβ]
    have hgoal := primitive22_compl1 B a cf hcfval hcfdiv hpartner_cf hslotcf hdiv hmem_pair hΘrel hPb hSumP2pair (Ne.symm hqp) (Ne.symm hpr) (Ne.symm hps') (hqr2)
      hqs'2 hrs' α β (hseq ▸ hs)
    convert hgoal using 2
    · rw [hseq]
    · congr 3
      exact Subtype.ext hseq
    · rw [hseq]
  · obtain ⟨a', b', hab', hF2⟩ := Finset.card_eq_two.mp h2
    have ha's : pairFinset a' ⊆ s := (hFfilter a').mp (by rw [hF2]; simp)
    have hb's : pairFinset b' ⊆ s := (hFfilter b').mp (by rw [hF2]; simp)
    have hcard2pair : (pairFinset a' ∪ pairFinset b').card = 4 := by
      rw [Finset.card_union_of_disjoint (hpairdisj hab'), card_pairFinset,
        card_pairFinset]
    have hseq : s = pairFinset a' ∪ pairFinset b' := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset ha's hb's)
      simp [hs, hcard2pair]
    obtain ⟨c', d', hcd', hcd'2⟩ : ∃ c' d' : Fin 4, c' ≠ d'
        ∧ (Finset.univ \ {a', b'}) = {c', d'} := by
      have hcard : (Finset.univ \ {a', b'}).card = 2 := by
        rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin, Finset.inter_univ,
          Finset.card_pair hab']
      obtain ⟨c', d', hcd', hcd'2⟩ := Finset.card_eq_two.mp hcard
      exact ⟨c', d', hcd', hcd'2⟩
    have hc'mem : c' ∈ Finset.univ \ {a', b'} := by rw [hcd'2]; simp
    have hd'mem : d' ∈ Finset.univ \ {a', b'} := by rw [hcd'2]; simp
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or] at hc'mem hd'mem
    obtain ⟨hc1, hc2⟩ := hc'mem
    obtain ⟨hd1, hd2⟩ := hd'mem
    have hsign2 : ((Set.powersetCard.sign ⟨s, hs⟩).val : ℝ) = 1 := by
      have hsub_eq : (⟨s, hs⟩ : Set.powersetCard (Fin 8) 4)
          = ⟨pairFinset a' ∪ pairFinset b', hcard2pair⟩ := Subtype.ext hseq
      rw [hsub_eq]
      exact hε_pair2 hab' _
    rw [hsign2, one_mul, hseq,
      hcompl_pair hab' (Ne.symm hc1) (Ne.symm hd1) (Ne.symm hc2) (Ne.symm hd2) hcd',
      hFcPair hab' (Ne.symm hc1) (Ne.symm hd1) (Ne.symm hc2) (Ne.symm hd2) hcd']

/-- **The Hodge-Riemann identity for primitive real `(2,2)`-forms.** For an orthogonal complex
structure on a real inner product space of dimension `8` with Kähler form `ω`, a real
four-form `a` of type `(2,2)` (zero alternating derivation) that is primitive (`ω ∧ a = 0`)
satisfies `a ∧ a = (1/24) |a|² ω^4`. -/
@[blueprint "HodgeAtoms.primitive22_weilIdentity"]
theorem primitive22_weilIdentity [FiniteDimensional ℝ V] (J : AlmostComplexStructure V)
    (hJ : ∀ u w, ⟪J u, J w⟫ = ⟪u, w⟫) (hn : Module.finrank ℝ V = 8)
    (a : V [⋀^Fin 4]→L[ℝ] ℝ)
    (hΘ : ∀ v : Fin 4 → V, ∑ i, a (Function.update v i (J (v i))) = 0)
    (hprim : pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (alternatingFormEquiv V 2 J.kahlerForm) a = 0) (v : Fin (4 + 4) → V) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a a v =
      (24 : ℝ)⁻¹ * alternatingFormInner V 4 a a *
        wedgePow (alternatingFormEquiv V 2 J.kahlerForm) 4 v := by
  obtain ⟨e, _lam, heorth, _⟩ :=
    exists_unitary_eigenframe (n := 4) J hJ hn (0 : V →ₗ[ℝ] V) (by simp) (by simp)
  have he : Orthonormal ℝ e := heorth.comp Sum.inl Sum.inl_injective
  have hJe : ∀ i j : Fin 4, ⟪J (e i), e j⟫ = 0 := by
    intro i j
    have h := orthonormal_iff_ite.mp heorth (Sum.inr i) (Sum.inl j)
    simpa using h
  have hb : Orthonormal ℝ (J.complexRealFrame e) :=
    (AlmostComplexStructure.orthonormal_complexRealFrame_iff hJ).mpr ⟨he, hJe⟩
  obtain ⟨B, hB⟩ : ∃ B : OrthonormalBasis (Fin 8) ℝ V, ⇑B = J.complexRealFrame e := by
    let bas := basisOfOrthonormalOfCardEqFinrank hb (by rw [hn]; simp)
    have hortho : Orthonormal ℝ bas := by
      rw [coe_basisOfOrthonormalOfCardEqFinrank]
      exact hb
    exact ⟨bas.toOrthonormalBasis hortho, by
      rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]⟩
  have hJb : ∀ j : Fin 8, J (B j) = slotSignFin8 j • B (partnerFin8 j) := by
    intro j
    let i : Fin 4 := ⟨j.val / 2, by omega⟩
    have hi : i.val = j.val / 2 := rfl
    by_cases h : j.val % 2 = 0
    · have hj : j = ⟨2 * i.val, by omega⟩ := Fin.ext (show j.val = 2 * i.val by omega)
      rw [hj, slotSignFin8_even, partnerFin8_even, one_smul, hB,
        AlmostComplexStructure.complexRealFrame_apply_two_mul,
        AlmostComplexStructure.complexRealFrame_apply_two_mul_add_one]
    · have hj : j = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (show j.val = 2 * i.val + 1 by omega)
      have hs : slotSignFin8 j = -1 := by simp [slotSignFin8, h]
      rw [hs, hj, partnerFin8_odd, neg_one_smul, hB,
        AlmostComplexStructure.complexRealFrame_apply_two_mul_add_one,
        AlmostComplexStructure.complexRealFrame_apply_two_mul, J.apply_apply]
  let ω := alternatingFormEquiv V 2 J.kahlerForm
  have hFrameWedge : wedgePow ω 4 (⇑B) = 24 := by
    dsimp only [ω]
    rw [hB, AlmostComplexStructure.wedgePow_kahlerForm_apply_complexRealFrame hJ he hJe]
    norm_num [Nat.factorial]
  have hdiv : ∀ (i : Fin 4) (x : Fin 8), x ∈ pairFinset i → x.val / 2 = i.val := by
    intro i x hx
    rw [mem_pairFinset] at hx
    rcases hx with rfl | rfl
    · show (2 * i.val) / 2 = i.val; omega
    · show (2 * i.val + 1) / 2 = i.val; omega
  have hpairdisj : ∀ {a b : Fin 4}, a ≠ b → Disjoint (pairFinset a) (pairFinset b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    exact hab (Fin.ext ((hdiv a x hxa).symm.trans (hdiv b x hxb)))
  have hmem_pair : ∀ (i : Fin 4) (x : Fin 8), x ∈ pairFinset i ↔ x.val / 2 = i.val := by
    intro i x
    constructor
    · exact hdiv i x
    · intro h
      rw [mem_pairFinset]
      by_cases hx2 : x.val % 2 = 0
      · refine Or.inl (Fin.ext ?_)
        show x.val = 2 * i.val
        omega
      · refine Or.inr (Fin.ext ?_)
        show x.val = 2 * i.val + 1
        omega
  set cf : Fin 4 → Bool → Fin 8 := fun i b =>
    ⟨2 * i.val + (if b then 1 else 0), by have h := i.isLt; cases b <;> simp <;> omega⟩ with hcfdef
  have hcfval : ∀ i : Fin 4, ∀ b : Bool, (cf i b).val = 2 * i.val + (if b then 1 else 0) :=
    fun i b => rfl
  have hcfdiv : ∀ (i : Fin 4) (b : Bool), (cf i b).val / 2 = i.val := by
    intro i b
    show (2 * i.val + (if b then 1 else 0)) / 2 = i.val
    cases b
    · rw [ite_eq_right (by decide : ¬ ((false : Bool) = true))]
      omega
    · rw [ite_eq_left rfl]
      omega
  have hpartner_cf : ∀ (i : Fin 4) (b : Bool), partnerFin8 (cf i b) = cf i (!b) := by
    intro i b
    apply Fin.ext
    show (partnerFin8 (cf i b)).val = (cf i (!b)).val
    rw [partnerFin8_val, hcfval, hcfval]
    cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false,
      Nat.add_zero] <;> split_ifs <;> omega
  have hslotcf : ∀ (i : Fin 4) (b : Bool), slotSignFin8 (cf i b) = (if b then -1 else 1) := by
    intro i b
    show (if (2 * i.val + (if b then 1 else 0)) % 2 = 0 then (1 : ℝ) else -1) =
      (if b then -1 else 1)
    cases b
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [ite_eq_left (by omega : (2 * i.val) % 2 = 0)]
    · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by omega : ¬ ((2 * i.val + 1) % 2 = 0))]
  have hΘrel := theta_rel B J hJb a hΘ
  have hprimrel := prim_rel B J hJ hJb a hprim
  have hSumP2pair : ∀ i : Fin 4, (∑ x ∈ pairFinset i, x.val) = 4 * i.val + 1 := by
    intro i
    exact (Finset.sum_pair (f := fun x : Fin 8 => x.val) (Fin.ne_of_val_ne (by
      show (2 * i.val) ≠ (2 * i.val + 1)
      omega))).trans (by
      show (2 * i.val) + (2 * i.val + 1) = 4 * i.val + 1
      omega)
  have hε_pair2 : ∀ {a b : Fin 4}, a ≠ b →
      ∀ hI : (pairFinset a ∪ pairFinset b).card = 4,
      ((Set.powersetCard.sign ⟨pairFinset a ∪ pairFinset b, hI⟩).val : ℝ) = 1 := by
    intro a b hab hI
    have hSumP2 : (∑ x ∈ (⟨pairFinset a ∪ pairFinset b, hI⟩ :
        Set.powersetCard (Fin 8) 4).val, (↑x : ℕ)) = (4 * a.val + 1) + (4 * b.val + 1) := by
      have h1 : (∑ x ∈ pairFinset a ∪ pairFinset b, (↑x : ℕ)) =
          (∑ x ∈ pairFinset a, (↑x : ℕ)) + (∑ x ∈ pairFinset b, (↑x : ℕ)) :=
        Finset.sum_union (hpairdisj hab)
      rw [h1]
      have e1 : (∑ x ∈ pairFinset a, (↑x : ℕ)) = (∑ x ∈ pairFinset a, x.val) := rfl
      have e2 : (∑ x ∈ pairFinset b, (↑x : ℕ)) = (∑ x ∈ pairFinset b, x.val) := rfl
      rw [e1, e2, hSumP2pair a, hSumP2pair b]
    have hEeven : Even ((∑ x ∈ (⟨pairFinset a ∪ pairFinset b, hI⟩ :
        Set.powersetCard (Fin 8) 4).val, (↑x : ℕ)) - 4 * (4 - 1) / 2) := by
      have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      refine ⟨2 * a.val + 2 * b.val - 2, ?_⟩
      omega
    rw [Set.powersetCard.sign_fin]
    calc (((-1 : ℤˣ) ^ ((∑ x ∈ pairFinset a ∪ pairFinset b, x.val) -
          4 * (4 - 1) / 2)).val : ℝ)
        = (-1 : ℝ) ^ ((∑ x ∈ pairFinset a ∪ pairFinset b, x.val) - 4 * (4 - 1) / 2) := by
          simp [Units.val_pow_eq_pow_val]
      _ = 1 := Even.neg_one_pow hEeven
  have hcompl_pair : ∀ {a b c d : Fin 4}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      c ≠ d → (pairFinset a ∪ pairFinset b)ᶜ = pairFinset c ∪ pairFinset d := by
    intro a b c d hab hac had hbc hbd hcd
    have hne1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hne2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
    have hne3 : a.val ≠ d.val := fun h => had (Fin.ext h)
    have hne4 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    have hne5 : b.val ≠ d.val := fun h => hbd (Fin.ext h)
    have hne6 : c.val ≠ d.val := fun h => hcd (Fin.ext h)
    ext x
    simp only [Finset.mem_compl, Finset.mem_union, hmem_pair]
    have hx4 : x.val / 2 < 4 := by have := x.isLt; omega
    omega
  have hsdiff3 : ∀ {a b c : Fin 4}, a ≠ b → a ≠ c →
      (pairFinset a ∪ pairFinset b ∪ pairFinset c) \ pairFinset a =
        pairFinset b ∪ pairFinset c := by
    intro a b c hab hac
    ext x
    constructor
    · intro hx
      rw [Finset.mem_sdiff] at hx
      rcases Finset.mem_union.mp hx.1 with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact absurd h hx.2
        · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    · intro hx
      rw [Finset.mem_sdiff]
      rcases Finset.mem_union.mp hx with h | h
      · exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ h),
          fun hmem => (Finset.disjoint_left.mp (hpairdisj (Ne.symm hab)) h) hmem⟩
      · exact ⟨Finset.mem_union_right _ h,
          fun hmem => (Finset.disjoint_left.mp (hpairdisj (Ne.symm hac)) h) hmem⟩
  have hsdiffS : ∀ {a b : Fin 4} {u v : Fin 8}, a ≠ b →
      u.val / 2 ≠ a.val → v.val / 2 ≠ a.val →
      (pairFinset a ∪ pairFinset b ∪ {u, v}) \ pairFinset a =
        pairFinset b ∪ {u, v} := by
    intro a b u v hab hu hv
    ext x
    constructor
    · intro hx
      rw [Finset.mem_sdiff] at hx
      rcases Finset.mem_union.mp hx.1 with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact absurd h hx.2
        · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    · intro hx
      rw [Finset.mem_sdiff]
      rcases Finset.mem_union.mp hx with h | h
      · exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ h),
          fun hmem => (Finset.disjoint_left.mp (hpairdisj (Ne.symm hab)) h) hmem⟩
      · rcases Finset.mem_insert.mp h with rfl | h
        · exact ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _),
            fun hmem => hu (hdiv a x hmem)⟩
        · rw [Finset.mem_singleton] at h
          subst h
          exact ⟨Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (Finset.mem_singleton_self _)),
            fun hmem => hv (hdiv a x hmem)⟩
  have hPa : ∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k →
      (B.alternatingFormCoeffs 4) a (pairFinset j ∪ pairFinset k) +
        (B.alternatingFormCoeffs 4) a (pairFinset i ∪ pairFinset k) +
        (B.alternatingFormCoeffs 4) a (pairFinset i ∪ pairFinset j) = 0 := by
    intro i j k hij hik hjk
    have hScard : (pairFinset i ∪ pairFinset j ∪ pairFinset k).card = 6 := by
      have hd1 : Disjoint (pairFinset i ∪ pairFinset j) (pairFinset k) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_union.mp hx1 with h | h
        · exact hik (Fin.ext ((hdiv k x hx2).symm.trans (hdiv i x h))).symm
        · exact hjk (Fin.ext ((hdiv k x hx2).symm.trans (hdiv j x h))).symm
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint (hpairdisj hij),
        card_pairFinset, card_pairFinset, card_pairFinset]
    have hfilterS : Finset.univ.filter (fun l => pairFinset l ⊆
        pairFinset i ∪ pairFinset j ∪ pairFinset k) = {i, j, k} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hsub
        have hmem1 : (⟨2 * l.val, by have h := l.isLt; omega⟩ : Fin 8) ∈
            pairFinset i ∪ pairFinset j ∪ pairFinset k :=
          hsub (mem_pairFinset.mpr (Or.inl rfl))
        have hl2 : (⟨2 * l.val, by have h := l.isLt; omega⟩ : Fin 8).val / 2 = l.val := by
          show (2 * l.val) / 2 = l.val; omega
        rcases Finset.mem_union.mp hmem1 with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact Or.inl (Fin.ext (by have hd := hdiv i _ h; rwa [hl2] at hd))
          · exact Or.inr (Or.inl (Fin.ext (by have hd := hdiv j _ h; rwa [hl2] at hd)))
        · exact Or.inr (Or.inr (Fin.ext (by have hd := hdiv k _ h; rwa [hl2] at hd)))
      · rintro (rfl | rfl | rfl)
        · exact Finset.subset_union_left.trans Finset.subset_union_left
        · exact Finset.subset_union_right.trans Finset.subset_union_left
        · exact Finset.subset_union_right
    have hsum := hprimrel (pairFinset i ∪ pairFinset j ∪ pairFinset k) hScard
    rw [hfilterS] at hsum
    have hnotmem : i ∉ ({j, k} : Finset (Fin 4)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact fun h => h.elim hij hik
    rw [Finset.sum_insert hnotmem,
      Finset.sum_pair (f := fun l => (B.alternatingFormCoeffs 4) a
        ((pairFinset i ∪ pairFinset j ∪ pairFinset k) \ pairFinset l)) hjk] at hsum
    have e2 : (pairFinset i ∪ pairFinset j ∪ pairFinset k) \ pairFinset j =
        pairFinset i ∪ pairFinset k := by
      have h := hsdiff3 (a := j) (b := i) (c := k) (Ne.symm hij) hjk
      rw [show pairFinset j ∪ pairFinset i ∪ pairFinset k =
          pairFinset i ∪ pairFinset j ∪ pairFinset k from by
        rw [Finset.union_comm (pairFinset j) (pairFinset i)]] at h
      exact h
    have e3 : (pairFinset i ∪ pairFinset j ∪ pairFinset k) \ pairFinset k =
        pairFinset i ∪ pairFinset j := by
      have h := hsdiff3 (a := k) (b := i) (c := j) (Ne.symm hik) (Ne.symm hjk)
      rw [show pairFinset k ∪ pairFinset i ∪ pairFinset j =
          pairFinset i ∪ pairFinset j ∪ pairFinset k from by
        ext x
        simp only [Finset.mem_union]
        tauto] at h
      exact h
    rw [hsdiff3 hij hik, e2, e3] at hsum
    linarith [hsum]
  have hPb : ∀ {p q r s' : Fin 4}, p ≠ q → p ≠ r → p ≠ s' → q ≠ r → q ≠ s' → r ≠ s' →
      ∀ α β : Bool,
      (B.alternatingFormCoeffs 4) a (pairFinset q ∪ {cf r α, cf s' β}) +
        (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}) = 0 := by
    intro p q r s' hpq hpr hps hqr hqs hrs α β
    have hne1 : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    have hne2 : p.val ≠ r.val := fun h => hpr (Fin.ext h)
    have hne3 : p.val ≠ s'.val := fun h => hps (Fin.ext h)
    have hne4 : q.val ≠ r.val := fun h => hqr (Fin.ext h)
    have hne5 : q.val ≠ s'.val := fun h => hqs (Fin.ext h)
    have hne6 : r.val ≠ s'.val := fun h => hrs (Fin.ext h)
    have hcfne : cf r α ≠ cf s' β := by
      intro h
      have h2 := congrArg (fun x : Fin 8 => x.val / 2) h
      rw [hcfdiv, hcfdiv] at h2
      exact hne6 h2
    have hdisj_singles : Disjoint (pairFinset p ∪ pairFinset q) {cf r α, cf s' β} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_union.mp hx1 with h | h
      · have h2 := hdiv p x h
        rcases Finset.mem_insert.mp hx2 with h3 | h3
        · rw [h3, hcfdiv] at h2
          exact hne2 h2.symm
        · rw [Finset.mem_singleton] at h3
          rw [h3, hcfdiv] at h2
          exact hne3 h2.symm
      · have h2 := hdiv q x h
        rcases Finset.mem_insert.mp hx2 with h3 | h3
        · rw [h3, hcfdiv] at h2
          exact hne4 h2.symm
        · rw [Finset.mem_singleton] at h3
          rw [h3, hcfdiv] at h2
          exact hne5 h2.symm
    have hScard : (pairFinset p ∪ pairFinset q ∪ {cf r α, cf s' β}).card = 6 := by
      rw [Finset.card_union_of_disjoint hdisj_singles,
        Finset.card_union_of_disjoint (hpairdisj hpq), card_pairFinset, card_pairFinset,
        Finset.card_pair hcfne]
    have hfilterS : Finset.univ.filter (fun l => pairFinset l ⊆
        pairFinset p ∪ pairFinset q ∪ {cf r α, cf s' β}) = {p, q} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hsub
        have hmem1 : (⟨2 * l.val, by have h := l.isLt; omega⟩ : Fin 8) ∈
            pairFinset p ∪ pairFinset q ∪ {cf r α, cf s' β} :=
          hsub (mem_pairFinset.mpr (Or.inl rfl))
        have hmem2 : (⟨2 * l.val + 1, by have h := l.isLt; omega⟩ : Fin 8) ∈
            pairFinset p ∪ pairFinset q ∪ {cf r α, cf s' β} :=
          hsub (mem_pairFinset.mpr (Or.inr rfl))
        have hl2 : (⟨2 * l.val, by have h := l.isLt; omega⟩ : Fin 8).val / 2 = l.val := by
          show (2 * l.val) / 2 = l.val; omega
        have hl21 : (⟨2 * l.val + 1, by have h := l.isLt; omega⟩ : Fin 8).val / 2 = l.val := by
          show (2 * l.val + 1) / 2 = l.val; omega
        rcases Finset.mem_union.mp hmem1 with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact Or.inl (Fin.ext (by have hd := hdiv p _ h; rwa [hl2] at hd))
          · exact Or.inr (Fin.ext (by have hd := hdiv q _ h; rwa [hl2] at hd))
        · rcases Finset.mem_insert.mp h with hcf | hcf
          · have hlr : l.val = r.val := by
              have h2 := congrArg (fun x : Fin 8 => x.val / 2) hcf
              rw [hcfdiv, hl2] at h2
              exact h2
            have hv : 2 * l.val = 2 * r.val + (if α then 1 else 0) :=
              congrArg Fin.val hcf
            have hα0 : (if α then (1 : ℕ) else 0) = 0 := by
              by_cases hα : α = true
              · exfalso
                rw [ite_eq_left hα] at hv
                omega
              · rw [ite_eq_right hα]
            rcases Finset.mem_union.mp hmem2 with h2 | h2
            · rcases Finset.mem_union.mp h2 with h2 | h2
              · have hd := hdiv p _ h2
                rw [hl21] at hd
                exact absurd (hd.symm.trans hlr) hne2
              · have hd := hdiv q _ h2
                rw [hl21] at hd
                exact absurd (hd.symm.trans hlr) hne4
            · rcases Finset.mem_insert.mp h2 with h2cf | h2cf
              · have hv1 : 2 * l.val + 1 = 2 * r.val + (if α then 1 else 0) :=
                  congrArg Fin.val h2cf
                exact absurd hv1 (by omega)
              · rw [Finset.mem_singleton] at h2cf
                have hls : l.val = s'.val := by
                  have h2 := congrArg (fun x : Fin 8 => x.val / 2) h2cf
                  rw [hcfdiv, hl21] at h2
                  exact h2
                exact absurd (hlr.symm.trans hls) hne6
          · rw [Finset.mem_singleton] at hcf
            have hls : l.val = s'.val := by
              have h2 := congrArg (fun x : Fin 8 => x.val / 2) hcf
              rw [hcfdiv, hl2] at h2
              exact h2
            have hv : 2 * l.val = 2 * s'.val + (if β then 1 else 0) :=
              congrArg Fin.val hcf
            have hβ0 : (if β then (1 : ℕ) else 0) = 0 := by
              by_cases hβ : β = true
              · exfalso
                rw [ite_eq_left hβ] at hv
                omega
              · rw [ite_eq_right hβ]
            rcases Finset.mem_union.mp hmem2 with h2 | h2
            · rcases Finset.mem_union.mp h2 with h2 | h2
              · have hd := hdiv p _ h2
                rw [hl21] at hd
                exact absurd (hd.symm.trans hls) hne3
              · have hd := hdiv q _ h2
                rw [hl21] at hd
                exact absurd (hd.symm.trans hls) hne5
            · rcases Finset.mem_insert.mp h2 with h2cf | h2cf
              · have hlr : l.val = r.val := by
                  have h22 := congrArg (fun x : Fin 8 => x.val / 2) h2cf
                  rw [hcfdiv, hl21] at h22
                  exact h22
                exact absurd (hls.symm.trans hlr) (Ne.symm hne6)
              · rw [Finset.mem_singleton] at h2cf
                have hv1 : 2 * l.val + 1 = 2 * s'.val + (if β then 1 else 0) :=
                  congrArg Fin.val h2cf
                exact absurd hv1 (by omega)
      · rintro (rfl | rfl)
        · exact Finset.subset_union_left.trans Finset.subset_union_left
        · exact Finset.subset_union_right.trans Finset.subset_union_left
    have hsum := hprimrel (pairFinset p ∪ pairFinset q ∪ {cf r α, cf s' β}) hScard
    rw [hfilterS] at hsum
    rw [Finset.sum_pair (f := fun l => (B.alternatingFormCoeffs 4) a ((pairFinset p ∪ pairFinset q ∪
      {cf r α, cf s' β}) \ pairFinset l)) hpq] at hsum
    have hsd1 := hsdiffS (a := p) (b := q) (u := cf r α) (v := cf s' β) hpq
      (by rw [hcfdiv]; exact fun h => hne2 h.symm)
      (by rw [hcfdiv]; exact fun h => hne3 h.symm)
    have hsd2 := hsdiffS (a := q) (b := p) (u := cf r α) (v := cf s' β) (Ne.symm hpq)
      (by rw [hcfdiv]; exact fun h => hne4 h.symm)
      (by rw [hcfdiv]; exact fun h => hne5 h.symm)
    rw [show pairFinset q ∪ pairFinset p ∪ {cf r α, cf s' β} =
        pairFinset p ∪ pairFinset q ∪ {cf r α, cf s' β} from by
      rw [Finset.union_comm (pairFinset q) (pairFinset p)]] at hsd2
    rw [hsd1, hsd2] at hsum
    exact hsum
  have hfc_apply : ∀ (t : Finset (Fin 8)) (h : t.card = 4),
      (B.alternatingFormCoeffs 4) a t = a (B ∘ t.orderEmbOfFin h) := by
    intro t h
    exact B.alternatingFormCoeffs_apply _ ⟨t, h⟩
  have hFcCompl : ∀ (s : Finset (Fin 8)) (hs : s.card = 4),
      (B.alternatingFormCoeffs 4) a sᶜ
        = ((Set.powersetCard.sign ⟨s, hs⟩).val : ℝ) * (B.alternatingFormCoeffs 4) a s :=
    primitive22_compl_relation B a cf hcfval hcfdiv hpartner_cf hslotcf hdiv hpairdisj
      hmem_pair hcompl_pair hΘrel hPb hPa hε_pair2 hSumP2pair
  have hsignsq : ∀ s : Set.powersetCard (Fin 8) 4,
      ((Set.powersetCard.sign s).val : ℝ) * ((Set.powersetCard.sign s).val : ℝ) = 1 := by
    intro s
    rcases Int.units_eq_one_or (Set.powersetCard.sign s) with h | h <;> simp [h]
  have hcompl_val : ∀ (s : Set.powersetCard (Fin (4 + 4)) 4)
      (hm : 4 + 4 = Fintype.card (Fin (4 + 4))),
      (Set.powersetCard.compl hm s).val = s.valᶜ := by
    intro s hm
    ext x
    simp [Set.powersetCard.coe_compl]
  have hFrameAA : pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a a (⇑B)
      = alternatingFormInner V 4 a a := by
    conv_lhs => rw [show (⇑B : Fin 8 → V) = ⇑B ∘ (id : Fin (4 + 4) → Fin (4 + 4)) from
      (Function.comp_id _).symm]
    rw [pairedWedge_apply_eq_sum (⇑B) (id : Fin (4 + 4) → Fin (4 + 4))
      a a, alternatingFormInner_eq_sum B a a]
    apply Finset.sum_congr rfl
    intro s _
    have hm : 4 + 4 = Fintype.card (Fin (4 + 4)) := by simp
    have hof : a (B ∘ Set.powersetCard.ofFinEmbEquiv.symm s)
        = (B.alternatingFormCoeffs 4) a s.val := by
      have he : (Set.powersetCard.ofFinEmbEquiv.symm s : Fin 4 → Fin 8)
          = s.val.orderEmbOfFin s.prop := rfl
      rw [he]
      exact (hfc_apply s.val s.prop).symm
    rw [hof]
    simp only [Function.id_comp]
    rw [← hfc_apply s.val s.prop,
      ← hfc_apply ((Set.powersetCard.compl hm s).val) ((Set.powersetCard.compl hm s).prop),
      hcompl_val s hm, hFcCompl s.val s.prop]
    have hsign_eq : ((Set.powersetCard.sign ⟨s.val, s.prop⟩).val : ℝ)
        = ((Set.powersetCard.sign s).val : ℝ) := rfl
    rw [hsign_eq]
    linear_combination ((B.alternatingFormCoeffs 4) a s.val * (B.alternatingFormCoeffs 4) a s.val) * hsignsq s
  have hcoe : ⇑B.toBasis = ⇑B := rfl
  rw [ContinuousAlternatingMap.apply_eq_det_mul
      (pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        a a) B.toBasis v,
    ContinuousAlternatingMap.apply_eq_det_mul (wedgePow ω 4) B.toBasis v, hcoe, hFrameAA,
    hFrameWedge]
  ring

end HodgeAtoms
