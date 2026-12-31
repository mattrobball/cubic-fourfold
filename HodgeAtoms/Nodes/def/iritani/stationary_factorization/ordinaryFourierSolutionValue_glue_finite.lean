module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_basis_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_algebra
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.Sort
import Mathlib.Order.Hom.Basic
public noncomputable section
open AlgebraicGeometry
open scoped Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
namespace HodgeAtoms

/-- Ordinary Fourier solutions on every finite subalphabet with the same output, nonzero scalar normalization, zero primary origin, nonnegative exponent support and no repeated odd labels glue to a solution on the whole alphabet, preserving any pointwise condition on the coefficients. -/
theorem ordinaryFourierSolutionValue_glue_finite (Z : SmoothProjectiveComplexVariety)
    {B : Type} [LinearOrder B] (θ : B → ℤ)
    (χ : effectiveNumericalCurveClasses Z.structureMap → ℂ) (hχ : χ 0 = 1)
    (c : ℂ) (hc : c ≠ 0) :
    let D := effectiveNumericalCurveClasses Z.structureMap
    let H := OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ
    ∀ (out : D × ℤ → (B →₀ ℕ) → ℤ → H)
      (P : D × ℤ → (B →₀ ℕ) → H → Polynomial H → Prop),
    (∀ U : Finset B,
      ∃ (t : D × ℤ → (↥U →₀ ℕ) → H) (v : D × ℤ → (↥U →₀ ℕ) → Polynomial H),
        t 0 0 = 0 ∧ v 0 0 = Polynomial.C (c • (1 : H)) ∧
        (∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd (θ b.1) ∧ 1 < m b) →
          t x m = 0 ∧ v x m = 0) ∧
        (∀ x m, P x (m.embDomain (Function.Embedding.subtype _)) (t x m) (v x m)) ∧
        OrdinaryFourierSolutionValue Z (fun b : ↥U => θ b.1) (fun d => (d, 0)) χ t v
          (fun x m => out x (m.embDomain (Function.Embedding.subtype _)))) →
      ∃ (t : D × ℤ → (B →₀ ℕ) → H) (v : D × ℤ → (B →₀ ℕ) → Polynomial H),
        t 0 0 = 0 ∧ v 0 0 = Polynomial.C (c • (1 : H)) ∧
        (∀ x m, x.2 < 0 ∨ (∃ b : B, Odd (θ b) ∧ 1 < m b) →
          t x m = 0 ∧ v x m = 0) ∧
        (∀ x m, P x m (t x m) (v x m)) ∧
        OrdinaryFourierSolutionValue Z θ (fun d => (d, 0)) χ t v
          out := by
  dsimp only
  intro out P hfin
  let D := effectiveNumericalCurveClasses Z.structureMap
  let H := OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ
  -- Step 1: Raw-term reindexing along any order embedding of bulk alphabets.
  have hsort_emb : ∀ {J J' : Type} [LinearOrder J] [LinearOrder J'] (e : J ↪o J') (n : J →₀ ℕ),
      (n.embDomain e.toEmbedding).toMultiset.sort = (n.toMultiset.sort).map e := by
    intro J J' _ _ e n
    rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.toMultiset_map]
    exact (Multiset.map_sort (f := (e : J → J')) (s := n.toMultiset) (r := (· ≤ ·))
      (r' := (· ≤ ·)) (fun a _ b _ => e.le_iff_le.symm)).symm
  have hemb_finsum :
      ∀ {J J' : Type} [LinearOrder J] [LinearOrder J']
        (e : J ↪o J') (θ' : J' → ℤ)
        {N : ℕ} (b : Module.Basis (Fin N) ℂ H) (deg : Fin N → ℕ)
        (B_pair : H ≃ₗ[ℂ] Module.Dual ℂ H)
        (cor : D → ℕ → List H → Module.Dual ℂ H)
        (τ' : D × ℤ → (J' →₀ ℕ) → H) (v' : D × ℤ → (J' →₀ ℕ) → Polynomial H)
        (l : D × ℤ) (m : J →₀ ℕ) (z : ℤ),
        let term := ordinaryFourierSolutionRawTerm (fun j => θ' (e j)) (fun d => (d, 0)) χ
          b deg B_pair cor
          (fun x n => τ' x (n.embDomain e.toEmbedding))
          (fun x n => v' x (n.embDomain e.toEmbedding)) l m z
        let term' := ordinaryFourierSolutionRawTerm θ' (fun d => (d, 0)) χ
          b deg B_pair cor τ' v' l (m.embDomain e.toEmbedding) z
        ((Function.support term).Finite ↔ (Function.support term').Finite) ∧
          ((Function.support term).Finite → ∑ᶠ t', term' t' = ∑ᶠ t, term t) := by
    intro J J' _ _ e θ' N b deg B_pair cor τ' v' l m z
    dsimp only
    let lift :
        D × ℕ × Fin N × ((D × ℤ) × (J →₀ ℕ)) × List (Fin N × ((D × ℤ) × (J →₀ ℕ))) →
        D × ℕ × Fin N × ((D × ℤ) × (J' →₀ ℕ)) × List (Fin N × ((D × ℤ) × (J' →₀ ℕ))) :=
      fun t =>
        (t.1, t.2.1, t.2.2.1, (t.2.2.2.1.1, t.2.2.2.1.2.embDomain e.toEmbedding),
          t.2.2.2.2.map fun x => (x.1, (x.2.1, x.2.2.embDomain e.toEmbedding)))
    have hinj_emb : Function.Injective (Finsupp.embDomain e.toEmbedding : (J →₀ ℕ) → (J' →₀ ℕ)) :=
      Finsupp.embDomain_injective e.toEmbedding
    have hinj : Function.Injective lift := by
      rintro ⟨d₁, k₁, a₁, v₁, fs₁⟩ ⟨d₂, k₂, a₂, v₂, fs₂⟩ h
      simp only [lift, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, hvEq, hfsEq⟩
      have hv : v₁ = v₂ := by
        rcases v₁ with ⟨q₁, m₁⟩
        rcases v₂ with ⟨q₂, m₂⟩
        exact Prod.ext hvEq.1 (hinj_emb hvEq.2)
      have hmapInj :
          Function.Injective
            (fun x : Fin N × ((D × ℤ) × (J →₀ ℕ)) => (x.1, (x.2.1, x.2.2.embDomain e.toEmbedding))) := by
        rintro ⟨i₁, q₁, m₁⟩ ⟨i₂, q₂, m₂⟩ h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, hm⟩
        exact congrArg (fun n => (i₁, (q₁, n))) (hinj_emb hm)
      have hfs : fs₁ = fs₂ := (List.map_injective_iff.mpr hmapInj) hfsEq
      rw [hv, hfs]
    have hsum_emb : ∀ (ls : List (J →₀ ℕ)),
        (ls.map (Finsupp.embDomain e.toEmbedding)).sum = ls.sum.embDomain e.toEmbedding := by
      intro ls
      induction ls with
      | nil => simp [Finsupp.embDomain_zero]
      | cons n ns ih =>
        simp only [List.map_cons, List.sum_cons, ih, Finsupp.embDomain_add]
    have hpt : ∀ t,
        ordinaryFourierSolutionRawTerm θ' (fun d => (d, 0)) χ b deg B_pair cor τ' v'
            l (m.embDomain e.toEmbedding) z (lift t) =
          ordinaryFourierSolutionRawTerm (fun j => θ' (e j)) (fun d => (d, 0)) χ b deg B_pair cor
            (fun x n => τ' x (n.embDomain e.toEmbedding))
            (fun x n => v' x (n.embDomain e.toEmbedding)) l m z t := by
      rintro ⟨d, k, a, vIndex, factors⟩
      let mapBlock : (D × ℤ) × (J →₀ ℕ) → (D × ℤ) × (J' →₀ ℕ) :=
        fun y => (y.1, y.2.embDomain e.toEmbedding)
      let mapFac : Fin N × ((D × ℤ) × (J →₀ ℕ)) → Fin N × ((D × ℤ) × (J' →₀ ℕ)) :=
        fun x => (x.1, mapBlock x.2)
      let blocks := vIndex :: factors.map Prod.snd
      let blocks' := mapBlock vIndex :: (factors.map mapFac).map Prod.snd
      have hblocks_eq : blocks' = blocks.map mapBlock := by
        simp only [blocks', blocks, List.map_cons, List.map_map]
        rfl
      have hlabels : (factors.map mapFac).map Prod.fst = factors.map Prod.fst := by
        simp only [List.map_map]
        rfl
      have hblocks_fst : blocks'.map Prod.fst = blocks.map Prod.fst := by
        rw [hblocks_eq, List.map_map]
        rfl
      have hblocks_snd_sum :
          (blocks'.map Prod.snd).sum = (blocks.map Prod.snd).sum.embDomain e.toEmbedding := by
        rw [hblocks_eq, List.map_map]
        have hfun : (Prod.snd ∘ mapBlock) = (Finsupp.embDomain e.toEmbedding ∘ Prod.snd) := by
          funext y; rfl
        rw [hfun, ← List.map_map]
        exact hsum_emb (blocks.map Prod.snd)
      have hword :
          (blocks'.flatMap fun x => x.2.toMultiset.sort) =
            (blocks.flatMap fun x => x.2.toMultiset.sort).map e := by
        rw [hblocks_eq, List.flatMap_map, List.map_flatMap]
        refine List.flatMap_congr fun x _ => ?_
        exact hsort_emb e x.2
      have hsign :
          bulkKoszulSign θ' (blocks'.flatMap fun x => x.2.toMultiset.sort).get =
            bulkKoszulSign (fun j => θ' (e j)) (blocks.flatMap fun x => x.2.toMultiset.sort).get := by
        rw [hword]
        exact bulkKoszulSign_map_get e θ' _
      have hodd_iff :
          (∃ j', Odd (θ' j') ∧ 1 < (m.embDomain e.toEmbedding) j') ↔
            (∃ j, Odd (θ' (e j)) ∧ 1 < m j) := by
        constructor
        · rintro ⟨j', hodd', hgt⟩
          by_cases hj' : j' ∈ Set.range e.toEmbedding
          · obtain ⟨j, rfl⟩ := hj'
            rw [Finsupp.embDomain_apply_self] at hgt
            exact ⟨j, hodd', hgt⟩
          · rw [Finsupp.embDomain_of_notMem_range _ _ _ hj'] at hgt
            omega
        · rintro ⟨j, hodd, hgt⟩
          exact ⟨e j, hodd, by
            change 1 < (m.embDomain e.toEmbedding) (e.toEmbedding j)
            rwa [Finsupp.embDomain_apply_self]⟩
      have hfactorList :
          ((factors.map mapFac).map fun x => b.repr (τ' x.2.1 x.2.2) x.1) =
            factors.map fun x => b.repr (τ' x.2.1 (x.2.2.embDomain e.toEmbedding)) x.1 := by
        simp only [List.map_map]
        rfl
      have hcond :
          ((d, (0 : ℤ)) + (blocks'.map Prod.fst).sum ≠ l ∨
            (blocks'.map Prod.snd).sum ≠ m.embDomain e.toEmbedding ∨
            (k : ℤ) < z ∨ ¬ ((factors.map mapFac).map Prod.fst).Pairwise (· ≤ ·) ∨
            (∃ j', Odd (θ' j') ∧ 1 < (m.embDomain e.toEmbedding) j')) ↔
          ((d, (0 : ℤ)) + (blocks.map Prod.fst).sum ≠ l ∨
            (blocks.map Prod.snd).sum ≠ m ∨
            (k : ℤ) < z ∨ ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
            (∃ j, Odd (θ' (e j)) ∧ 1 < m j)) := by
        rw [hblocks_fst, hblocks_snd_sum, hinj_emb.ne_iff, hlabels, hodd_iff]
      dsimp only [blocks', blocks, mapFac, mapBlock] at hcond hsign hfactorList hlabels
      rw [ordinaryFourierSolutionRawTerm_def, ordinaryFourierSolutionRawTerm_def]
      dsimp only [lift]
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd (hcond.mp h1) h2
      · exact absurd (hcond.mpr h3) h1
      · rw [hsign, hfactorList, hlabels]
    have hzero : ∀ t', (∀ t, lift t ≠ t') →
        ordinaryFourierSolutionRawTerm θ' (fun d => (d, 0)) χ b deg B_pair cor τ' v'
          l (m.embDomain e.toEmbedding) z t' = 0 := by
      rintro ⟨d, k, a, ⟨vq, vmm⟩, factors⟩ hout
      by_contra hne
      have hguard : ¬ ((d, (0 : ℤ)) + (((vq, vmm) :: factors.map Prod.snd).map Prod.fst).sum ≠ l ∨
          (((vq, vmm) :: factors.map Prod.snd).map Prod.snd).sum ≠ m.embDomain e.toEmbedding ∨
          (k : ℤ) < z ∨ ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
          (∃ j', Odd (θ' j') ∧ 1 < (m.embDomain e.toEmbedding) j')) := by
        intro hg
        apply hne
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        exact ite_eq_left hg
      push Not at hguard
      have hm_eq : vmm + (factors.map fun x => x.2.2).sum = m.embDomain e.toEmbedding := by
        simpa only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] using hguard.2.1
      have hlist_apply : ∀ (ls : List (J' →₀ ℕ)) (j' : J'),
          ls.sum j' = (ls.map fun n => n j').sum := by
        intro ls j'
        induction ls with
        | nil => simp
        | cons n ns ih => simp only [List.sum_cons, List.map_cons, Finsupp.add_apply, ih]
      have hlist_zero : ∀ (ls : List (J' →₀ ℕ)) (j' : J'),
          (ls.map fun n => n j').sum = 0 → ∀ n ∈ ls, n j' = 0 := by
        intro ls j'
        induction ls with
        | nil => intro _ _ h; cases h
        | cons n ns ih =>
          intro hsum y hy
          simp only [List.map_cons, List.sum_cons] at hsum
          rcases List.mem_cons.mp hy with rfl | hy'
          · omega
          · exact ih (by omega) y hy'
      have hvanish : ∀ j' : J', j' ∉ Set.range e.toEmbedding →
          vmm j' = 0 ∧ ∀ x ∈ factors, x.2.2 j' = 0 := by
        intro j' hj'
        have hsum0 : vmm j' + ((factors.map fun x => x.2.2).map fun n => n j').sum = 0 := by
          have := congrArg (fun f : J' →₀ ℕ => f j') hm_eq
          rw [Finsupp.add_apply, hlist_apply,
            Finsupp.embDomain_of_notMem_range _ _ _ hj'] at this
          exact this
        refine ⟨by omega, fun x hx => ?_⟩
        exact hlist_zero (factors.map fun x => x.2.2) j' (by omega) x.2.2
          (List.mem_map.mpr ⟨x, hx, rfl⟩)
      have hvmm_supp : (vmm.support : Set J') ⊆ Set.range e.toEmbedding := by
        intro j' hj'
        by_contra hnot
        exact (Finsupp.mem_support_iff.mp hj') (hvanish j' hnot).1
      have hfac_supp : ∀ x ∈ factors, (x.2.2.support : Set J') ⊆ Set.range e.toEmbedding := by
        intro x hx j' hj'
        by_contra hnot
        exact (Finsupp.mem_support_iff.mp hj') ((hvanish j' hnot).2 x hx)
      let vmm0 : J →₀ ℕ := Finsupp.comapDomain e.toEmbedding vmm e.toEmbedding.injective.injOn
      let factors0 : List (Fin N × ((D × ℤ) × (J →₀ ℕ))) :=
        factors.map fun x =>
          (x.1, (x.2.1, Finsupp.comapDomain e.toEmbedding x.2.2 e.toEmbedding.injective.injOn))
      apply hout (d, k, a, (vq, vmm0), factors0)
      have hvmm_eq : vmm0.embDomain e.toEmbedding = vmm :=
        Finsupp.embDomain_comapDomain hvmm_supp
      have hfac_eq :
          (factors0.map fun x => (x.1, (x.2.1, x.2.2.embDomain e.toEmbedding))) = factors := by
        dsimp only [factors0]
        rw [List.map_map]
        conv_rhs => rw [← List.map_id factors]
        refine List.map_congr_left fun x hx => ?_
        dsimp only [Function.comp_apply, id_eq]
        rw [Finsupp.embDomain_comapDomain (hfac_supp x hx)]
      dsimp only [lift]
      rw [hvmm_eq, hfac_eq]
    have hsupp :
        Function.support
            (ordinaryFourierSolutionRawTerm θ' (fun d => (d, 0)) χ b deg B_pair cor τ' v'
              l (m.embDomain e.toEmbedding) z) =
          lift ''
            Function.support
              (ordinaryFourierSolutionRawTerm (fun j => θ' (e j)) (fun d => (d, 0)) χ
                b deg B_pair cor
                (fun x n => τ' x (n.embDomain e.toEmbedding))
                (fun x n => v' x (n.embDomain e.toEmbedding)) l m z) := by
      ext t'
      constructor
      · intro ht'
        rw [Function.mem_support] at ht'
        by_contra hnot
        have hnot' : ∀ t, lift t ≠ t' := by
          intro t hteq
          apply hnot
          refine ⟨t, ?_, hteq⟩
          rw [Function.mem_support]
          intro hzeroT
          apply ht'
          rw [← hteq, hpt t]
          exact hzeroT
        exact ht' (hzero t' hnot')
      · rintro ⟨t, htmem, rfl⟩
        rw [Function.mem_support] at htmem ⊢
        rw [hpt t]
        exact htmem
    have hsuppFin :
        (Function.support
            (ordinaryFourierSolutionRawTerm (fun j => θ' (e j)) (fun d => (d, 0)) χ
              b deg B_pair cor
              (fun x n => τ' x (n.embDomain e.toEmbedding))
              (fun x n => v' x (n.embDomain e.toEmbedding)) l m z)).Finite ↔
          (Function.support
            (ordinaryFourierSolutionRawTerm θ' (fun d => (d, 0)) χ b deg B_pair cor τ' v'
              l (m.embDomain e.toEmbedding) z)).Finite := by
      constructor
      · intro hf
        rw [hsupp]
        exact hf.image _
      · intro hf'
        have himage :
            (lift ''
              Function.support
                (ordinaryFourierSolutionRawTerm (fun j => θ' (e j)) (fun d => (d, 0)) χ
                  b deg B_pair cor
                  (fun x n => τ' x (n.embDomain e.toEmbedding))
                  (fun x n => v' x (n.embDomain e.toEmbedding)) l m z)).Finite := by
          rw [← hsupp]
          exact hf'
        exact Set.Finite.of_finite_image himage hinj.injOn
    refine ⟨hsuppFin, ?_⟩
    intro hf
    let S := hf.toFinset
    have hsub_orig :
        Function.support
            (ordinaryFourierSolutionRawTerm (fun j => θ' (e j)) (fun d => (d, 0)) χ
              b deg B_pair cor
              (fun x n => τ' x (n.embDomain e.toEmbedding))
              (fun x n => v' x (n.embDomain e.toEmbedding)) l m z) ⊆ ↑S :=
      fun t htmem => hf.mem_toFinset.mpr htmem
    have hsub_ext :
        Function.support
            (ordinaryFourierSolutionRawTerm θ' (fun d => (d, 0)) χ b deg B_pair cor τ' v'
              l (m.embDomain e.toEmbedding) z) ⊆ ↑(S.image lift) := by
      intro t' ht'
      rw [Finset.mem_coe, Finset.mem_image]
      have htmem' :
          t' ∈ lift ''
            Function.support
              (ordinaryFourierSolutionRawTerm (fun j => θ' (e j)) (fun d => (d, 0)) χ
                b deg B_pair cor
                (fun x n => τ' x (n.embDomain e.toEmbedding))
                (fun x n => v' x (n.embDomain e.toEmbedding)) l m z) := by
        rw [← hsupp]
        exact ht'
      obtain ⟨t, ht, rfl⟩ := htmem'
      exact ⟨t, hf.mem_toFinset.mpr ht, rfl⟩
    rw [finsum_eq_sum_of_support_subset _ hsub_ext,
      Finset.sum_image (fun x _ y _ h => hinj h)]
    have hcongr :
        ∑ t ∈ S, ordinaryFourierSolutionRawTerm θ' (fun d => (d, 0)) χ b deg B_pair cor τ' v'
            l (m.embDomain e.toEmbedding) z (lift t) =
          ∑ t ∈ S, ordinaryFourierSolutionRawTerm (fun j => θ' (e j)) (fun d => (d, 0)) χ
            b deg B_pair cor
            (fun x n => τ' x (n.embDomain e.toEmbedding))
            (fun x n => v' x (n.embDomain e.toEmbedding)) l m z t :=
      Finset.sum_congr rfl fun t _ => hpt t
    rw [hcongr, ← finsum_eq_sum_of_support_subset _ hsub_orig]
  -- Step 2: Choose finite-subalphabet solutions and prove compatibility for U ⊆ V.
  choose tU vU htU0 hvU0 hsuppU hPU hsolU using hfin
  let ιU : ∀ (U : Finset B), ↥U ↪o B := fun U =>
    ⟨Function.Embedding.subtype (· ∈ U), fun {_ _} => Iff.rfl⟩
  let ιUV : ∀ {U V : Finset B}, U ⊆ V → ↥U ↪o ↥V := fun {U V} hUV =>
    ⟨⟨fun b => ⟨b.1, hUV b.2⟩, fun a b h => Subtype.ext (congrArg (Subtype.val : ↥V → B) h)⟩,
      fun {_ _} => Iff.rfl⟩
  have hemb_comp : ∀ {U V : Finset B} (hUV : U ⊆ V) (m : ↥U →₀ ℕ),
      (m.embDomain (ιUV hUV).toEmbedding).embDomain (Function.Embedding.subtype (· ∈ V)) =
        m.embDomain (Function.Embedding.subtype (· ∈ U)) := by
    intro U V hUV m
    ext b
    by_cases hbU : b ∈ U
    · have hbV : b ∈ V := hUV hbU
      have h1 : (m.embDomain (ιUV hUV).toEmbedding).embDomain
          (Function.Embedding.subtype (· ∈ V)) ((Function.Embedding.subtype (· ∈ V)) ⟨b, hbV⟩) =
          (m.embDomain (ιUV hUV).toEmbedding) ⟨b, hbV⟩ :=
        Finsupp.embDomain_apply_self _ _ _
      have h2 : (m.embDomain (ιUV hUV).toEmbedding) ((ιUV hUV).toEmbedding ⟨b, hbU⟩) =
          m ⟨b, hbU⟩ :=
        Finsupp.embDomain_apply_self _ _ _
      have h3 : m.embDomain (Function.Embedding.subtype (· ∈ U))
          ((Function.Embedding.subtype (· ∈ U)) ⟨b, hbU⟩) = m ⟨b, hbU⟩ :=
        Finsupp.embDomain_apply_self _ _ _
      exact h1.trans (h2.trans h3.symm)
    · have hnotU : b ∉ Set.range (Function.Embedding.subtype (· ∈ U)) := by
        rintro ⟨⟨x, hx⟩, rfl⟩
        exact hbU hx
      rw [Finsupp.embDomain_of_notMem_range _ _ _ hnotU]
      by_cases hbV : b ∈ V
      · have h1 : (m.embDomain (ιUV hUV).toEmbedding).embDomain
            (Function.Embedding.subtype (· ∈ V)) ((Function.Embedding.subtype (· ∈ V)) ⟨b, hbV⟩) =
            (m.embDomain (ιUV hUV).toEmbedding) ⟨b, hbV⟩ :=
          Finsupp.embDomain_apply_self _ _ _
        have hnotUV : (⟨b, hbV⟩ : ↥V) ∉ Set.range (ιUV hUV).toEmbedding := by
          rintro ⟨⟨x, hx⟩, hEq⟩
          have hxEq : x = b := congrArg Subtype.val hEq
          exact hbU (hxEq ▸ hx)
        exact h1.trans (Finsupp.embDomain_of_notMem_range _ _ _ hnotUV)
      · have hnotV : b ∉ Set.range (Function.Embedding.subtype (· ∈ V)) := by
          rintro ⟨⟨x, hx⟩, rfl⟩
          exact hbV hx
        exact Finsupp.embDomain_of_notMem_range _ _ _ hnotV
  obtain ⟨N0, b0, deg0, _, _, _, hdeg0⟩ := exists_homogeneousBasis_with_one Z
  have hcompat : ∀ {U V : Finset B} (hUV : U ⊆ V),
      tU U = (fun x m => tU V x (m.embDomain (ιUV hUV).toEmbedding)) ∧
      vU U = (fun x m => vU V x (m.embDomain (ιUV hUV).toEmbedding)) := by
    intro U V hUV
    let tRes : D × ℤ → (↥U →₀ ℕ) → H := fun x m => tU V x (m.embDomain (ιUV hUV).toEmbedding)
    let vRes : D × ℤ → (↥U →₀ ℕ) → Polynomial H := fun x m => vU V x (m.embDomain (ιUV hUV).toEmbedding)
    have htRes0 : tRes (0, 0) 0 = 0 := by
      dsimp only [tRes]
      rw [Finsupp.embDomain_zero]
      exact htU0 V
    have hvRes0 : vRes (0, 0) 0 = Polynomial.C (c • (1 : H)) := by
      dsimp only [vRes]
      rw [Finsupp.embDomain_zero]
      exact hvU0 V
    have hsuppRes : ∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd (θ b.1) ∧ 1 < m b) →
        tRes x m = 0 ∧ vRes x m = 0 := by
      intro x m hcond
      refine hsuppU V x (m.embDomain (ιUV hUV).toEmbedding) ?_
      rcases hcond with hneg | ⟨b, hodd, hgt⟩
      · exact Or.inl hneg
      · refine Or.inr ⟨ιUV hUV b, hodd, ?_⟩
        change 1 < (m.embDomain (ιUV hUV).toEmbedding) ((ιUV hUV).toEmbedding b)
        rwa [Finsupp.embDomain_apply_self]
    have hsolRes :
        OrdinaryFourierSolutionValue Z (fun b : ↥U => θ b.1) (fun d => (d, 0)) χ tRes vRes
          (fun x m => out x (m.embDomain (Function.Embedding.subtype (· ∈ U)))) := by
      have hV := (ordinaryFourierSolutionValue_def_rawTerm Z (fun b : ↥V => θ b.1)
        (fun d => (d, 0)) χ (tU V) (vU V)
        (fun x m => out x (m.embDomain (Function.Embedding.subtype (· ∈ V))))).mp (hsolU V)
      dsimp only at hV
      obtain ⟨B_pair, cor, hIn, hterms⟩ := hV
      rw [ordinaryFourierSolutionValue_def_rawTerm]
      dsimp only
      refine ⟨B_pair, cor, hIn, ?_⟩
      intro N b deg hdeg l m z
      have htermV := hterms N b deg hdeg l (m.embDomain (ιUV hUV).toEmbedding) z
      have hfs := hemb_finsum (ιUV hUV) (fun b : ↥V => θ b.1) b deg B_pair cor (tU V) (vU V) l m z
      dsimp only at hfs
      refine ⟨hfs.1.mpr htermV.1, ?_⟩
      rw [← hemb_comp hUV m, htermV.2]
      exact hfs.2 (hfs.1.mpr htermV.1)
    exact ordinaryFourierSolutionValue_unique Z (fun b : ↥U => θ b.1) χ hχ c hc N0 b0 deg0 hdeg0
      (fun x m => out x (m.embDomain (Function.Embedding.subtype (· ∈ U))))
      (htU0 U) htRes0 (hvU0 U) hvRes0 (hsuppU U) hsuppRes (hsolU U) hsolRes
  -- Step 3: Glue into global `(t, v)` and verify all conditions.
  let restr : ∀ (V : Finset B), (B →₀ ℕ) → (↥V →₀ ℕ) :=
    fun V m => Finsupp.comapDomain (ιU V).toEmbedding m (ιU V).toEmbedding.injective.injOn
  have hemb_restr : ∀ {V : Finset B} {m : B →₀ ℕ}, m.support ⊆ V →
      (restr V m).embDomain (Function.Embedding.subtype (· ∈ V)) = m := by
    intro V m hsub
    have hrange : (m.support : Set B) ⊆ Set.range (ιU V).toEmbedding := by
      intro b hb
      exact ⟨⟨b, hsub hb⟩, rfl⟩
    exact Finsupp.embDomain_comapDomain hrange
  let t : D × ℤ → (B →₀ ℕ) → H := fun x m => tU m.support x (restr m.support m)
  let v : D × ℤ → (B →₀ ℕ) → Polynomial H := fun x m => vU m.support x (restr m.support m)
  have hrestr_emb_eq : ∀ {V : Finset B} {m : B →₀ ℕ} (hsub : m.support ⊆ V),
      (restr m.support m).embDomain (ιUV hsub).toEmbedding = restr V m := by
    intro V m hsub
    ext b
    by_cases hb : b.1 ∈ m.support
    · have h1 : (restr m.support m).embDomain (ιUV hsub).toEmbedding ((ιUV hsub).toEmbedding ⟨b.1, hb⟩) =
          restr m.support m ⟨b.1, hb⟩ :=
        Finsupp.embDomain_apply_self _ _ _
      exact h1
    · have hnot : b ∉ Set.range (ιUV hsub).toEmbedding := by
        rintro ⟨⟨x, hx⟩, hEq⟩
        have hxEq : x = b.1 := congrArg Subtype.val hEq
        exact hb (hxEq ▸ hx)
      rw [Finsupp.embDomain_of_notMem_range _ _ _ hnot]
      exact (Finsupp.notMem_support_iff.mp hb).symm
  have hglob_eq_V : ∀ (V : Finset B) (x : D × ℤ) (m : B →₀ ℕ), m.support ⊆ V →
      t x m = tU V x (restr V m) ∧ v x m = vU V x (restr V m) := by
    intro V x m hsub
    obtain ⟨htEq, hvEq⟩ := hcompat hsub
    refine ⟨?_, ?_⟩
    · calc t x m = tU m.support x (restr m.support m) := rfl
        _ = tU V x ((restr m.support m).embDomain (ιUV hsub).toEmbedding) := by rw [htEq]
        _ = tU V x (restr V m) := by rw [hrestr_emb_eq hsub]
    · calc v x m = vU m.support x (restr m.support m) := rfl
        _ = vU V x ((restr m.support m).embDomain (ιUV hsub).toEmbedding) := by rw [hvEq]
        _ = vU V x (restr V m) := by rw [hrestr_emb_eq hsub]
  have hglob_on_emb : ∀ (V : Finset B),
      (fun x n => t x (n.embDomain (ιU V).toEmbedding)) = tU V ∧
      (fun x n => v x (n.embDomain (ιU V).toEmbedding)) = vU V := by
    intro V
    have hpair : ∀ x (n : ↥V →₀ ℕ),
        t x (n.embDomain (ιU V).toEmbedding) = tU V x n ∧
        v x (n.embDomain (ιU V).toEmbedding) = vU V x n := by
      intro x n
      have hsupp_sub : (n.embDomain (ιU V).toEmbedding).support ⊆ V := by
        intro b hb
        rw [Finsupp.support_embDomain, Finset.mem_map] at hb
        obtain ⟨⟨y, hy⟩, _, rfl⟩ := hb
        exact hy
      have hre : restr V (n.embDomain (ιU V).toEmbedding) = n :=
        Finsupp.comapDomain_embDomain (ιU V).toEmbedding n
      simpa only [hre] using hglob_eq_V V x (n.embDomain (ιU V).toEmbedding) hsupp_sub
    exact ⟨funext fun x => funext fun n => (hpair x n).1,
      funext fun x => funext fun n => (hpair x n).2⟩
  refine ⟨t, v, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [t, restr]
    rw [Finsupp.comapDomain_zero]
    exact htU0 _
  · dsimp only [v, restr]
    rw [Finsupp.comapDomain_zero]
    exact hvU0 _
  · intro x m hcond
    refine hsuppU m.support x (restr m.support m) ?_
    rcases hcond with hneg | ⟨b, hodd, hgt⟩
    · exact Or.inl hneg
    · have hb : b ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
      exact Or.inr ⟨⟨b, hb⟩, hodd, hgt⟩
  · intro x m
    have hP := hPU m.support x (restr m.support m)
    rwa [hemb_restr (Finset.Subset.refl m.support)] at hP
  · have hEmpty := (ordinaryFourierSolutionValue_def_rawTerm Z (fun b : ↥(∅ : Finset B) => θ b.1)
      (fun d => (d, 0)) χ (tU ∅) (vU ∅)
      (fun x m => out x (m.embDomain (Function.Embedding.subtype (· ∈ (∅ : Finset B)))))).mp (hsolU ∅)
    dsimp only at hEmpty
    obtain ⟨B_pair, cor, hIn, _⟩ := hEmpty
    rw [ordinaryFourierSolutionValue_def_rawTerm]
    dsimp only
    refine ⟨B_pair, cor, hIn, ?_⟩
    intro N b deg hdeg l m z
    let V : Finset B := m.support
    let mV : ↥V →₀ ℕ := restr V m
    have hmV_emb : mV.embDomain (ιU V).toEmbedding = m :=
      hemb_restr (Finset.Subset.refl V)
    have hV := (ordinaryFourierSolutionValue_def_rawTerm Z (fun b : ↥V => θ b.1)
      (fun d => (d, 0)) χ (tU V) (vU V)
      (fun x n => out x (n.embDomain (Function.Embedding.subtype (· ∈ V))))).mp (hsolU V)
    dsimp only at hV
    obtain ⟨B_V, cor_V, hIn_V, hterms_V⟩ := hV
    obtain ⟨hB_eq, hcor_eq⟩ := ordinaryFundamentalSolutionInputs_unique Z B_pair B_V cor cor_V hIn hIn_V
    subst hB_eq
    subst hcor_eq
    have htermV := hterms_V N b deg hdeg l mV z
    have hfs := hemb_finsum (ιU V) θ b deg B_pair cor t v l mV z
    dsimp only at hfs
    obtain ⟨htEq, hvEq⟩ := hglob_on_emb V
    rw [htEq, hvEq, hmV_emb] at hfs
    refine ⟨hfs.1.mp htermV.1, ?_⟩
    have hout_eq : out l m z = out l (mV.embDomain (Function.Embedding.subtype (· ∈ V))) z := by
      rw [hmV_emb]
    rw [hout_eq, htermV.2]
    exact (hfs.2 htermV.1).symm

end HodgeAtoms
