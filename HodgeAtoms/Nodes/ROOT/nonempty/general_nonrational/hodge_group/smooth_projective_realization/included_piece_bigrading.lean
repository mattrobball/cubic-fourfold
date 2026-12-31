module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.betti_direct_sum_conjugation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.included_piece_internal
import TauCeti.Algebra.DirectSum.Internal

@[expose] public section

open scoped TensorProduct
open TauCeti TauCeti.Hodge

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization

/-- The internal degreewise pieces with conjugation
assemble to a rational Hodge structure along the total coefficient comparison. -/
@[blueprint "included_piece_bigrading"]
theorem includedPieceBigrading
    {B V : ℕ → Type*}
    [∀ n, AddCommGroup (B n)] [∀ n, Module ℚ (B n)]
    [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)] [∀ n, Module ℚ (V n)]
    [FiniteDimensional ℚ (DirectSum ℕ B)]
    (j : ∀ n, B n →ₗ[ℚ] V n)
    (c : ∀ n, V n →ₛₗ[starRingEnd ℂ] V n)
    (hcfix : ∀ n b, c n (j n b) = j n b)
    (β : (ℂ ⊗[ℚ] DirectSum ℕ B) ≃ₗ[ℂ] DirectSum ℕ V)
    (hβ : ∀ z b, β (z ⊗ₜ[ℚ] b) = z • DirectSum.lmap j b)
    (Q : (p q : ℤ) → (n : ℕ) → Int.toNat p + Int.toNat q = n → Submodule ℂ (V n))
    (hpieces : ∀ n : ℕ,
      let F (pq : ↥(Finset.antidiagonal n)) :=
        Q (Int.ofNat pq.val.1) (Int.ofNat pq.val.2) n (Finset.mem_antidiagonal.mp pq.property)
      DirectSum.IsInternal F ∧ ∀ pq : ↥(Finset.antidiagonal n),
        (F pq).map (c n) =
          F ⟨(pq.val.2, pq.val.1), Finset.mem_antidiagonal.mpr
            ((Nat.add_comm _ _).trans (Finset.mem_antidiagonal.mp pq.property))⟩) :
    ∃ D : RationalHodgeStructure (DirectSum ℕ B), ∀ pq : ℤ × ℤ,
      D.piece pq = Submodule.comap β.toLinearMap
        (if 0 ≤ pq.1 ∧ 0 ≤ pq.2 then
          (Q pq.1 pq.2 (Int.toNat pq.1 + Int.toNat pq.2) rfl).map
            (DirectSum.lof ℂ ℕ V (Int.toNat pq.1 + Int.toNat pq.2))
        else ⊥) := by
  classical
  let P (p q : ℤ) (n : ℕ) : Submodule ℂ (V n) :=
    if h : Int.toNat p + Int.toNat q = n then Q p q n h else ⊥
  have hPB : ∀ p q : ℤ, P p q (Int.toNat p + Int.toNat q)
      = Q p q (Int.toNat p + Int.toNat q) rfl := by
    intro p q
    exact dite_eq_left rfl
  have hP : ∀ n : ℕ, DirectSum.IsInternal
      (fun ab : {ab : ℕ × ℕ // ab.1 + ab.2 = n} =>
        P (Int.ofNat ab.1.1) (Int.ofNat ab.1.2) n) := by
    intro n
    obtain ⟨hsum, _⟩ := hpieces n
    let e : {ab : ℕ × ℕ // ab.1 + ab.2 = n} ≃ ↥(Finset.antidiagonal n) := {
      toFun := fun ab => ⟨ab.1, Finset.mem_antidiagonal.mpr ab.2⟩
      invFun := fun pq => ⟨pq.1, Finset.mem_antidiagonal.mp pq.2⟩
      left_inv := fun ab => Subtype.ext rfl
      right_inv := fun pq => Subtype.ext rfl }
    have hQ : DirectSum.IsInternal (fun pq : ↥(Finset.antidiagonal n) =>
        Q (Int.ofNat pq.1.1) (Int.ofNat pq.1.2) n (Finset.mem_antidiagonal.mp pq.2)) := hsum
    have hcomp := DirectSum.IsInternal.comp_equiv hQ e
    convert hcomp using 1
    funext ab
    exact dite_eq_left ab.2
  let S (pq : ℤ × ℤ) : Submodule ℂ (DirectSum ℕ V) :=
    if 0 ≤ pq.1 ∧ 0 ≤ pq.2 then
      (Q pq.1 pq.2 (Int.toNat pq.1 + Int.toNat pq.2) rfl).map
        (DirectSum.lof ℂ ℕ V (Int.toNat pq.1 + Int.toNat pq.2))
    else ⊥
  let W (pq : ℤ × ℤ) : Submodule ℂ (ℂ ⊗[ℚ] DirectSum ℕ B) := (S pq).comap β.toLinearMap
  have hSpos (p q : ℤ) (h : 0 ≤ p ∧ 0 ≤ q) :
      S (p, q) = (P p q (Int.toNat p + Int.toNat q)).map
        (DirectSum.lof ℂ ℕ V (Int.toNat p + Int.toNat q)) := by
    rw [hPB]
    exact ite_eq_left h
  have hSneg (p q : ℤ) (h : ¬(0 ≤ p ∧ 0 ≤ q)) : S (p, q) = ⊥ :=
    ite_eq_right h
  have hSInternal : DirectSum.IsInternal S := by
    convert included_piece_internal P hP using 1
    funext pq
    rcases pq with ⟨p, q⟩
    change S (p, q) =
      if 0 ≤ p ∧ 0 ≤ q then
        (P p q (Int.toNat p + Int.toNat q)).map
          (DirectSum.lof ℂ ℕ V (Int.toNat p + Int.toNat q))
      else ⊥
    by_cases h : 0 ≤ p ∧ 0 ≤ q
    · rw [ite_eq_left h, hSpos p q h]
    · rw [ite_eq_right h, hSneg p q h]
  have hInternal : DirectSum.IsInternal W := by
    change DirectSum.IsInternal (fun pq => (S pq).comap β.toLinearMap)
    simp only [Submodule.comap_equiv_eq_map_symm]
    exact hSInternal.map_linearEquiv β.symm
  have hswap (p q : ℤ) (n : ℕ) (h : Int.toNat p + Int.toNat q = n)
      (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) :
      (P p q n).map (c n) = P q p n := by
    let pq : ↥(Finset.antidiagonal n) := ⟨(p.toNat, q.toNat), Finset.mem_antidiagonal.mpr h⟩
    have h' : Int.toNat q + Int.toNat p = n := (Nat.add_comm _ _).trans h
    have hp : P p q n = Q p q n h := dite_eq_left h
    have hq : P q p n = Q q p n h' := dite_eq_left h'
    rw [hp, hq]
    cases p with
    | negSucc p => omega
    | ofNat p =>
      cases q with
      | negSucc q => omega
      | ofNat q => exact (hpieces n).2 pq
  have hSConj (pq : ℤ × ℤ) (y : DirectSum ℕ V) (hy : y ∈ S pq) :
      DirectSum.map (fun n => (c n).toAddMonoidHom) y ∈ S pq.swap := by
    obtain ⟨p, q⟩ := pq
    change _ ∈ S (q, p)
    by_cases h : 0 ≤ p ∧ 0 ≤ q
    · have h' : 0 ≤ q ∧ 0 ≤ p := ⟨h.2, h.1⟩
      let n := Int.toNat p + Int.toNat q
      rw [hSpos p q h] at hy
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hy
      have hcV : c n v ∈ P q p n := by
        rw [← hswap p q n rfl h.1 h.2]
        exact Submodule.mem_map.mpr ⟨v, hv, rfl⟩
      have hTotal : DirectSum.map (fun k => (c k).toAddMonoidHom)
          (DirectSum.lof ℂ ℕ V n v) ∈ (P q p n).map (DirectSum.lof ℂ ℕ V n) := by
        refine Submodule.mem_map.mpr ⟨c n v, hcV, ?_⟩
        simp only [DirectSum.lof_eq_of, DirectSum.map_of, LinearMap.toAddMonoidHom_coe]
      have hDegree : Int.toNat q + Int.toNat p = n := Nat.add_comm _ _
      rw [hSpos q p h', hDegree]
      exact hTotal
    · rw [hSneg p q h, Submodule.mem_bot] at hy
      rw [hy, map_zero]
      exact (S (q, p)).zero_mem
  have hConj (pq : ℤ × ℤ) :
      (W pq).map (latticeConjugation (isBaseChange_ratTensorMap ℂ (DirectSum ℕ B))).toEquiv.toLinearMap =
        W pq.swap := by
    exact bettiDirectSumConjugation (B := B) (V := V) j c hcfix β.toLinearMap hβ
      S Prod.swap Prod.swap_swap hSConj pq
  have : Module.Finite ℂ (ℂ ⊗[ℚ] DirectSum ℕ B) := Module.Finite.base_change ℚ ℂ _
  have hIndep : iSupIndep W :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mp hInternal).1
  let : Fintype {pq : ℤ × ℤ // W pq ≠ ⊥} := hIndep.fintypeNeBotOfFiniteDimensional
  exact ⟨⟨W, hInternal, Set.finite_coe_iff.mpr (Finite.of_fintype _), hConj⟩, fun _ => rfl⟩

end HodgeAtoms

end
