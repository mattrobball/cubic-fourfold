module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.DualNumber
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.normal_unobstructed

public section

namespace HodgeAtoms

/-- The first-order term of cubic restriction to graphs ranges over all binary cubics. -/
@[blueprint "fano_graph_first_order_cubic_span"]
theorem fano_graph_first_order_cubic_span
    (Fpoly : MvPolynomial (Fin 6) ℂ) (hF : Fpoly.IsHomogeneous 3)
    (hgradient : ∀ u : Fin 6 → ℂ, u ≠ 0 → MvPolynomial.eval u Fpoly = 0 →
      ∃ k, MvPolynomial.eval u (MvPolynomial.pderiv k Fpoly) ≠ 0)
    (e : Fin 2 ⊕ Fin 4 ≃ Fin 6) (a : Fin 4 → Fin 2 → ℂ) :
    let P := MvPolynomial (Fin 2) ℂ
    let v : Fin 6 → P :=
      Sum.elim MvPolynomial.X (Matrix.toMvPolynomial (Matrix.of a))
        ∘ e.symm
    MvPolynomial.aeval v Fpoly = 0 →
    ∀ p : P, p.IsHomogeneous 3 →
      ∃ w : Fin 4 → Fin 2 → ℂ,
        let δ : Fin 6 → P :=
          Sum.elim (fun _ => 0) (Matrix.toMvPolynomial (Matrix.of w))
            ∘ e.symm
        (MvPolynomial.aeval
          (fun k => (TrivSqZeroExt.inl (v k) + TrivSqZeroExt.inr (δ k) : TrivSqZeroExt P P))
          (MvPolynomial.map (MvPolynomial.C : ℂ →+* P) Fpoly)).snd = p := by
  classical
  intro P v hrestrict p hp
  let q (i : Fin 4) : P := MvPolynomial.aeval v (MvPolynomial.pderiv (e (.inr i)) Fpoly)
  have hv_left (j : Fin 2) : v (e (.inl j)) = MvPolynomial.X j := by
    simp [v, Function.comp_def]
  have hv_right (i : Fin 4) : v (e (.inr i)) =
      Matrix.toMvPolynomial (Matrix.of a) i := by
    simp [v, Function.comp_def]
  have hv_hom (k : Fin 6) : (v k).IsHomogeneous 1 := by
    obtain ⟨k, rfl⟩ := e.surjective k
    rcases k with j | i
    · rw [hv_left]
      exact MvPolynomial.isHomogeneous_X (R := ℂ) j
    · rw [hv_right]
      exact Matrix.toMvPolynomial_isHomogeneous _ _
  have hq (i : Fin 4) : (q i).IsHomogeneous 2 := by
    have hd : (MvPolynomial.pderiv (e (.inr i)) Fpoly).IsHomogeneous 2 := hF.pderiv
    simpa [q] using hd.aeval v hv_hom
  have hleft (j : Fin 2) : MvPolynomial.aeval v (MvPolynomial.pderiv (e (.inl j)) Fpoly) =
      - ∑ i : Fin 4, q i * MvPolynomial.pderiv j (v (e (.inr i))) := by
    have hchain := MvPolynomial.pderiv_aeval v j Fpoly
    rw [hrestrict, map_zero, ← e.sum_comp, Fintype.sum_sum_type] at hchain
    simp only [hv_left, MvPolynomial.pderiv_X, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hchain
    exact (eq_neg_of_add_eq_zero_left hchain.symm : _)
  have hbase (s t : ℂ) (hst : (s, t) ≠ (0, 0)) :
      ∃ i, MvPolynomial.eval (fun j => if j = 0 then s else t) (q i) ≠ 0 := by
    by_contra! hzero
    let z (j : Fin 2) := if j = 0 then s else t
    let u (k : Fin 6) := MvPolynomial.eval z (v k)
    have heval (f : MvPolynomial (Fin 6) ℂ) :
        MvPolynomial.eval z (MvPolynomial.aeval v f) = MvPolynomial.eval u f := by
      have hz (g : P) : (MvPolynomial.aeval z : P →ₐ[ℂ] ℂ) g = MvPolynomial.eval z g :=
        congrFun (MvPolynomial.aeval_eq_eval z) g
      calc
        _ = (MvPolynomial.aeval z : P →ₐ[ℂ] ℂ) (MvPolynomial.aeval v f) := (hz _).symm
        _ = MvPolynomial.aeval (fun k => (MvPolynomial.aeval z : P →ₐ[ℂ] ℂ) (v k)) f :=
          MvPolynomial.comp_aeval_apply v (MvPolynomial.aeval z) f
        _ = _ := by
          rw [show (fun k => (MvPolynomial.aeval z : P →ₐ[ℂ] ℂ) (v k)) = u
            from funext (fun k => hz (v k))]
          exact congrFun (MvPolynomial.aeval_eq_eval u) f
    have hu : u ≠ 0 := by
      intro h
      apply hst
      have h0 := congrFun h (e (.inl 0))
      have h1 := congrFun h (e (.inl 1))
      exact Prod.ext (by simpa [u, z, hv_left] using h0) (by simpa [u, z, hv_left] using h1)
    have hFu : MvPolynomial.eval u Fpoly = 0 := by
      rw [← heval, hrestrict, map_zero]
    obtain ⟨k, hk⟩ := hgradient u hu hFu
    obtain ⟨k, rfl⟩ := e.surjective k
    apply hk
    rw [← heval]
    rcases k with j | i
    · rw [hleft, map_neg, map_sum]
      simp only [map_mul, show ∀ i, MvPolynomial.eval z (q i) = 0 from hzero,
        zero_mul, Finset.sum_const_zero, neg_zero]
    · exact hzero i
  obtain ⟨c₁, c₂, _, hspan⟩ := normalUnobstructed q hq hbase
  obtain ⟨l₁, l₂, hl₁, hl₂, hpencil⟩ := hspan p hp
  have hlinear (l : P) (hl : l.IsHomogeneous 1) :
      ∃ c : Fin 2 → ℂ, ∑ j, MvPolynomial.C (c j) * MvPolynomial.X j = l := by
    have hmem : l ∈ Submodule.span ℂ (Set.range (MvPolynomial.X : Fin 2 → P)) := by
      rw [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
      exact hl
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    refine ⟨c, (Finset.sum_congr rfl fun j _ => ?_).trans hc⟩
    exact (MvPolynomial.smul_eq_C_mul (MvPolynomial.X j : P) (c j)).symm
  obtain ⟨a₁, ha₁⟩ := hlinear l₁ hl₁
  obtain ⟨a₂, ha₂⟩ := hlinear l₂ hl₂
  let w (i : Fin 4) (j : Fin 2) := c₁ i * a₁ j + c₂ i * a₂ j
  refine ⟨w, ?_⟩
  let L : Fin 4 → P := Matrix.toMvPolynomial (Matrix.of w)
  let δ : Fin 6 → P := Sum.elim (fun _ => 0) L ∘ e.symm
  change (MvPolynomial.aeval
    (fun k => (TrivSqZeroExt.inl (v k) + TrivSqZeroExt.inr (δ k) : TrivSqZeroExt P P))
    (MvPolynomial.map (MvPolynomial.C : ℂ →+* P) Fpoly)).snd = p
  rw [MvPolynomial.aeval_inl_add_inr]
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
    zero_add, MvPolynomial.pderiv_map, MvPolynomial.eval_map]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp only [δ, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
    zero_mul, Finset.sum_const_zero, zero_add]
  change (∑ i, L i * q i) = p
  have hL (i : Fin 4) :
      L i = MvPolynomial.C (c₁ i) * l₁ + MvPolynomial.C (c₂ i) * l₂ := by
    simp only [L, Matrix.toMvPolynomial, Matrix.of_apply, ← MvPolynomial.C_mul_X_eq_monomial]
    rw [← ha₁, ← ha₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [w, map_add, map_mul]
    ring
  rw [hpencil, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hL]
  ring

end HodgeAtoms
