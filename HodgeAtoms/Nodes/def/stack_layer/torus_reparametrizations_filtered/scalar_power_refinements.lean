module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Topology.LocallyConstant.Basic
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.scalar_power_refinements.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.isogeny_factorization
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import Mathlib.Topology.LocallyConstant.Algebra

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open scoped CategoryTheory.MonObj

universe u v

namespace HodgeAtoms

/-- The locally constant power with exponent one is the identity. -/
private theorem locallyConstantPow_one {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X] :
    locallyConstantPow G 1 = 𝟙 G := by
  refine Grp.hom_ext _ _ (over_hom_ext_of_locallyConstant (1 : LocallyConstant S ℕ) _ _
    fun U n hn x => ?_)
  rw [comp_locallyConstantPow G 1 U n hn]
  by_cases h : Nonempty U.left
  · obtain ⟨u⟩ := h
    have h1 : (1 : ℕ) = n := hn u
    rw [← h1, pow_one]
    exact (Category.comp_id x).symm
  · have h1 : x ^ n = x ^ 1 := by
      rw [← comp_locallyConstantPow G 1 U n hn,
        ← comp_locallyConstantPow G 1 U 1 (fun u => (h ⟨u⟩).elim)]
    rw [h1, pow_one]
    exact (Category.comp_id x).symm

/-- Locally constant scalar powers, indexed by any directed preorder of positive locally
constant exponents ordered by divisibility, form a cofinal system of reparametrizations of a
split torus, acting as the n-th power where the exponent is n. -/
@[blueprint "torus_scalar_power_refinements"]
theorem torusReparametrizations_scalarPowerRefinements {S : Scheme.{u}} {T : Grp (Over S)}
    (hT : IsSplitTorusOver T) (P : Type v) [Preorder P] [IsDirectedOrder P] [Nonempty P]
    (m : P → LocallyConstant S ℕ) (hpos : ∀ a x, 0 < m a x)
    (hle : ∀ a b, a ≤ b ↔ ∀ x, m a x ∣ m b x)
    (hsurj : ∀ k : LocallyConstant S ℕ, (∀ x, 0 < k x) → ∃ a, m a = k) :
    ∃ E : P ⥤ TorusReparametrizations T,
      (∀ i, IsFiltered (StructuredArrow i E)) ∧
      ∀ a, ∃ e : (E.obj a).source ≅ T,
        ∀ (U : Over S) (n : ℕ), (∀ x : U.left, m a (U.hom x) = n) →
          ∀ g : (yonedaGrp.obj T).obj (op U),
            ((E.obj a).overTarget.app (op U))
              ((yonedaGrp.map e.inv ≫ (E.obj a).presheafIso.inv).app (op U) g) = g ^ n := by
  have := hT.isCommMonObj
  have := hT.locallyOfFinitePresentation
  let q : P → P → LocallyConstant S ℕ := fun a b =>
    ⟨fun s => m b s / m a s, (m b).isLocallyConstant.comp₂ (m a).isLocallyConstant (· / ·)⟩
  have hq : ∀ a b, a ≤ b → q a b * m a = m b := fun a b h =>
    LocallyConstant.ext fun s => Nat.div_mul_cancel ((hle a b).1 h s)
  have hq1 : ∀ a, q a a = 1 := fun a => LocallyConstant.ext fun s => Nat.div_self (hpos a s)
  have hqq : ∀ a b d, a ≤ b → b ≤ d → q b d * q a b = q a d := by
    intro a b d h h'
    refine LocallyConstant.ext fun s => Nat.eq_of_mul_eq_mul_right (hpos a s) ?_
    have e1 := DFunLike.congr_fun (hq a b h) s
    have e2 := DFunLike.congr_fun (hq b d h') s
    have e3 := DFunLike.congr_fun (hq a d (h.trans h')) s
    simp only [LocallyConstant.mul_apply] at e1 e2 e3 ⊢
    rw [Nat.mul_assoc, e1, e2, e3]
  obtain ⟨E, hfil, hform⟩ := TorusReparametrizations.exists_functor_of_isogeny_system hT P
    (fun a => locallyConstantPow T (m a))
    (fun a => hT.isIsogeny_locallyConstantPow (m a) (hpos a))
    (fun a b _ => locallyConstantPow T (q a b))
    (fun a b h => by rw [← locallyConstantPow_mul, hq a b h])
    (fun a => by rw [hq1, locallyConstantPow_one])
    (fun a b d h h' => by rw [← locallyConstantPow_mul, hqq a b d h h'])
    (fun {T1} ρ1 h1 hρ1 => by
      have := h1.isCommMonObj
      have := h1.locallyOfFinitePresentation
      obtain ⟨k, σ, hk, -, e⟩ := exists_comp_eq_locallyConstantPow ρ1 hρ1
      obtain ⟨a, ha⟩ := hsurj k hk
      exact ⟨a, σ, by rw [e, ha]⟩)
    (fun {T1} ρ1 h1 hρ1 a f g hf hg => by
      have := h1.isCommMonObj
      have := h1.locallyOfFinitePresentation
      obtain ⟨k, σ, hk, e, -⟩ := exists_comp_eq_locallyConstantPow ρ1 hρ1
      obtain ⟨b, hb⟩ := hsurj (k * m a) (fun s => Nat.mul_pos (hk s) (hpos a s))
      have hab : a ≤ b := (hle a b).2 fun s => by
        rw [hb, LocallyConstant.mul_apply]
        exact Nat.dvd_mul_left _ _
      have hqk : q a b = k := by
        refine LocallyConstant.ext fun s => Nat.eq_of_mul_eq_mul_right (hpos a s) ?_
        have e1 := DFunLike.congr_fun ((hq a b hab).trans hb) s
        simpa only [LocallyConstant.mul_apply] using e1
      have h : f ≫ locallyConstantPow T1 k = g ≫ locallyConstantPow T1 k := by
        rw [← e, ← Category.assoc, ← Category.assoc, hf, hg]
      rw [locallyConstantPow_naturality f, locallyConstantPow_naturality g] at h
      exact ⟨b, hab, by rw [hqk]; exact h⟩)
  refine ⟨E, hfil, fun a => ?_⟩
  obtain ⟨e, he⟩ := hform a
  refine ⟨e, fun U n hn g => ?_⟩
  rw [he]
  exact comp_locallyConstantPow T (m a) U n hn g

end HodgeAtoms
