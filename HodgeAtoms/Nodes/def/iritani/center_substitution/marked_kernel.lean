module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.twist_hom
public import Mathlib.Algebra.Group.Equiv.Defs

public section

open scoped Classical

namespace HodgeAtoms

/-- A change of exponents extends over an independent nonnegative marking,
preserving its exponent and the finite summation formula on each slice. -/
theorem TwistKernel.exists_marked {G G' M M' : Type*}
    [AddCommMonoid G] [AddCommMonoid G'] [AddCommMonoid M] [AddCommMonoid M']
    {T : TwistData G} {T' : TwistData G'} {U : TwistData M} {U' : TwistData M'}
    (Φ : TwistKernel T T') (e : M ≃+ G × ℤ) (e' : M' ≃+ G' × ℤ)
    (hK : ∀ p, p ∈ U.K ↔ (e p).1 ∈ T.K ∧ 0 ≤ (e p).2)
    (hK' : ∀ q, q ∈ U'.K ↔ (e' q).1 ∈ T'.K ∧ 0 ≤ (e' q).2)
    (hg : ∀ p, U.good p ↔ T.good (e p).1)
    (hg' : ∀ q, U'.good q ↔ T'.good (e' q).1)
    (hs : ∀ p r, U.sgn p r = T.sgn (e p).1 (e r).1)
    (hs' : ∀ q r, U'.sgn q r = T'.sgn (e' q).1 (e' r).1) :
    ∃ Ψ : TwistKernel U U',
      (∀ p q, Ψ.ker p q = if (e p).2 = (e' q).2 then Φ.ker (e p).1 (e' q).1 else 0) ∧
      ∀ q, Ψ.src q = (Φ.src (e' q).1).image (fun p => e.symm (p, (e' q).2)) := by
  refine ⟨{
    ker := fun p q => if (e p).2 = (e' q).2 then Φ.ker (e p).1 (e' q).1 else 0
    src := fun q => (Φ.src (e' q).1).image (fun p => e.symm (p, (e' q).2))
    mem_src := ?_
    ker_zero := ?_
    ker_add := ?_
  }, fun _ _ => rfl, fun _ => rfl⟩
  · intro p q hp gp hq gq hn
    split at hn
    · next he =>
      refine Finset.mem_image.mpr ⟨(e p).1, Φ.mem_src _ _ ((hK p).mp hp).1
        ((hg p).mp gp) ((hK' q).mp hq).1 ((hg' q).mp gq) hn, ?_⟩
      rw [← he, Prod.mk.eta, e.symm_apply_apply]
    · exact (hn rfl).elim
  · intro q hq gq
    rw [map_zero, Prod.fst_zero, Prod.snd_zero,
      Φ.ker_zero _ ((hK' q).mp hq).1 ((hg' q).mp gq)]
    by_cases h : q = 0
    · subst q
      simp
    rw [ite_eq_right h]
    split
    · next hn =>
      exact ite_eq_right fun hz => h (e'.injective (by rw [map_zero]; exact Prod.ext hz hn.symm))
    · rfl
  · intro p r q hp hr gp gr hq gq
    obtain ⟨hpK, hp0⟩ := (hK p).mp hp
    obtain ⟨hrK, hr0⟩ := (hK r).mp hr
    have hsum (x : M' × M') (hx : x ∈ U'.anti q) :
        (e' x.1).1 + (e' x.2).1 = (e' q).1 ∧ (e' x.1).2 + (e' x.2).2 = (e' q).2 := by
      have he := ((U'.mem_anti _ _).mp hx).2.2
      rw [← he, map_add]
      exact ⟨rfl, rfl⟩
    rw [hs, hg, map_add, Prod.fst_add, Prod.snd_add]
    by_cases hmark : (e p).2 + (e r).2 = (e' q).2
    swap
    · rw [ite_eq_right hmark, mul_zero, ite_self]
      refine Finset.sum_eq_zero fun x hx => ?_
      by_cases h1 : (e p).2 = (e' x.1).2
      · have h2 : (e r).2 ≠ (e' x.2).2 := fun h2 =>
          hmark (by rw [h1, h2, (hsum x hx).2])
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, mul_zero, zero_mul]
    rw [ite_eq_left hmark, ← Φ.ker_add _ _ _ hpK hrK ((hg p).mp gp) ((hg r).mp gr)
      ((hK' q).mp hq).1 ((hg' q).mp gq)]
    let lift : G' × G' → M' × M' := fun y =>
      (e'.symm (y.1, (e p).2), e'.symm (y.2, (e r).2))
    have hinj : Function.Injective lift := by
      intro a b hab
      have h1 := congrArg (fun x : M' × M' => (e' x.1).1) hab
      have h2 := congrArg (fun x : M' × M' => (e' x.2).1) hab
      simp only [lift, AddEquiv.apply_symm_apply] at h1 h2
      exact Prod.ext h1 h2
    have hsub : (T'.anti (e' q).1).image lift ⊆ U'.anti q := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy1, hy2, hye⟩ := (T'.mem_anti _ _).mp hy
      rw [U'.mem_anti, hK', hK']
      simp only [lift, AddEquiv.apply_symm_apply]
      refine ⟨⟨hy1, hp0⟩, ⟨hy2, hr0⟩, e'.injective ?_⟩
      rw [map_add, e'.apply_symm_apply, e'.apply_symm_apply]
      exact Prod.ext hye hmark
    rw [← Finset.sum_subset hsub, Finset.sum_image hinj.injOn]
    · refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hs', lift, AddEquiv.apply_symm_apply, ite_true]
    · intro x hx hn
      by_cases h1 : (e p).2 = (e' x.1).2
      swap
      · rw [ite_eq_right h1, mul_zero, zero_mul]
      by_cases h2 : (e r).2 = (e' x.2).2
      swap
      · rw [ite_eq_right h2, mul_zero]
      obtain ⟨hx1, hx2, -⟩ := (U'.mem_anti _ _).mp hx
      apply False.elim
      apply hn
      refine Finset.mem_image.mpr ⟨((e' x.1).1, (e' x.2).1),
        (T'.mem_anti _ _).mpr ⟨((hK' _).mp hx1).1, ((hK' _).mp hx2).1, (hsum x hx).1⟩, ?_⟩
      simp only [lift, h1, h2, Prod.mk.eta, AddEquiv.symm_apply_apply]

end HodgeAtoms
