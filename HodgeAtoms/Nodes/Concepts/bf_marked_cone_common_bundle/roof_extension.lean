module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedUnitSquare

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u v

/-- A roof extension in an abelian category: two short exact two-step complexes through a
common kernel `K0` assemble into a two-step roof through a single object `W`, with the two
connectors `C1` and `D1`, the two short exact sequences over `D0` and `C0`, and an epimorphism
from `K1 ⊞ (C0 ⊞ D0)` onto `W`. -/
theorem roofExtension {A : Type u} [Category.{v} A] [Abelian A]
    {K0 K1 C0 C1 D0 D1 : A} (dK : K0 ⟶ K1) (dC : C0 ⟶ C1) (dD : D0 ⟶ D1)
    (s0 : K0 ⟶ C0) (s1 : K1 ⟶ C1) (t0 : K0 ⟶ D0) (t1 : K1 ⟶ D1)
    (ws : biprod.lift dK (-s0) ≫ biprod.desc s1 dC = 0)
    (wt : biprod.lift dK (-t0) ≫ biprod.desc t1 dD = 0)
    (hs : (ShortComplex.mk _ _ ws).ShortExact) (ht : (ShortComplex.mk _ _ wt).ShortExact) :
    ∃ (W : A) (p : W ⟶ C1) (q : W ⟶ D1) (i : D0 ⟶ W) (j : C0 ⟶ W) (k : K1 ⟶ W)
      (hi : i ≫ p = 0) (hj : j ≫ q = 0),
      (ShortComplex.mk i p hi).ShortExact ∧ (ShortComplex.mk j q hj).ShortExact ∧
      i ≫ q = dD ∧ j ≫ p = dC ∧ k ≫ p = s1 ∧ k ≫ q = t1 ∧
      Epi (biprod.desc k (biprod.desc j i)) := by
  classical
  let f : K0 ⟶ K1 ⊞ C0 := biprod.lift dK (-s0)
  let g : K0 ⟶ D0 := t0
  let π : K1 ⊞ C0 ⟶ C1 := biprod.desc s1 dC
  let f' : K0 ⟶ K1 ⊞ D0 := biprod.lift dK (-t0)
  let g' : K0 ⟶ C0 := s0
  let π' : K1 ⊞ D0 ⟶ D1 := biprod.desc t1 dD
  have hws : f ≫ π = 0 := ws
  have hwt : f' ≫ π' = 0 := wt
  let W : A := pushout f g
  let W' : A := pushout f' g'
  let swap : W ⟶ W' :=
    pushout.desc
      (biprod.desc (biprod.inl ≫ pushout.inl f' g') (pushout.inr f' g'))
      (biprod.inr ≫ pushout.inl f' g')
      (by
        have hc := pushout.condition (f := f') (g := g')
        change biprod.lift dK (-t0) ≫ pushout.inl f' g' = s0 ≫ pushout.inr f' g' at hc
        rw [biprod.lift_eq, Preadditive.add_comp, Category.assoc, Category.assoc,
          Preadditive.neg_comp, ← sub_eq_add_neg] at hc
        dsimp only [f, g]
        rw [biprod.lift_desc, Preadditive.neg_comp, ← sub_eq_add_neg]
        exact sub_eq_iff_comm.mp hc)
  let swapInv : W' ⟶ W :=
    pushout.desc
      (biprod.desc (biprod.inl ≫ pushout.inl f g) (pushout.inr f g))
      (biprod.inr ≫ pushout.inl f g)
      (by
        have hc := pushout.condition (f := f) (g := g)
        change biprod.lift dK (-s0) ≫ pushout.inl f g = t0 ≫ pushout.inr f g at hc
        rw [biprod.lift_eq, Preadditive.add_comp, Category.assoc, Category.assoc,
          Preadditive.neg_comp, ← sub_eq_add_neg] at hc
        dsimp only [f', g']
        rw [biprod.lift_desc, Preadditive.neg_comp, ← sub_eq_add_neg]
        exact sub_eq_iff_comm.mp hc)
  have hswap_left : swap ≫ swapInv = 𝟙 W := by
    apply pushout.hom_ext
    · apply biprod.hom_ext'
      · simp [swap, swapInv, W]
      · simp [swap, swapInv, W]
    · simp [swap, swapInv, W]
  have hswap_right : swapInv ≫ swap = 𝟙 W' := by
    apply pushout.hom_ext
    · apply biprod.hom_ext'
      · simp [swap, swapInv, W']
      · simp [swap, swapInv, W']
    · simp [swap, swapInv, W']
  let eiso : W ≅ W' := ⟨swap, swapInv, hswap_left, hswap_right⟩
  let i : D0 ⟶ W := pushout.inr f g
  let p : W ⟶ C1 := pushout.desc π 0 (by rw [comp_zero, hws])
  have hi : i ≫ p = 0 := by
    simp [i, p]
  have hsW : (ShortComplex.mk i p hi).ShortExact := by
    have h := Stacks.StacksDraft.DerivedUnitSquare.shortExact_pushout_inr
      (f := f) (g := g) (π := π) (w := hws) (hS := hs)
    simpa [i, p, hi] using h
  let j₂ : C0 ⟶ W' := pushout.inr f' g'
  let q₂ : W' ⟶ D1 := pushout.desc π' 0 (by rw [comp_zero, hwt])
  have hj₂ : j₂ ≫ q₂ = 0 := by
    simp [j₂, q₂]
  let j : C0 ⟶ W := j₂ ≫ eiso.inv
  let q : W ⟶ D1 := eiso.hom ≫ q₂
  have hj : j ≫ q = 0 := by
    simp only [j, q, Category.assoc]
    rw [← Category.assoc eiso.inv eiso.hom q₂, eiso.inv_hom_id, Category.id_comp]
    exact hj₂
  have htW' : (ShortComplex.mk j₂ q₂ hj₂).ShortExact := by
    have h := Stacks.StacksDraft.DerivedUnitSquare.shortExact_pushout_inr
      (f := f') (g := g') (π := π') (w := hwt) (hS := ht)
    simpa [j₂, q₂, hj₂] using h
  have htW : (ShortComplex.mk j q hj).ShortExact := by
    let ee : ShortComplex.mk j₂ q₂ hj₂ ≅ ShortComplex.mk j q hj :=
      ShortComplex.isoMk (S₁ := ShortComplex.mk j₂ q₂ hj₂)
        (S₂ := ShortComplex.mk j q hj) (Iso.refl C0) eiso.symm (Iso.refl D1)
        (by simp [j])
        (by simp [q])
    exact ShortComplex.shortExact_of_iso ee htW'
  let k : K1 ⟶ W := biprod.inl ≫ pushout.inl f g
  have hkp : k ≫ p = s1 := by
    simp [k, p, π, biprod.inl_desc]
  have hkq : k ≫ q = t1 := by
    simp [k, q, eiso, swap, q₂, π']
  have hiq : i ≫ q = dD := by
    simp [i, q, eiso, swap, q₂, π']
  have hj' : j = (biprod.inr : C0 ⟶ K1 ⊞ C0) ≫ pushout.inl f g := by
    simp [j, j₂, eiso, swapInv]
  have hjp : j ≫ p = dC := by
    simp [hj', p, π]
  have hepi : Epi (biprod.desc k (biprod.desc j i)) := by
    rw [Preadditive.epi_iff_cancel_zero]
    intro T t ht
    have hkt : k ≫ t = 0 := by
      have h := congrArg (fun u => (biprod.inl : K1 ⟶ K1 ⊞ (C0 ⊞ D0)) ≫ u) ht
      simpa [Category.assoc] using h
    have hjt : j ≫ t = 0 := by
      have h := congrArg (fun u =>
        ((biprod.inl : C0 ⟶ C0 ⊞ D0) ≫ (biprod.inr : C0 ⊞ D0 ⟶ K1 ⊞ (C0 ⊞ D0))) ≫ u) ht
      simpa [Category.assoc] using h
    have hit : i ≫ t = 0 := by
      have h := congrArg (fun u =>
        ((biprod.inr : D0 ⟶ C0 ⊞ D0) ≫ (biprod.inr : C0 ⊞ D0 ⟶ K1 ⊞ (C0 ⊞ D0))) ≫ u) ht
      simpa [Category.assoc] using h
    have hinl : pushout.inl f g ≫ t = 0 := by
      apply biprod.hom_ext'
      · simpa [k, Category.assoc] using hkt
      · simpa [hj', Category.assoc] using hjt
    apply pushout.hom_ext
    · rw [comp_zero]; exact hinl
    · rw [comp_zero]; exact hit
  exact ⟨W, p, q, i, j, k, hi, hj, hsW, htW, hiq, hjp, hkp, hkq, hepi⟩

end HodgeAtoms.Stack
