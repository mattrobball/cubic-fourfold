module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.laurent_algebraic
import Mathlib.RingTheory.Localization.FractionRing

public noncomputable section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

namespace HodgeAtoms

/-- Test the polynomial relation on the generic point of the unit orbit. -/
theorem unitOrbit_algebraic_constant (K : Type) [Field K]
    (g : ∀ V : Scheme.{0}, (V ⟶ Spec (CommRingCat.of K)) → Γ(V, ⊤)ˣ → Γ(V, ⊤)ˣ)
    (nat : ∀ {W V : Scheme.{0}} (k : W ⟶ V) (b : V ⟶ Spec (CommRingCat.of K)) (u : Γ(V, ⊤)ˣ),
      g W (k ≫ b) (Units.map k.appTop.hom.toMonoidHom u) =
        Units.map k.appTop.hom.toMonoidHom (g V b u))
    (alg : ∃ f : Polynomial K, f ≠ 0 ∧ ∀ (L : Type) [Field L] (j : K →+* L)
      (u : Γ(Spec (CommRingCat.of L), ⊤)ˣ),
      Polynomial.eval₂ j ((Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom
        (g _ (Spec.map (CommRingCat.ofHom j)) u).val) f = 0)
    (t : Γ(Spec (CommRingCat.of K), ⊤)ˣ) : g _ (𝟙 _) t = g _ (𝟙 _) 1 := by
  let R := LaurentPolynomial K
  let b := Spec.map (CommRingCat.ofHom (C : K →+* R))
  let v := Units.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.toMonoidHom
    (isUnit_T (R := K) 1).unit
  let p : R := (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom (g _ b v).val
  have hp (L : Type) [Field L] (i : R →+* L) :
      i p = (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom
        (g _ (Spec.map (CommRingCat.ofHom i) ≫ b)
          (Units.map (Spec.map (CommRingCat.ofHom i)).appTop.hom.toMonoidHom v)).val := by
    rw [nat]
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom i)) (g _ b v).val).symm
  obtain ⟨f, hf, h⟩ := alg
  have hzero : Polynomial.eval₂ C p f = 0 := by
    let L := FractionRing R
    let i := algebraMap R L
    apply (IsFractionRing.injective R L)
    rw [map_zero, Polynomial.hom_eval₂, hp L i]
    unfold b
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact h L (i.comp C) _
  obtain ⟨c, hc⟩ := laurent_eq_C_of_eval_eq_zero p f hf hzero
  let e := Scheme.ΓSpecIso (CommRingCat.of K)
  have he (u : Γ(Spec (CommRingCat.of K), ⊤)ˣ) : e.hom.hom (g _ (𝟙 _) u).val = c := by
    let i := eval₂ (RingHom.id K) (Units.map e.hom.hom.toMonoidHom u)
    have hi : i.comp C = RingHom.id K := RingHom.ext fun _ => eval₂_C _ _ _
    have hb : Spec.map (CommRingCat.ofHom i) ≫ b = 𝟙 _ := by
      unfold b
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hi, CommRingCat.ofHom_id, Spec.map_id]
    have hv : Units.map (Spec.map (CommRingCat.ofHom i)).appTop.hom.toMonoidHom v = u := by
      apply Units.ext
      apply (ConcreteCategory.bijective_of_isIso e.hom).injective
      change e.hom.hom ((Spec.map (CommRingCat.ofHom i)).appTop.hom v.val) = e.hom.hom u.val
      refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
        (CommRingCat.ofHom i)) v.val).trans ?_
      change i ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (T 1))) = _
      simp [i, eval₂_T]
    have a := hp K i
    rw [hb, hv, hc] at a
    exact a.symm.trans (eval₂_C _ _ _)
  apply Units.ext
  exact (ConcreteCategory.bijective_of_isIso e.hom).injective ((he t).trans (he 1).symm)

end HodgeAtoms
