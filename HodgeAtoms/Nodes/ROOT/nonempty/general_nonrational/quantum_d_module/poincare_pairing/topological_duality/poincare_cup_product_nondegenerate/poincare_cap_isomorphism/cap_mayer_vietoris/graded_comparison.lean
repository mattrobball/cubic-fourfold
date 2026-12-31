module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiveLemma

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- Compare oppositely graded exact rows, including the two degree-zero endpoints. -/
@[blueprint "graded_mayer_vietoris_comparison"]
theorem gradedMayerVietorisComparison {k : Type*} [CommRing k] (n : ℕ)
    {Ac Bc Cc Ah Bh Ch : ℕ → ModuleCat.{u} k}
    (tc : ∀ p, Ac p ⟶ Bc p) (fc : ∀ p, Bc p ⟶ Cc p) (dc : ∀ p, Cc p ⟶ Ac (p + 1))
    (th : ∀ q, Ah q ⟶ Bh q) (fh : ∀ q, Bh q ⟶ Ch q) (dh : ∀ q, Ch (q + 1) ⟶ Ah q)
    (a : ∀ p q (_ : p + q = n), Ac p ⟶ Ah q) (b : ∀ p q (_ : p + q = n), Bc p ⟶ Bh q)
    (c : ∀ p q (_ : p + q = n), Cc p ⟶ Ch q)
    (hexC₁ : ∀ p, Function.Exact (tc p).hom (fc p).hom)
    (hexC₂ : ∀ p, Function.Exact (fc p).hom (dc p).hom)
    (hexC₃ : ∀ p, Function.Exact (dc p).hom (tc (p + 1)).hom)
    (hexH₁ : ∀ q, Function.Exact (th q).hom (fh q).hom)
    (hexH₂ : ∀ q, Function.Exact (fh (q + 1)).hom (dh q).hom)
    (hexH₃ : ∀ q, Function.Exact (dh q).hom (th q).hom)
    (hm : Mono (tc 0)) (he : Epi (fh 0))
    (h₁ : ∀ p q h, a p q h ≫ th q = tc p ≫ b p q h)
    (h₂ : ∀ p q h, b p q h ≫ fh q = fc p ≫ c p q h)
    (h₃ : ∀ p q (h : p + q + 1 = n),
      c p (q + 1) (by omega) ≫ dh q =
        ((-1 : ℤ) ^ (p + 1)) • (dc p ≫ a (p + 1) q (by omega)))
    (ha : ∀ p q h, Function.Bijective (a p q h))
    (hb : ∀ p q h, Function.Bijective (b p q h))
    (hz : ∀ j, n < j → IsZero (Ac j) ∧ IsZero (Bc j) ∧ IsZero (Ah j) ∧ IsZero (Bh j)) :
    (∀ p q h, Function.Bijective (c p q h)) ∧
      (∀ j, n < j → IsZero (Cc j) ∧ IsZero (Ch j)) := by
  have hom_comp_eq {A B C D : ModuleCat.{u} k} {f : A ⟶ B} {g : B ⟶ D}
      {v : A ⟶ C} {w : C ⟶ D} (h : f ≫ g = v ≫ w) :
      g.hom.comp f.hom = w.hom.comp v.hom :=
    congrArg ModuleCat.Hom.hom h
  refine ⟨?_, ?_⟩
  · intro p q h
    cases q with
    | zero =>
      have hW := (hz (p + 1) (by omega)).1
      have hSurj : Function.Surjective (fc p).hom := by
        intro y
        exact ((hexC₂ p) y).1 (by
          have hδ : dc p = 0 := hW.eq_of_tgt _ _
          simp [hδ])
      exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
        (tc p).hom (fc p).hom (th 0).hom (fh 0).hom
        (a p 0 h).hom (b p 0 h).hom (c p 0 h).hom
        (hom_comp_eq (h₁ p 0 h)) (hom_comp_eq (h₂ p 0 h))
        (hexC₁ p) (hexH₁ 0) (ha p 0 h).surjective (hb p 0 h) hSurj
        ((ModuleCat.epi_iff_surjective _).1 he)
    | succ q =>
      have h' : p + 1 + q = n := by omega
      let s : ℤ := (-1) ^ (p + 1)
      have hs : IsUnit s := isUnit_neg_one.pow _
      have signed_bijective {A B : ModuleCat.{u} k} (f : A ⟶ B)
          (hf : Function.Bijective f) : Function.Bijective (s • f).hom :=
        (hs.smul_bijective : Function.Bijective (fun x : B => s • x)).comp hf
      have hδ : c p (q + 1) h ≫ dh q = dc p ≫ (s • a (p + 1) q h') := by
        rw [Preadditive.comp_zsmul]
        exact h₃ p q (by omega)
      have hnext : (s • a (p + 1) q h') ≫ th q =
          tc (p + 1) ≫ (s • b (p + 1) q h') := by
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
        exact congrArg (s • ·) (h₁ (p + 1) q h')
      exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
        (tc p).hom (fc p).hom (dc p).hom (tc (p + 1)).hom
        (th (q + 1)).hom (fh (q + 1)).hom (dh q).hom (th q).hom
        (a p (q + 1) h).hom (b p (q + 1) h).hom (c p (q + 1) h).hom
        (s • a (p + 1) q h').hom (s • b (p + 1) q h').hom
        (hom_comp_eq (h₁ p (q + 1) h)) (hom_comp_eq (h₂ p (q + 1) h))
        (hom_comp_eq hδ) (hom_comp_eq hnext)
        (hexC₁ p) (hexC₂ p) (hexC₃ p) (hexH₁ (q + 1)) (hexH₂ q) (hexH₃ q)
        (ha p (q + 1) h).surjective (hb p (q + 1) h)
        (signed_bijective _ (ha (p + 1) q h')) (signed_bijective _ (hb (p + 1) q h')).injective
  · intro j hj
    have zero_of_exact {A B C : ModuleCat.{u} k} {f : A ⟶ B} {g : B ⟶ C}
        (hex : Function.Exact f.hom g.hom) (hf : f = 0) (hg : g = 0) : IsZero B := by
      apply (IsZero.iff_id_eq_zero B).2
      apply ConcreteCategory.ext_apply
      intro y
      obtain ⟨x, hx⟩ := (hex y).1 (by simp [hg])
      simpa [hf] using hx.symm
    constructor
    · exact zero_of_exact (hexC₂ j) ((hz j hj).2.1.eq_of_src _ _)
        ((hz (j + 1) (by omega)).1.eq_of_tgt _ _)
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hf : fh (q + 1) = 0 := (hz (q + 1) hj).2.2.2.eq_of_src _ _
      have hδ : dh q = 0 := by
        obtain hq | hq : q = n ∨ n < q := by omega
        · subst q
          have hTo : Mono (th n) := by
            letI : Mono (tc 0) := hm
            letI : IsIso (a 0 n (Nat.zero_add n)) :=
              (ConcreteCategory.isIso_iff_bijective _).2 (ha 0 n (Nat.zero_add n))
            letI : IsIso (b 0 n (Nat.zero_add n)) :=
              (ConcreteCategory.isIso_iff_bijective _).2 (hb 0 n (Nat.zero_add n))
            letI : Mono (a 0 n (Nat.zero_add n) ≫ th n) := by
              rw [h₁]
              infer_instance
            have hCancel : inv (a 0 n (Nat.zero_add n)) ≫
                (a 0 n (Nat.zero_add n) ≫ th n) = th n := by simp
            rw [← hCancel]
            infer_instance
          letI := hTo
          apply (cancel_mono (th n)).1
          rw [zero_comp]
          exact ModuleCat.hom_injective ((hexH₃ n).linearMap_comp_eq_zero)
        · exact (hz q hq).2.2.1.eq_of_tgt _ _
      exact zero_of_exact (hexH₂ q) hf hδ

end HodgeAtoms
