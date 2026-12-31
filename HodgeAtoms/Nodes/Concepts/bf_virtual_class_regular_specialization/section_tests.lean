module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.Algebra.Category.ModuleCat.Biproducts

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- On affine sections the pushout condition gives the elementwise
hypotheses of the stabilized embedding. -/
theorem regularSpecialization_sectionTests {R : Type*} [CommRing R]
    {A B M N : ModuleCat R} {δ : A ⟶ B} {d : M ⟶ N} {u : A ⟶ M} {v : B ⟶ N}
    (h : IsPushout δ u v d) :
    (∀ a, v.hom (δ.hom a) = d.hom (u.hom a)) ∧
    (∀ i, d.hom i = 0 → ∃ a, δ.hom a = 0 ∧ u.hom a = i) ∧
    (∀ b, v.hom b ∈ LinearMap.range d.hom → b ∈ LinearMap.range δ.hom) ∧
    (∀ y, ∃ b, v.hom b - y ∈ LinearMap.range d.hom) := by
  have lift : ∀ (b : B) (i : M), v b = d i → ∃ a, δ a = b ∧ u a = i := by
    intro b i he
    let x : (B ⊞ M : ModuleCat R) := (biprod.inl : B ⟶ B ⊞ M) b - (biprod.inr : M ⟶ B ⊞ M) i
    have hx : (biprod.desc v d) x = 0 := by
      dsimp [x]
      rw [map_sub, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, biprod.inl_desc,
        biprod.inr_desc, he, sub_self]
    obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp h.exact_shortComplex x hx
    change (biprod.lift δ (-u)) a = x at ha
    refine ⟨a, ?_, ?_⟩
    · have e := congrArg (fun t => (biprod.fst : B ⊞ M ⟶ B) t) ha
      simpa [x, ← ModuleCat.comp_apply] using e
    · have e := congrArg (fun t => (biprod.snd : B ⊞ M ⟶ M) t) ha
      simpa [x, ← ModuleCat.comp_apply] using e
  refine ⟨fun a => ConcreteCategory.congr_hom h.w a, fun i hi => lift 0 i (by rw [map_zero]; exact hi.symm), ?_, ?_⟩
  · rintro b ⟨i, hi⟩
    obtain ⟨a, ha, _⟩ := lift b i hi.symm
    exact ⟨a, ha⟩
  · intro y
    obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective _).mp h.epi_shortComplex_g y
    change (biprod.desc v d) x = y at hx
    change (B ⊞ M : ModuleCat R) at x
    rw [biprod.desc_eq] at hx
    change v ((biprod.fst : B ⊞ M ⟶ B) x) + d ((biprod.snd : B ⊞ M ⟶ M) x) = y at hx
    refine ⟨(biprod.fst : B ⊞ M ⟶ B) x, -(biprod.snd : B ⊞ M ⟶ M) x, ?_⟩
    rw [map_neg, ← hx]
    exact (sub_add_cancel_left _ _).symm

end HodgeAtoms.Stack
