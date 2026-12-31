module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_variables
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.adjoin_symbol.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_eval
import Mathlib.Data.Fintype.Option

public section
open AlgebraicGeometry CategoryTheory MvPolynomial

namespace HodgeAtoms.Stack

/-- Extend a point of a double deformation with prescribed values of
all new normal symbols in a finite polynomial stabilization. -/
theorem regularSpecialization_reesVector {R F : Type} [CommRing R] [CommRing F]
    (I J : Ideal R) (x : doubleExtRees I J →+* F) (σ : Type) [Finite σ] (t : σ → F) :
    let K := I.map C ⊔ Ideal.span (Set.range (X : σ → MvPolynomial σ R))
    let L := J.map C
    ∃ y : doubleExtRees K L →+* F,
      (∀ (a : doubleExtRees I J) (b : doubleExtRees K L),
        (∀ d, b.val.coeff d = C (a.val.coeff d)) → y b = x a) ∧
      ∀ i, ∃ b : doubleExtRees K L, b.val = AddMonoidAlgebra.single (1, 0) (X i) ∧ y b = t i := by
  let P := fun {A : Type} [CommRing A] (f : R →+* A) (L : Ideal A)
      {α : Type} (v : α → A) (s : α → F) =>
    ∃ y : doubleExtRees L (J.map f) →+* F,
      (∀ (a : doubleExtRees I J) (b : doubleExtRees L (J.map f)),
        (∀ d, b.val.coeff d = f (a.val.coeff d)) → y b = x a) ∧
      ∀ i, ∃ b : doubleExtRees L (J.map f), b.val = AddMonoidAlgebra.single (1, 0) (v i) ∧ y b = s i
  have transport {A B : Type} [CommRing A] [CommRing B]
      (e : A ≃+* B) (f : R →+* A) (g : R →+* B) (L : Ideal A) (M : Ideal B)
      (he : e.toRingHom.comp f = g) (hl : L.map e.toRingHom = M)
      {α : Type} (v : α → A) (w : α → B) (s : α → F)
      (hv : ∀ i, e (v i) = w i) (h : P f L v s) : P g M w s := by
    obtain ⟨y, hy, ht⟩ := h
    have sm : Smooth (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
      inferInstanceAs (Smooth (Spec.map e.toCommRingCatIso.hom))
    have hj : (J.map f).map e.toRingHom = J.map g := by rw [Ideal.map_map, he]
    obtain ⟨ψ, _, hd⟩ := regularSpecialization_reesTransport _ sm L (J.map f) M (J.map g) hl hj
    have inv : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ := RingHom.ext e.symm_apply_apply
    obtain ⟨ρ, _, hρ⟩ := regularSpecialization_reesEval L (J.map f) M (J.map g)
      e.toRingHom e.symm.toRingHom inv (by rw [← hl, Ideal.map_map, inv, Ideal.map_id])
        (by rw [← hj, Ideal.map_map, inv, Ideal.map_id])
    refine ⟨y.comp ρ, ?_, ?_⟩
    · intro a b hb
      have hm : b = ψ (ρ b) := by
        have sm' : Smooth (Spec.map (CommRingCat.ofHom e.symm.toRingHom)) :=
          inferInstanceAs (Smooth (Spec.map e.symm.toCommRingCatIso.hom))
        obtain ⟨u, _, hu⟩ := regularSpecialization_reesTransport _ sm' M (J.map g) L (J.map f)
          (by rw [← hl, Ideal.map_map, inv, Ideal.map_id])
          (by rw [← hj, Ideal.map_map, inv, Ideal.map_id])
        have eq (d) : b.val.coeff d = e.toRingHom ((u b).val.coeff d) := by
          rw [hu]; exact (e.apply_symm_apply _).symm
        rw [hρ (u b) b eq]
        apply Subtype.ext
        ext d
        exact (eq d).trans (hd _ d).symm
      apply hy
      intro d
      apply e.injective
      exact (hd (ρ b) d).symm.trans ((congrArg (fun z => z.val.coeff d) hm.symm).trans
        ((hb d).trans (DFunLike.congr_fun he.symm _)))
    · intro i
      obtain ⟨b, hb, hbi⟩ := ht i
      refine ⟨ψ b, ?_, (congrArg y (hρ b _ (hd b))).trans hbi⟩
      ext d
      rw [hd, hb, ← hv]
      by_cases h : (1, 0) = d <;> simp [AddMonoidAlgebra.coeff_single, h]
  let Q := fun α : Type => ∀ s : α → F, P (C : R →+* MvPolynomial α R)
    (I.map C ⊔ Ideal.span (Set.range (X : α → MvPolynomial α R))) X s
  suffices h : Q σ from h t
  refine Finite.induction_empty_option (P := Q) ?_ ?_ ?_ σ
  · intro α β e h s
    let E := (renameEquiv R e).toRingEquiv
    have he : E.toRingHom.comp C = C := by ext a; simp [E]
    refine transport E C C (I.map C ⊔ Ideal.span (Set.range (X : α → MvPolynomial α R))) _ he ?_ (X ∘ e.symm) X s (by intro i; simp [E]) ?_

    · rw [Ideal.map_sup, Ideal.map_map, he, Ideal.map_span]
      have hx : E.toRingHom '' Set.range (X : α → MvPolynomial α R) =
          Set.range (X : β → MvPolynomial β R) := by
        rw [← Set.range_comp]
        have hh : E.toRingHom ∘ X = (X : β → MvPolynomial β R) ∘ e := by
          funext a
          simp [E]
        rw [hh, Set.range_comp, e.surjective.range_eq, Set.image_univ]
      rw [hx]
    · obtain ⟨y, hy, ht⟩ := h (s ∘ e)
      exact ⟨y, hy, fun i => by simpa using ht (e.symm i)⟩
  · intro s
    let E := (isEmptyAlgEquiv R PEmpty).symm.toRingEquiv
    have he : E.toRingHom.comp (RingHom.id R) = C := by ext a; simp [E]
    refine transport E (RingHom.id R) C I _ he ?_ (fun _ => 0) X s (by intro i; cases i) ?_
    · rw [RingHom.comp_id] at he
      rw [he, Set.range_eq_empty, Ideal.span_empty, sup_bot_eq]
    · unfold P
      rw [Ideal.map_id]
      refine ⟨x, ?_, fun i => nomatch i⟩
      intro a b hb
      apply congrArg x
      apply Subtype.ext
      ext d
      exact hb d
  · intro α _ h s
    let A := MvPolynomial α R
    let L := I.map C ⊔ Ideal.span (Set.range (X : α → A))
    let E := (optionEquivLeft R α).symm.toRingEquiv
    let f : R →+* Polynomial A := Polynomial.C.comp C
    have he : E.toRingHom.comp f = C := RingHom.ext fun a => optionEquivLeft_symm_C_C R α a
    refine transport E f C (L.map Polynomial.C ⊔ Ideal.span {Polynomial.X}) _ he ?_
      (fun i => Option.elim i Polynomial.X (fun j => Polynomial.C (X j))) X s
      (by rintro (_ | i); exact optionEquivLeft_symm_X R α; exact optionEquivLeft_symm_C_X R α i) ?_
    · unfold L
      rw [Ideal.map_sup, Ideal.map_sup, Ideal.map_sup, Ideal.map_map, Ideal.map_map, RingHom.comp_assoc, he,
        Ideal.map_span, Ideal.map_span, Ideal.map_span, sup_assoc, ← Ideal.span_union]
      congr 2
      ext x
      simp only [Set.mem_union, Set.mem_image, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro (⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩ | ⟨_, rfl, rfl⟩)
        · exact ⟨some a, (optionEquivLeft_symm_C_X R α a).symm⟩
        · exact ⟨none, (optionEquivLeft_symm_X R α).symm⟩
      · rintro ⟨_ | a, rfl⟩
        · exact Or.inr ⟨_, rfl, optionEquivLeft_symm_X R α⟩
        · exact Or.inl ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, optionEquivLeft_symm_C_X R α a⟩
    · obtain ⟨y, hy, ht⟩ := h (s ∘ some)
      obtain ⟨z, hz, b, hb, hbz⟩ := regularSpecialization_adjoinSymbol L (J.map C) y (s none)
      unfold P f
      rw [← Ideal.map_map]
      refine ⟨z, ?_, ?_⟩
      · intro a b' ha
        obtain ⟨g, _, hg⟩ := regularSpecialization_reesVariables I J α
        refine (hz (g a) b' ?_).trans (hy a _ (hg a))
        intro d
        rw [ha, hg]
        rfl
      · rintro (_ | i)
        · exact ⟨b, hb, hbz⟩
        · obtain ⟨a, ha, hai⟩ := ht i
          obtain ⟨g, _, _, hg, _, _⟩ := regularSpecialization_adjoinSmooth L (J.map C)
          have hc (d) : (g a).val.coeff d = Polynomial.C (a.val.coeff d) := by
            rw [hg, AddMonoidAlgebra.coeff_mapAlgHom]; rfl
          refine ⟨g a, ?_, (hz a _ hc).trans hai⟩
          ext d
          rw [hc, ha]
          by_cases h : (1, 0) = d <;> simp [AddMonoidAlgebra.coeff_single, h, Option.elim]

end HodgeAtoms.Stack
