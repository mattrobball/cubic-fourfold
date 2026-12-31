module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_transport
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.adjoin_smooth
public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Fintype.Option

public section
open AlgebraicGeometry CategoryTheory MvPolynomial

namespace HodgeAtoms.Stack

/-- Adding any finite set of ambient coordinates to the first centre
induces a smooth change of the double deformation, with the coefficient
map given by constant polynomials. -/
theorem regularSpecialization_reesVariables {R : Type} [CommRing R]
    (I J : Ideal R) (σ : Type) [Finite σ] :
    let f : R →+* MvPolynomial σ R := C
    let I' := I.map f ⊔ Ideal.span (Set.range (X : σ → MvPolynomial σ R))
    ∃ φ : doubleExtRees I J →+* doubleExtRees I' (J.map f),
      Smooth (Spec.map (CommRingCat.ofHom φ)) ∧
      ∀ (a : doubleExtRees I J) (p : ℤ × ℤ), (φ a).val.coeff p = f (a.val.coeff p) := by
  let P := fun {A : Type} [CommRing A] (f : R →+* A) (L : Ideal A) =>
    ∃ φ : doubleExtRees I J →+* doubleExtRees L (J.map f),
      Smooth (Spec.map (CommRingCat.ofHom φ)) ∧
      ∀ (a : doubleExtRees I J) (p : ℤ × ℤ), (φ a).val.coeff p = f (a.val.coeff p)
  have transport {A B : Type} [CommRing A] [CommRing B]
      (e : A ≃+* B) (f : R →+* A) (g : R →+* B) (L : Ideal A) (M : Ideal B)
      (he : e.toRingHom.comp f = g) (hl : L.map e.toRingHom = M)
      (h : P f L) : P g M := by
    obtain ⟨φ, hφ, hc⟩ := h
    have sm : Smooth (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
      inferInstanceAs (Smooth (Spec.map e.toCommRingCatIso.hom))
    obtain ⟨ψ, hψ, hd⟩ := regularSpecialization_reesTransport _ sm L (J.map f) M
      (J.map g) hl (by rw [Ideal.map_map, he])
    refine ⟨ψ.comp φ, ?_, fun x p => ?_⟩
    · rw [CommRingCat.ofHom_comp, Spec.map_comp]
      infer_instance
    · rw [RingHom.comp_apply, hd, hc, ← he]
      rfl
  let Q := fun α : Type => P (C : R →+* MvPolynomial α R)
    (I.map C ⊔ Ideal.span (Set.range (X : α → MvPolynomial α R)))
  change Q σ
  refine Finite.induction_empty_option (P := Q) ?_ ?_ ?_ σ
  · intro α β e h
    let E := (renameEquiv R e).toRingEquiv
    have he : E.toRingHom.comp C = C := by ext a; simp [E]
    refine transport E C C _ _ he ?_ h
    rw [Ideal.map_sup, Ideal.map_map, he, Ideal.map_span]
    have hx : E.toRingHom '' Set.range (X : α → MvPolynomial α R) =
        Set.range (X : β → MvPolynomial β R) := by
      rw [← Set.range_comp]
      have hh : E.toRingHom ∘ X = (X : β → MvPolynomial β R) ∘ e := by
        funext a
        simp [E]
      rw [hh, Set.range_comp, e.surjective.range_eq, Set.image_univ]
    rw [hx]
  · let E := (isEmptyAlgEquiv R PEmpty).symm.toRingEquiv
    have he : E.toRingHom.comp (RingHom.id R) = C := by ext a; simp [E]
    refine transport E (RingHom.id R) C I _ he ?_ ?_
    · rw [RingHom.comp_id] at he
      rw [he, Set.range_eq_empty, Ideal.span_empty, sup_bot_eq]
    · unfold P
      rw [Ideal.map_id]
      refine ⟨RingHom.id _, ?_, fun _ _ => rfl⟩
      change Smooth (Spec.map (𝟙 _))
      rw [Spec.map_id]
      infer_instance
  · intro α _ h
    let A := MvPolynomial α R
    let L := I.map C ⊔ Ideal.span (Set.range (X : α → A))
    let E := (optionEquivLeft R α).symm.toRingEquiv
    let f : R →+* Polynomial A := Polynomial.C.comp C
    have he : E.toRingHom.comp f = C := RingHom.ext fun a => optionEquivLeft_symm_C_C R α a
    refine transport E f C (L.map Polynomial.C ⊔ Ideal.span {Polynomial.X}) _ he ?_ ?_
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
    · obtain ⟨φ, hφ, hc⟩ := h
      obtain ⟨ψ, _, _, hd, hψ, _⟩ := regularSpecialization_adjoinSmooth L (J.map C)
      unfold P f
      rw [← Ideal.map_map]
      refine ⟨ψ.comp φ, ?_, fun x p => ?_⟩
      · rw [CommRingCat.ofHom_comp, Spec.map_comp]
        infer_instance
      · rw [RingHom.comp_apply, hd, AddMonoidAlgebra.coeff_mapAlgHom, hc]
        rfl

end HodgeAtoms.Stack
