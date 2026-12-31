module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_operations

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] {V S K : C}

variable {b : V ⟶ S} {j : S ⟶ K}
  {d a : V ⟶ V} {e c : K ⟶ K} {x y : S ⟶ S}

/-- Correct both lifts of a projector without changing their boundary squares.
The new errors for the squared difference each factor through two copies of the
old error separated by an endomorphism preserving the two arrows. -/
theorem bigJFixed_boundary_adjust {f p : S ⟶ S}
    (hx : bigJFixed_boundary_squares b j d e x)
    (hf : bigJFixed_boundary_squares b j a c f) (hp : bigJFixed_boundary_squares b j a c p)
    (ha : a ≫ a = a) (hc : c ≫ c = c)
    (h₁ : a ≫ d = 0) (h₂ : d ≫ a = 0) (h₃ : c ≫ e = 0) (h₄ : e ≫ c = 0)
    (hd : IsIso (d + a)) (he : IsIso (e + c)) (hu : IsIso (x + p ≫ f)) :
    ∃ (i r u v : S ⟶ S), bigJFixed_boundary_squares b j a c i ∧
      bigJFixed_boundary_squares b j a c r ∧
      (∃ k l, bigJFixed_boundary_squares b j k l u) ∧
      (∃ k l, bigJFixed_boundary_squares b j k l v) ∧
      i ≫ (x ≫ x) = (f ≫ x) ≫ u ≫ (f ≫ x) ∧
      (x ≫ x) ≫ r = (x ≫ p) ≫ v ≫ (x ≫ p) := by
  let z := inv (x + p ≫ f)
  have ht := hx.add (hp.comp hf)
  rw [ha,hc] at ht
  have hz : bigJFixed_boundary_squares b j (inv (d + a)) (inv (e + c)) z := ht.inverse
  have hv : 𝟙 S - z ≫ x = z ≫ p ≫ f := by
    rw [sub_eq_iff_eq_add, add_comm, ← Preadditive.comp_add]
    exact (IsIso.inv_hom_id _).symm
  have hw : 𝟙 S - x ≫ z = (p ≫ f) ≫ z := by
    rw [sub_eq_iff_eq_add, add_comm, ← Preadditive.add_comp]
    exact (IsIso.hom_inv_id _).symm
  refine ⟨f - (f ≫ x) ≫ z, p - z ≫ (x ≫ p), z ≫ p, f ≫ z, ?_, ?_,
    ⟨_,_,hz.comp hp⟩, ⟨_,_,hf.comp hz⟩, ?_, ?_⟩
  · simpa only [h₁,h₃,zero_comp,sub_zero] using hf.sub ((hf.comp hx).comp hz)
  · simpa only [h₂,h₄,comp_zero,sub_zero] using hp.sub (hz.comp (hx.comp hp))
  · calc
      _ = (f ≫ x) ≫ (𝟙 S - z ≫ x) ≫ x := by
        simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, Category.id_comp]
      _ = _ := by rw [hv]; simp only [Category.assoc]
  · calc
      _ = (x ≫ (𝟙 S - x ≫ z)) ≫ (x ≫ p) := by
        simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, Category.comp_id]
      _ = _ := by rw [hw]; simp only [Category.assoc]

end HodgeAtoms.Stack
