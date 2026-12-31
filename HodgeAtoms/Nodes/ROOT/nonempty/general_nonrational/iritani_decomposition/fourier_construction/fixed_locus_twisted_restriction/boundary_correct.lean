module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_four
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_square_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_adjust

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] {V S K : C}

variable {b : V ⟶ S} {j : S ⟶ K}
  {d a : V ⟶ V} {e c : K ⟶ K} {x y : S ⟶ S}

/-- When every four errors vanish, two corrections suffice to lift the given
projectors to maps killed on their respective sides by the fourth power of the difference.
The invertibility test continues to hold for the corrected exponent. -/
theorem bigJFixed_boundary_correct
    (hx : bigJFixed_boundary_squares b j d e x)
    (hy : bigJFixed_boundary_squares b j a c y)
    (ha : a ≫ a = a) (hc : c ≫ c = c)
    (h₁ : a ≫ d = 0) (h₂ : d ≫ a = 0) (h₃ : c ≫ e = 0) (h₄ : e ≫ c = 0)
    (hd : IsIso (d + a)) (he : IsIso (e + c))
    (test : ∀ t, bigJFixed_boundary_squares b j (d + a) (e + c) t → IsIso t)
    (hn : ∀ f g u v : S ⟶ S,
      (b ≫ f = 0 ∧ f ≫ j = 0) → (b ≫ g = 0 ∧ g ≫ j = 0) →
      (b ≫ u = 0 ∧ u ≫ j = 0) → (b ≫ v = 0 ∧ v ≫ j = 0) → f ≫ g ≫ u ≫ v = 0) :
    ∃ f p : S ⟶ S, bigJFixed_boundary_squares b j a c f ∧ bigJFixed_boundary_squares b j a c p ∧
      f ≫ ((x ≫ x) ≫ x ≫ x) = 0 ∧ ((x ≫ x) ≫ x ≫ x) ≫ p = 0 ∧
      ∀ t, bigJFixed_boundary_squares b j ((d + a) ≫ (d + a) ≫ (d + a) ≫ (d + a))
        ((e + c) ≫ (e + c) ≫ (e + c) ≫ (e + c)) t → IsIso t := by
  have h := hx.add hy
  have ht := bigJFixed_boundary_square_iso h test
  have ht' := bigJFixed_boundary_square_iso (h.comp h) ht
  have hY := hx.add (hy.comp hy)
  rw [ha,hc] at hY
  obtain ⟨i,r,u,v,hi,hr,hu,hv,ei,er⟩ :=
    bigJFixed_boundary_adjust hx hy hy ha hc h₁ h₂ h₃ h₄ hd he (test _ hY)
  have hD : (d + a) ≫ (d + a) = (d ≫ d) + a := by
    simp only [Preadditive.comp_add, Preadditive.add_comp, h₁, h₂, ha, zero_add, add_zero]
  have hE : (e + c) ≫ (e + c) = (e ≫ e) + c := by
    simp only [Preadditive.comp_add, Preadditive.add_comp, h₃, h₄, hc, zero_add, add_zero]
  rw [hD,hE] at ht
  have hd' : IsIso ((d ≫ d) + a) := by rw [← hD]; infer_instance
  have he' : IsIso ((e ≫ e) + c) := by rw [← hE]; infer_instance
  have ht₂ := (hx.comp hx).add (hr.comp hi)
  rw [ha,hc] at ht₂
  obtain ⟨f,p,w,z,hf,hp,hw,hz,ef,ep⟩ :=
    bigJFixed_boundary_adjust (hx.comp hx) hi hr ha hc
      (by rw [← Category.assoc,h₁,zero_comp]) (by rw [Category.assoc,h₂,comp_zero])
      (by rw [← Category.assoc,h₃,zero_comp]) (by rw [Category.assoc,h₄,comp_zero])
      hd' he' (ht _ ht₂)
  refine ⟨f,p,hf,hp,?_,?_,?_⟩
  · rw [ef]
    exact bigJFixed_boundary_four hn (by simpa only [h₁,h₃] using hy.comp hx) hu hw ei
  · rw [ep]
    exact bigJFixed_boundary_four hn (by simpa only [h₂,h₄] using hx.comp hy) hv hz er
  · simpa only [Category.assoc] using ht'

end HodgeAtoms.Stack
