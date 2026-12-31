module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_correct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] {V S K : C}

variable {b : V ⟶ S} {j : S ⟶ K}
  {d a : V ⟶ V} {e c : K ⟶ K} {x y : S ⟶ S}

/-- For two boundary squares whose undetected errors have zero fourfold products,
recover a retract for the fourth power of the weight difference. Its projector has
the same two boundary comparisons as the original retract. -/
theorem bigJFixed_boundary_projector {X : C} (P : Retract X S)
    (hx : bigJFixed_boundary_squares b j d e x)
    (hy : bigJFixed_boundary_squares b j a c (P.r ≫ P.i))
    (ha : a ≫ a = a) (hc : c ≫ c = c)
    (h₁ : a ≫ d = 0) (h₂ : d ≫ a = 0) (h₃ : c ≫ e = 0) (h₄ : e ≫ c = 0)
    (hd : IsIso (d + a)) (he : IsIso (e + c))
    (test : ∀ t, bigJFixed_boundary_squares b j (d + a) (e + c) t → IsIso t)
    (hn : ∀ f g u v : S ⟶ S,
      (b ≫ f = 0 ∧ f ≫ j = 0) → (b ≫ g = 0 ∧ g ≫ j = 0) →
      (b ≫ u = 0 ∧ u ≫ j = 0) → (b ≫ v = 0 ∧ v ≫ j = 0) → f ≫ g ≫ u ≫ v = 0) :
    ∃ R : Retract X S, bigJFixed_boundary_squares b j a c (R.r ≫ R.i) ∧
      bigJFixed_spectral_retract ((x ≫ x) ≫ x ≫ x) R := by
  obtain ⟨f,p,hf,hp,fx,xp,ht⟩ := bigJFixed_boundary_correct hx hy ha hc h₁ h₂ h₃ h₄ hd he test hn
  obtain ⟨R,hR,hi,hr⟩ := bigJFixed_boundary_split b j a c ha hc P f p _ hy hf hp fx xp
    (fun t hl hk => hn t t t t ⟨hl,hk⟩ ⟨hl,hk⟩ ⟨hl,hk⟩ ⟨hl,hk⟩)
  refine ⟨R,hR,(bigJFixed_spectral_retract_iff ..).mpr ⟨hi,hr,ht _ ?_⟩⟩
  have hD : (d + a) ≫ (d + a) = (d ≫ d) + a := by
    simp only [Preadditive.comp_add, Preadditive.add_comp, h₁, h₂, ha, zero_add, add_zero]
  have hE : (e + c) ≫ (e + c) = (e ≫ e) + c := by
    simp only [Preadditive.comp_add, Preadditive.add_comp, h₃, h₄, hc, zero_add, add_zero]
  rw [← Category.assoc (d + a) (d + a), ← Category.assoc (e + c) (e + c), hD, hE]
  have hd₁ : a ≫ d ≫ d = 0 := by rw [← Category.assoc, h₁, zero_comp]
  have hd₂ : (d ≫ d) ≫ a = 0 := by rw [Category.assoc, h₂, comp_zero]
  have he₁ : c ≫ e ≫ e = 0 := by rw [← Category.assoc, h₃, zero_comp]
  have he₂ : (e ≫ e) ≫ c = 0 := by rw [Category.assoc, h₄, comp_zero]
  simp only [Preadditive.comp_add, Preadditive.add_comp, hd₁, hd₂, he₁, he₂, ha, hc,
    zero_add, add_zero]
  exact ((hx.comp hx).comp (hx.comp hx)).add hR

end HodgeAtoms.Stack
