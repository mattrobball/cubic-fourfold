module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_squares.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invert_four
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_operations
public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] {V S K : C}


/-- Correct a splitting by a nilpotent perturbation, keeping both
boundary actions and imposing annihilation on the two sides. -/
theorem bigJFixed_boundary_split {X : C} (b : V ⟶ S) (j : S ⟶ K)
    (a : V ⟶ V) (c : K ⟶ K) (ha : a ≫ a = a) (hc : c ≫ c = c)
    (P : Retract X S) (f p x : S ⟶ S)
    (h0 : bigJFixed_boundary_squares b j a c (P.r ≫ P.i))
    (hf : bigJFixed_boundary_squares b j a c f)
    (hp : bigJFixed_boundary_squares b j a c p)
    (hfx : f ≫ x = 0) (hxp : x ≫ p = 0)
    (nil : ∀ t : S ⟶ S, b ≫ t = 0 → t ≫ j = 0 → t ≫ t ≫ t ≫ t = 0) :
    ∃ R : Retract X S, bigJFixed_boundary_squares b j a c (R.r ≫ R.i) ∧
      R.i ≫ x = 0 ∧ x ≫ R.r = 0 := by
  let A := P.r ≫ P.i
  let t := (A ≫ f ≫ p ≫ A) - A
  have ht : bigJFixed_boundary_squares b j 0 0 t := by
    simpa only [ha,hc,sub_self] using (h0.comp (hf.comp (hp.comp h0))).sub h0
  obtain ⟨hl,hr⟩ := bigJFixed_boundary_squares_zero.mp ht
  let w := 𝟙 S + t
  have iw : IsIso w := bigJFixed_invert_four t (nil t hl hr)
  have hid : bigJFixed_boundary_squares b j (𝟙 V) (𝟙 K) (𝟙 S) := by
    simp [bigJFixed_boundary_squares_iff]
  have hw : bigJFixed_boundary_squares b j (𝟙 V) (𝟙 K) w := by
    simpa only [add_zero] using hid.add ht
  have eq : P.i ≫ w = P.i ≫ f ≫ p ≫ A := by
    unfold w t A
    simp only [Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id,
      Category.assoc, P.retract_assoc, add_sub_cancel]
  let R : Retract X S :=
    { i := P.i ≫ f
      r := p ≫ A ≫ inv w ≫ P.r
      retract := by
        rw [Category.assoc, ← Category.assoc p, ← Category.assoc f,
          ← Category.assoc P.i, ← eq, Category.assoc, IsIso.hom_inv_id_assoc, P.retract] }
  refine ⟨R, ?_, ?_, ?_⟩
  · have h := hp.comp (h0.comp (hw.inverse.comp (h0.comp hf)))
    simpa only [R,A,Category.assoc,IsIso.inv_id,Category.id_comp,ha,hc] using h
  · change (P.i ≫ f) ≫ x = 0
    rw [Category.assoc, hfx, comp_zero]
  · change x ≫ p ≫ _ = 0
    rw [← Category.assoc, hxp, zero_comp]

end HodgeAtoms.Stack
