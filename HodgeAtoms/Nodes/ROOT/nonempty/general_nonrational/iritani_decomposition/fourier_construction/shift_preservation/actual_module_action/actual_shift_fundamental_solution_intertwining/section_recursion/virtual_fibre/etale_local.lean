module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.etale_product
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.smooth_etale_section
import Mathlib.AlgebraicGeometry.Sites.Etale

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- A smooth surjective morphism has a section over a surjective étale morphism. -/
theorem exists_surjective_etale_section {E B : Scheme.{u}} (f : E ⟶ B) [Smooth f] [Surjective f] :
    ∃ (U : Scheme.{u}) (e : U ⟶ B) (σ : U ⟶ E), Etale e ∧ Surjective e ∧ σ ≫ f = e := by
  have h : ∀ y : B, ∃ (W : Scheme.{u}) (p : W ⟶ B) (_ : Etale p) (w : W),
      p w = y ∧ ∃ σ : W ⟶ E, σ ≫ f = p := by
    intro y
    obtain ⟨x, hx⟩ := f.surjective y
    obtain ⟨W, p, hp, w, hw, hσ⟩ := Stack.exists_etale_section_of_smooth f x
    exact ⟨W, p, hp, w, hw.trans hx, hσ⟩
  choose W p hp w hw σ hσ using h
  have : IsZariskiLocalAtSource @Etale.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  refine ⟨∐ W, Sigma.desc p, Sigma.desc σ, IsZariskiLocalAtSource.sigmaDesc hp, ⟨fun y => ?_⟩, ?_⟩
  · refine ⟨Sigma.ι W y (w y), ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
    exact hw y
  · refine Sigma.hom_ext _ _ fun y => ?_
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc]
    exact hσ y

/-- A morphism whose base change along a surjective étale morphism is étale locally on its target a
product is itself étale locally on its target a product. -/
theorem IsEtaleLocallyProduct.of_cover {X Y Z X' S : Scheme.{u}} {f : X ⟶ Y} {p : Y ⟶ S}
    {c : Z ⟶ Y} [Etale c] [Surjective c] {f' : X' ⟶ Z} {v : X' ⟶ X} (sq : IsPullback v f' f c)
    (h : IsEtaleLocallyProduct f' (c ≫ p)) : IsEtaleLocallyProduct f p := by
  obtain ⟨F, L, q, l, hl, hs, z, hz⟩ := h.exists_product
  have A : IsPullback (z.hom ≫ pullback.fst f' l) (pullback.snd q (l ≫ c ≫ p)) f' l :=
    (IsPullback.of_hasPullback f' l).of_iso z.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by rw [← hz]; simp) (by simp) (by simp)
  have K := (A.flip.paste_vert sq.flip).flip
  refine ⟨F, L, q, l ≫ c, inferInstance, inferInstance, ?_⟩
  rw [Category.assoc]
  exact ⟨K.isoPullback, K.isoPullback_hom_snd⟩

end HodgeAtoms
