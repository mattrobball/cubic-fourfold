module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.etale_product
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.Limits.SigmaDescent
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.smooth_etale_section

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

universe u

/-- A morphism `f : X ⟶ Y` over `S` which becomes a product with `F` after base change along a smooth
surjective morphism `r : U ⟶ Y` is étale locally on `Y` a product. -/
@[blueprint "HodgeAtoms.isEtaleLocallyProduct_of_smooth_surjective"]
theorem isEtaleLocallyProduct_of_smooth_surjective {X Y S F U P : Scheme.{u}} (f : X ⟶ Y)
    (p : Y ⟶ S) (r : U ⟶ Y) [Smooth r] [Surjective r] (q : F ⟶ S) (a : P ⟶ F) (b : P ⟶ U)
    (t : P ⟶ X) (hP : IsPullback a b q (r ≫ p)) (ht : IsPullback t b f r) :
    IsEtaleLocallyProduct f p := by
  have h : ∀ y : Y, ∃ (W : Scheme.{u}) (g : W ⟶ Y) (_ : Etale g) (w : W), g w = y ∧
      ∃ σ : W ⟶ U, σ ≫ r = g := fun y => by
    obtain ⟨x, rfl⟩ := r.surjective y
    exact Stack.exists_etale_section_of_smooth r x
  choose W g hg w hw σ hσ using h
  let l : (∐ W) ⟶ Y := Sigma.desc g
  let s : (∐ W) ⟶ U := Sigma.desc σ
  have hs : s ≫ r = l := Sigma.hom_ext _ _ fun y => by
    rw [← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc, hσ]
  have hl : Etale l := Stacks.AlgebraicGeometry.etale_sigmaDesc g hg
  have hl' : Surjective l := ⟨fun y => ⟨Sigma.ι W y (w y), by
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc, hw]⟩⟩
  let m : pullback q (l ≫ p) ⟶ P := hP.lift (pullback.fst q (l ≫ p)) (pullback.snd q (l ≫ p) ≫ s)
    (by rw [Category.assoc, ← Category.assoc s, hs, pullback.condition])
  have h1 : IsPullback m (pullback.snd q (l ≫ p)) b s := by
    refine IsPullback.of_right ?_ (hP.lift_snd _ _ _) hP
    rw [hP.lift_fst, ← Category.assoc, hs]
    exact IsPullback.of_hasPullback q (l ≫ p)
  have h2 := h1.paste_horiz ht
  rw [hs] at h2
  exact ⟨F, _, q, l, hl, hl', h2.isoPullback, h2.isoPullback_hom_snd⟩

end HodgeAtoms
