module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.smooth_etale_section
import StacksFrontier.AlgebraicGeometry.Limits.SigmaDescent

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A scheme chart lifts through a smooth surjection after refinement by
a single surjective étale map, without a quasi-compactness hypothesis. -/
theorem etaleSurjectiveLiftOfSmooth {E B T : Scheme.{u}} (π : E ⟶ B)
    [Smooth π] [Surjective π] (g : T ⟶ B) :
    ∃ (W : Scheme.{u}) (e : W ⟶ T) (s : W ⟶ E), Etale e ∧ Surjective e ∧ s ≫ π = e ≫ g := by
  classical
  let f := pullback.fst g π
  have h : ∀ x : T, ∃ (R : Scheme.{u}) (e : R ⟶ T) (_ : Etale e)
      (s : R ⟶ pullback g π), s ≫ f = e ∧ x ∈ Set.range e := by
    intro x
    obtain ⟨y, hy⟩ := f.surjective x
    obtain ⟨W, e, he, w, hw, σ, hσ⟩ := exists_etale_section_of_smooth f y
    exact ⟨W, e, he, σ, hσ, w, hw.trans hy⟩
  choose R e he s hs hx using h
  refine ⟨∐ R, Sigma.desc e, Sigma.desc s ≫ pullback.snd g π,
    Stacks.AlgebraicGeometry.etale_sigmaDesc e he, ⟨?_⟩, ?_⟩
  · intro x
    obtain ⟨z, hz⟩ := hx x
    refine ⟨Sigma.ι R x z, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc, hz]
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    congr 1
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
    exact hs i

end HodgeAtoms.Stack
