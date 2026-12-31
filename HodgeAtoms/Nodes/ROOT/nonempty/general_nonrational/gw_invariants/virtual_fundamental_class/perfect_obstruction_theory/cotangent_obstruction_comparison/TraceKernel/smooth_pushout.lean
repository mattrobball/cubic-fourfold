module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import StacksFrontier.CategoryTheory.Abelian.ImageDescent
import StacksFrontier.AlgebraicGeometry.LocalCohomology.Support.ShortExactPushout

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

/-- Push a presentation out along a map killing the relations among relations.
The descended pushout still has the universal property for the original span. -/
theorem smoothExtension_image_pushout
    {C : Type*} [Category C] [Abelian C] {I P Ω J : C}
    (t : I ⟶ P) (q : P ⟶ Ω) (h : t ≫ q = 0)
    (he : (ShortComplex.mk t q h).Exact) [Epi q]
    (ξ : I ⟶ J) (hz : kernel.ι t ≫ ξ = 0) :
    ∃ (E : C) (i : J ⟶ E) (b : P ⟶ E) (p : E ⟶ Ω) (h₀ : i ≫ p = 0),
      (ShortComplex.mk i p h₀).ShortExact ∧ b ≫ p = q ∧ t ≫ b = ξ ≫ i ∧
      IsPushout t ξ b i := by
  let a := Stacks.CategoryTheory.Abelian.imageDesc t ξ hz
  have ha : Abelian.factorThruImage t ≫ a = ξ :=
    Stacks.CategoryTheory.Abelian.factorThruImage_imageDesc t ξ hz
  have hs : (ShortComplex.mk (Abelian.image.ι t) q
      (Abelian.image_ι_comp_eq_zero h)).ShortExact :=
    ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_exact_image_ι _).mp he)
      (inferInstanceAs (Mono (Abelian.image.ι t))) (inferInstanceAs (Epi q))
  obtain ⟨E, b, i, p, h₀, H, hb, hE⟩ :=
    Stacks.CategoryTheory.exists_shortExact_pushout _ hs a
  have hf := Abelian.image.fac t
  have hw : t ≫ b = ξ ≫ i := by
    simpa only [← Category.assoc, hf, ha] using
      congrArg (Abelian.factorThruImage t ≫ ·) H.w
  refine ⟨E, i, b, p, h₀, hE, hb, hw, IsPushout.mk' hw ?_ ?_⟩
  · intro T f g hf hg
    exact H.hom_ext hf hg
  · intro T u v huv
    have hu : Abelian.image.ι t ≫ u = a ≫ v := by
      apply (cancel_epi (Abelian.factorThruImage t)).mp
      rw [← Category.assoc, hf, ← Category.assoc, ha, huv]
    exact ⟨H.desc u v hu, H.inl_desc _ _ _, H.inr_desc _ _ _⟩

end HodgeAtoms.Stack
