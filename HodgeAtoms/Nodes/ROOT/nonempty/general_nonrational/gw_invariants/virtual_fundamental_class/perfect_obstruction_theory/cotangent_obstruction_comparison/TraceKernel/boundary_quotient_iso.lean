module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

public section
namespace HodgeAtoms.Stack
open CategoryTheory

/-- Changing the quotient by an isomorphism transports the connecting map by
precomposition with the inverse in degree zero. -/
theorem traceKernel_boundary_quotient_iso
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {A B N W : C} (e : A ≅ B) (l : N ⟶ W) (q : W ⟶ A) (h₀ : l ≫ q = 0)
    (hE : (ShortComplex.mk l q h₀).ShortExact) (q' : W ⟶ B) (hq : q ≫ e.hom = q') :
    ∃ (h₁ : l ≫ q' = 0) (hD : (ShortComplex.mk l q' h₁).ShortExact),
      hD.singleδ = (DerivedCategory.singleFunctor C 0).map e.inv ≫ hE.singleδ := by
  subst q'
  have h₁ : l ≫ q ≫ e.hom = 0 := by rw [← Category.assoc, h₀, Limits.zero_comp]
  let f : ShortComplex.mk l (q ≫ e.hom) h₁ ≅ ShortComplex.mk l q h₀ :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e.symm (by simp) (by simp)
  have hD := ShortComplex.shortExact_of_iso f.symm hE
  refine ⟨h₁, hD, ?_⟩
  have h := (ShortComplex.ShortExact.singleTriangle.map hD hE f.hom).comm₃
  simpa [f] using h

end HodgeAtoms.Stack
