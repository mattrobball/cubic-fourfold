module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

public section
namespace HodgeAtoms.Stack
open CategoryTheory

/-- Suppose a map into `A` in degree minus one becomes, after an isomorphism
`e : A ≅ B`, the boundary along `σ` of a short exact sequence with kernel `B`.
Then it is the boundary along `σ` of the same sequence with kernel `A`. -/
theorem traceKernel_boundary_kernel_iso
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {A B N W T : C} (e : A ≅ B) (l : B ⟶ N) (q : N ⟶ W) (h₀ : l ≫ q = 0)
    (hE : (ShortComplex.mk l q h₀).ShortExact) (σ : T ⟶ W)
    (x : (DerivedCategory.singleFunctor C 0).obj T ⟶
      (DerivedCategory.singleFunctor C (-1)).obj A) :
    let sh := ((DerivedCategory.singleFunctors C).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom
    x ≫ (DerivedCategory.singleFunctor C (-1)).map e.hom =
        ((DerivedCategory.singleFunctor C 0).map σ ≫ hE.singleδ) ≫ sh.app B →
      ∃ (h₁ : (e.hom ≫ l) ≫ q = 0) (hD : (ShortComplex.mk (e.hom ≫ l) q h₁).ShortExact),
        x = ((DerivedCategory.singleFunctor C 0).map σ ≫ hD.singleδ) ≫ sh.app A := by
  intro sh hx
  have h₁ : (e.hom ≫ l) ≫ q = 0 := by rw [Category.assoc, h₀, Limits.comp_zero]
  let f : ShortComplex.mk (e.hom ≫ l) q h₁ ≅ ShortComplex.mk l q h₀ :=
    ShortComplex.isoMk e (Iso.refl _) (Iso.refl _) (by simp) (by simp)
  have hD := ShortComplex.shortExact_of_iso f.symm hE
  refine ⟨h₁, hD, ?_⟩
  have hn : hD.singleδ ≫ ((DerivedCategory.singleFunctor C 0).map e.hom)⟦(1 : ℤ)⟧' =
      hE.singleδ := by
    have h := (ShortComplex.ShortExact.singleTriangle.map hD hE f.hom).comm₃
    exact h.trans (by simp [f])
  have hs : ((DerivedCategory.singleFunctor C 0).map e.hom)⟦(1 : ℤ)⟧' ≫ sh.app B =
      sh.app A ≫ (DerivedCategory.singleFunctor C (-1)).map e.hom := sh.naturality e.hom
  rw [← cancel_mono ((DerivedCategory.singleFunctor C (-1)).map e.hom), hx, Category.assoc,
    Category.assoc, Category.assoc, ← hs, ← hn, Category.assoc]

end HodgeAtoms.Stack
