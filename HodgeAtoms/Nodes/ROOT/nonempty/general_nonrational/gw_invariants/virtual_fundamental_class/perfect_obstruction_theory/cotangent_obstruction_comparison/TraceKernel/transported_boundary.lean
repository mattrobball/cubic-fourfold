module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.boundary_quotient_iso
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Category

public section
namespace HodgeAtoms.Stack
open CategoryTheory MonoidalCategory

/-- A contracted boundary formula for extensions with quotient N also
computes the contraction when the quotient is presented via an isomorphism. -/
theorem traceKernel_transported_boundary
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    [MonoidalCategory A] [MonoidalCategory (DerivedCategory A)]
    {W N N' I M : A} (e : N' ≅ N)
    (l : I ⟶ M) (q : M ⟶ N') (h₀ : l ≫ q = 0)
    (hE : (ShortComplex.mk l q h₀).ShortExact) (h₁ : W ◁ l ≫ W ◁ q = 0)
    (hN : (ShortComplex.mk (W ◁ l) (W ◁ q) h₁).ShortExact) :
    let T := DerivedCategory.singleFunctor A 0
    let S := DerivedCategory.singleFunctor A (-1)
    let sh := ((DerivedCategory.singleFunctors A).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom
    ∀ {P Q U K : DerivedCategory A} (a : U ⟶ P ⊗ Q)
      (v : P ⟶ T.obj W) (m : Q ⟶ T.obj N) (c : T.obj W ⊗ S.obj I ⟶ S.obj (W ⊗ I))
      (w : U ⟶ K) (y : K ⟶ T.obj (W ⊗ N)),
    (∀ (q' : M ⟶ N) (h : l ≫ q' = 0) (E : (ShortComplex.mk l q' h).ShortExact)
      (h' : W ◁ l ≫ W ◁ q' = 0) (B : (ShortComplex.mk (W ◁ l) (W ◁ q') h').ShortExact),
      a ≫ (v ⊗ₘ (m ≫ E.singleδ ≫ sh.app I)) ≫ c =
        w ≫ (y ≫ B.singleδ) ≫ sh.app (W ⊗ I)) →
    a ≫ (v ⊗ₘ (m ≫ T.map e.inv ≫ hE.singleδ ≫ sh.app I)) ≫ c =
      w ≫ (y ≫ T.map (W ◁ e.inv) ≫ hN.singleδ) ≫ sh.app (W ⊗ I) := by
  intro T S sh P Q U K a v m c w y h
  obtain ⟨hz,hD',hd⟩ := traceKernel_boundary_quotient_iso e l q h₀ hE _ rfl
  obtain ⟨hz',hN',hn⟩ := traceKernel_boundary_quotient_iso (whiskerLeftIso W e)
    (W ◁ l) (W ◁ q) h₁ hN (W ◁ (q ≫ e.hom)) (whiskerLeft_comp W q e.hom).symm
  have hh := h (q ≫ e.hom) hz hD' hz' hN'
  rw [hd, hn, Category.assoc (T.map e.inv)] at hh
  exact hh

end HodgeAtoms.Stack
