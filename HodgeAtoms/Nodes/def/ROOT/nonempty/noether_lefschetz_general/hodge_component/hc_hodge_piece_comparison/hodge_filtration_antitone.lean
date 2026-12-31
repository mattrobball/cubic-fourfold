module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration

/-!
# Antitonicity of HodgeConjecture's Hodge filtration

For a smooth integral scheme `X` over `Spec ℂ` and integers `r ≤ a`, the stupid-truncation
inclusion `F^a Ω•(X) ⟶ Ω•(X)` factors through `F^r Ω•(X) ⟶ Ω•(X)`, so `F^a H_dR^n(X) ≤ F^r H_dR^n(X)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace HodgeAtoms

/-- For a smooth integral scheme `X` over `Spec ℂ` and integers `r ≤ a`, HodgeConjecture's Hodge
filtration satisfies `F^a H_dR^n(X) ≤ F^r H_dR^n(X)` in every degree `n`. -/
@[blueprint "hodge_filtration_antitone"]
theorem hodgeFiltration_antitone
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left] [Smooth X.hom]
    {r a : ℤ} (hra : r ≤ a) (n : ℤ) :
    hodgeFiltrationComplexSubmodule X a n ≤ hodgeFiltrationComplexSubmodule X r n := by
  classical
  let ea := ComplexShape.embeddingUpIntGE a
  let er := ComplexShape.embeddingUpIntGE r
  have hd_iso :
      ∀ (e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℤ)) [e.IsTruncGE]
        {i₁ i₂ : ℕ} {j₁ j₂ : ℤ} (h₁ : e.f i₁ = j₁) (h₂ : e.f i₂ = j₂),
        (Ω•(X).stupidTrunc e).d j₁ j₂ ≫ (Ω•(X).stupidTruncXIso e h₂).hom =
          (Ω•(X).stupidTruncXIso e h₁).hom ≫ (Ω•(X)).d j₁ j₂ := by
    intro e _ i₁ i₂ j₁ j₂ h₁ h₂
    subst h₁ h₂
    exact HomologicalComplex.stupidTrunc_d_comp_XIso Ω•(X) e
  have hmem : ∀ {j : ℤ}, (∃ i : ℕ, ea.f i = j) → ∃ k : ℕ, er.f k = j := by
    rintro j ⟨i, rfl⟩
    refine ⟨(a - r).toNat + i, ?_⟩
    change r + (((a - r).toNat + i : ℕ) : ℤ) = a + (i : ℤ)
    omega
  let ι : Ω•(X).stupidTrunc ea ⟶ Ω•(X).stupidTrunc er :=
    { f := fun j =>
        if h : ∃ i : ℕ, ea.f i = j then
          (Ω•(X).stupidTruncXIso ea h.choose_spec).hom ≫
            (Ω•(X).stupidTruncXIso er (hmem h).choose_spec).inv
        else 0
      comm' := fun j₁ j₂ hj => by
        by_cases h₁ : ∃ i : ℕ, ea.f i = j₁
        · have h₂ : ∃ i : ℕ, ea.f i = j₂ := ea.mem_next (h₁.choose_spec ▸ hj)
          simp only [h₁, h₂, ↓reduceDIte]
          have hcomp := hd_iso ea h₁.choose_spec h₂.choose_spec
          have hcomp' := hd_iso er (hmem h₁).choose_spec (hmem h₂).choose_spec
          have hcomp'' :
              (Ω•(X).stupidTruncXIso er (hmem h₁).choose_spec).inv ≫
                  (Ω•(X).stupidTrunc er).d j₁ j₂ =
                (Ω•(X)).d j₁ j₂ ≫ (Ω•(X).stupidTruncXIso er (hmem h₂).choose_spec).inv := by
            rw [Iso.inv_comp_eq, ← Category.assoc, ← hcomp', Category.assoc, Iso.hom_inv_id,
              Category.comp_id]
          rw [Category.assoc, hcomp'', ← Category.assoc, ← hcomp, Category.assoc]
        · exact ((Ω•(X)).isZero_stupidTrunc_X ea j₁ (by simpa using h₁)).eq_of_src _ _ }
  have hfac : ι ≫ HomologicalComplex.stupidTruncInclusion Ω•(X) er =
      HomologicalComplex.stupidTruncInclusion Ω•(X) ea := by
    apply HomologicalComplex.hom_ext
    intro j
    change ι.f j ≫ (HomologicalComplex.stupidTruncInclusion Ω•(X) er).f j =
      (HomologicalComplex.stupidTruncInclusion Ω•(X) ea).f j
    by_cases h : ∃ i : ℕ, ea.f i = j
    · dsimp only [ι]
      simp only [h, ↓reduceDIte]
      rw [HomologicalComplex.stupidTruncInclusion_f Ω•(X) er (hmem h).choose_spec,
        HomologicalComplex.stupidTruncInclusion_f Ω•(X) ea h.choose_spec,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · exact ((Ω•(X)).isZero_stupidTrunc_X ea j (by simpa using h)).eq_of_src _ _
  intro α hα
  rcases hα with ⟨β, rfl⟩
  refine ⟨hypercohomologyMap X ι n β, ?_⟩
  exact (hypercohomologyMap_comp_apply X ι (HomologicalComplex.stupidTruncInclusion Ω•(X) er) n β).symm.trans
    (congrArg (fun f => hypercohomologyMap X f n β) hfac)

end HodgeAtoms
